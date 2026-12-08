import PublicJS.Syntax
import CoreJS.EcmaNumbers
import Wasm.Eval
import Wasm.Decode
import Wasm.Encode

/-!
# PublicJS Stateful Big-Step ECMA-262 Evaluator for `dist/{params,index}.js`

Directly evaluates the 1-to-1 AST extracted from the compiled public API
(`dist/params.js` and `dist/index.js`), including:
- Real `new WebAssembly.Module(SLH_DSA_WASM_BYTES)` via `Wasm.Decode.decodeModule`
- Real `new WebAssembly.Instance(mod)` allocating `Wasm.initMem mod`
- Persistent live `WebAssembly.Memory` across consecutive public API calls
- Live `memView = new Uint8Array(wasmExports.memory.buffer)` (`.set`, `.slice`, `.fill`)
- `try / finally` exception and return-value propagation per ECMA-262 §14.15.3
- `throw new TypeError / RangeError`
- Default parameter evaluation (`options = {}`, `context = EMPTY`)
- Abstract `randomFillSync(memView, off, n)` direct-to-Wasm-memory cryptographic RNG tape
- Cumulative `WasmLeak` constant-time leakage trace
-/

namespace PublicJS

open CoreJS

inductive PError where
  | outOfFuel
  | unboundVar (name : String)
  | unboundFn (name : String)
  | typeError (msg : String)
  | rangeError (msg : String)
  | overflow
  | wasmError (msg : String)
  | rngError (msg : String)
  deriving DecidableEq, Repr

inductive PVal where
  | undef
  | num (f : Float64)
  | str (s : String)
  | bool (b : Bool)
  | bytes (bs : List (BitVec 8))
  | arr (elems : List PVal)
  | obj (fields : List (String × PVal))
  | mathObj
  | objectObj
  | wasmMod (m : Wasm.Module)
  | wasmInstance
  | wasmExports
  | wasmMemory
  | wasmMemBuffer
  | memView
  deriving Repr

structure PubState where
  wasmMod : Option Wasm.Module
  wasmMem : Wasm.Mem
  rngTape : List (List (BitVec 8))
  leak    : List Wasm.WasmLeak
  deriving Repr

abbrev PEnv := List (String × PVal)
abbrev PM (α : Type) := Except PError α

inductive PExprRes where
  | val (v : PVal) (st : PubState)
  | thrown (kind : PErrorKind) (msg : String) (st : PubState)
  deriving Repr

inductive PStmtRes where
  | next (env : PEnv) (st : PubState)
  | ret (v : PVal) (st : PubState)
  | thrown (kind : PErrorKind) (msg : String) (st : PubState)
  deriving Repr

def pEnvLookup : PEnv → String → Option PVal
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else pEnvLookup rest name

def pEnvSet : PEnv → String → PVal → PEnv
  | [], name, v => [(name, v)]
  | (k, v0) :: rest, name, v =>
      if k == name then (k, v) :: rest else (k, v0) :: pEnvSet rest name v

def pEnvDecl (env : PEnv) (name : String) (v : PVal) : PEnv := (name, v) :: env

def pObjGet : List (String × PVal) → String → Option PVal
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else pObjGet rest name

def pLookupFn (fns : List PFunc) (name : String) : Option PFunc :=
  fns.find? (fun f => f.name == name)

def pNumOfNat (n : Nat) : PVal := .num (Float64.ofSafeInt (Int.ofNat n))
def pNumOfInt (z : Int) : PVal := .num (Float64.ofSafeInt z)

def pAsSafeInt (f : Float64) : PM Int :=
  match Float64.toIntExact f with
  | some z => if z.natAbs ≤ MAX_SAFE then .ok z else .error .overflow
  | none => .error (.typeError "non-integer Float64")

def pAsSafeNat (f : Float64) : PM Nat := do
  let z ← pAsSafeInt f
  if z ≥ 0 then .ok z.toNat else .error .overflow

def pCheckSafeInt (z : Int) : PM PVal :=
  if z.natAbs ≤ MAX_SAFE then .ok (.num (Float64.ofSafeInt z)) else .error .overflow

def pvalStrictEq : PVal → PVal → Bool
  | .undef, .undef => true
  | .num f1, .num f2 =>
      match Float64.toIntExact f1, Float64.toIntExact f2 with
      | some z1, some z2 => z1 == z2
      | _, _ => f1 == f2
  | .str s1, .str s2 => s1 == s2
  | .bool b1, .bool b2 => b1 == b2
  | _, _ => false

def pvalToString : PVal → String
  | .str s => s
  | .num f =>
      match Float64.toIntExact f with
      | some z => toString z
      | none => "<number>"
  | .bool b => if b then "true" else "false"
  | .undef => "undefined"
  | _ => "<object>"

def pvalIsBytes : PVal → Bool
  | .bytes _ => true
  | .memView => true
  | _ => false

def evalPUnOp (op : PUnOp) (v : PVal) : PM PVal :=
  match op, v with
  | .logNot, .bool b => .ok (.bool (!b))
  | _, _ => .error (.typeError "unary op type mismatch")

def evalPBinOp (op : PBinOp) (v1 v2 : PVal) : PM PVal :=
  match op, v1, v2 with
  | .eq, _, _ => .ok (.bool (pvalStrictEq v1 v2))
  | .neq, _, _ => .ok (.bool (!pvalStrictEq v1 v2))
  | .add, .num f1, .num f2 => do let a ← pAsSafeInt f1; let b ← pAsSafeInt f2; pCheckSafeInt (a + b)
  | .sub, .num f1, .num f2 => do let a ← pAsSafeInt f1; let b ← pAsSafeInt f2; pCheckSafeInt (a - b)
  | .mul, .num f1, .num f2 => do let a ← pAsSafeInt f1; let b ← pAsSafeInt f2; pCheckSafeInt (a * b)
  | .div, .num f1, .num f2 => do
      let a ← pAsSafeNat f1; let b ← pAsSafeNat f2
      if b > 0 then .ok (.num (Float64.divNat a b)) else .error (.rangeError "div by zero")
  | .shl, .num f1, .num f2 => do
      let a ← pAsSafeInt f1; let b ← pAsSafeInt f2
      .ok (pNumOfInt (ecmaShl a b))
  | .lt, .num f1, .num f2 => do let a ← pAsSafeInt f1; let b ← pAsSafeInt f2; .ok (.bool (decide (a < b)))
  | .gt, .num f1, .num f2 => do let a ← pAsSafeInt f1; let b ← pAsSafeInt f2; .ok (.bool (decide (a > b)))
  | _, _, _ => .error (.typeError "binary op type mismatch")

def toWasmI32Args : List PVal → PM (List Wasm.Val)
  | [] => .ok []
  | .num f :: rest => do
      let n ← pAsSafeNat f
      if n < U32_MOD then
        let ws ← toWasmI32Args rest
        .ok (.i32 (BitVec.ofNat 32 n) :: ws)
      else .error (.rangeError "wasm i32 arg out of range")
  | _ :: _ => .error (.typeError "wasm arg must be number")

def initialPubGlobals (wasmBytes : List (BitVec 8)) : PEnv :=
  [ ("SLH_DSA_WASM_BYTES", .bytes wasmBytes)
  , ("Math", .mathObj)
  , ("Object", .objectObj) ]

def emptyPubState (rngTape : List (List (BitVec 8)) := []) : PubState :=
  { wasmMod := none, wasmMem := #[], rngTape := rngTape, leak := [] }

mutual

def evalPExpr (prog : PProgram) (genv : PEnv) : Nat → PEnv → PubState → PExpr → PM PExprRes
  | 0, _, _, _ => .error .outOfFuel
  | fuel + 1, env, st, e =>
    match e with
    | .undef => .ok (.val .undef st)
    | .num n => .ok (.val (pNumOfNat n) st)
    | .str s => .ok (.val (.str s) st)
    | .bool b => .ok (.val (.bool b) st)
    | .var name =>
        match pEnvLookup env name with
        | some v => .ok (.val v st)
        | none => .error (.unboundVar name)
    | .arr elems => do
        match ← evalPExprs prog genv fuel env st elems with
        | .inl (vs, st1) => .ok (.val (.arr vs) st1)
        | .inr (k, m, st1) => .ok (.thrown k m st1)
    | .obj fields => do
        match ← evalPFields prog genv fuel env st fields with
        | .inl (kvs, st1) => .ok (.val (.obj kvs) st1)
        | .inr (k, m, st1) => .ok (.thrown k m st1)
    | .prop obj field => do
        match ← evalPExpr prog genv fuel env st obj with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val v st1 =>
            match v, field with
            | .obj fields, _ => .ok (.val ((pObjGet fields field).getD .undef) st1)
            | .bytes bs, "length" => .ok (.val (pNumOfNat bs.length) st1)
            | .arr elems, "length" => .ok (.val (pNumOfNat elems.length) st1)
            | .wasmInstance, "exports" => .ok (.val .wasmExports st1)
            | .wasmExports, "memory" => .ok (.val .wasmMemory st1)
            | .wasmMemory, "buffer" => .ok (.val .wasmMemBuffer st1)
            | _, _ => .error (.typeError s!"property .{field} access failed")
    | .index obj key => do
        match ← evalPExpr prog genv fuel env st obj with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val vo st1 =>
            match ← evalPExpr prog genv fuel env st1 key with
            | .thrown k m st2 => .ok (.thrown k m st2)
            | .val vk st2 =>
                match vo, vk with
                | .obj fields, .str k => .ok (.val ((pObjGet fields k).getD .undef) st2)
                | .arr elems, .num f => do
                    let i ← pAsSafeNat f
                    .ok (.val ((elems[i]?).getD .undef) st2)
                | _, _ => .error (.typeError "index access failed")
    | .unop op e1 => do
        match ← evalPExpr prog genv fuel env st e1 with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val v st1 => do
            let res ← evalPUnOp op v
            .ok (.val res st1)
    | .binop .logAnd l r => do
        match ← evalPExpr prog genv fuel env st l with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val (.bool false) st1 => .ok (.val (.bool false) st1)
        | .val (.bool true) st1 => do
            match ← evalPExpr prog genv fuel env st1 r with
            | .thrown k m st2 => .ok (.thrown k m st2)
            | .val (.bool b) st2 => .ok (.val (.bool b) st2)
            | .val _ _ => .error (.typeError "&& rhs must be bool")
        | .val _ _ => .error (.typeError "&& lhs must be bool")
    | .binop .logOr l r => do
        match ← evalPExpr prog genv fuel env st l with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val (.bool true) st1 => .ok (.val (.bool true) st1)
        | .val (.bool false) st1 => do
            match ← evalPExpr prog genv fuel env st1 r with
            | .thrown k m st2 => .ok (.thrown k m st2)
            | .val (.bool b) st2 => .ok (.val (.bool b) st2)
            | .val _ _ => .error (.typeError "|| rhs must be bool")
        | .val _ _ => .error (.typeError "|| lhs must be bool")
    | .binop op l r => do
        match ← evalPExpr prog genv fuel env st l with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val v1 st1 =>
            match ← evalPExpr prog genv fuel env st1 r with
            | .thrown k m st2 => .ok (.thrown k m st2)
            | .val v2 st2 => do
                let res ← evalPBinOp op v1 v2
                .ok (.val res st2)
    | .instanceofBytes e1 => do
        match ← evalPExpr prog genv fuel env st e1 with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val v st1 => .ok (.val (.bool (pvalIsBytes v)) st1)
    | .cond c t f => do
        match ← evalPExpr prog genv fuel env st c with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val (.bool true) st1 => evalPExpr prog genv fuel env st1 t
        | .val (.bool false) st1 => evalPExpr prog genv fuel env st1 f
        | .val _ _ => .error (.typeError "cond must be bool")
    | .template parts => do
        match ← evalPExprs prog genv fuel env st parts with
        | .inr (k, m, st1) => .ok (.thrown k m st1)
        | .inl (vs, st1) =>
            let s := vs.foldl (fun acc v => acc ++ pvalToString v) ""
            .ok (.val (.str s) st1)
    | .newUint8Array arg => do
        match ← evalPExpr prog genv fuel env st arg with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val (.num f) st1 => do
            let n ← pAsSafeNat f
            .ok (.val (.bytes (List.replicate n 0#8)) st1)
        | .val .wasmMemBuffer st1 => .ok (.val .memView st1)
        | .val _ _ => .error (.typeError "new Uint8Array arg mismatch")
    | .newWasmModule arg => do
        match ← evalPExpr prog genv fuel env st arg with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val (.bytes bs) st1 =>
            match Wasm.Decode.decodeModule (bs.map UInt8.ofBitVec) with
            | .ok mod => .ok (.val (.wasmMod mod) st1)
            | .error msg => .error (.wasmError msg)
        | .val _ _ => .error (.typeError "new WebAssembly.Module requires bytes")
    | .newWasmInstance arg => do
        match ← evalPExpr prog genv fuel env st arg with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val (.wasmMod mod) st1 =>
            let st2 : PubState := { st1 with wasmMod := some mod, wasmMem := Wasm.initMem mod }
            .ok (.val .wasmInstance st2)
        | .val _ _ => .error (.typeError "new WebAssembly.Instance requires module")
    | .call fn args => do
        match ← evalPExprs prog genv fuel env st args with
        | .inr (k, m, st1) => .ok (.thrown k m st1)
        | .inl (vs, st1) =>
            match fn, vs with
            | "String", [v] => .ok (.val (.str (pvalToString v)) st1)
            | "randomFillSync", [.memView, .num foff, .num flen] => do
                let off ← pAsSafeNat foff
                let n ← pAsSafeNat flen
                match st1.rngTape with
                | bs :: rest =>
                    if bs.length == n then
                      if off + n ≤ st1.wasmMem.size then
                        let m' := Wasm.writeBytes st1.wasmMem off bs
                        .ok (.val .memView { st1 with wasmMem := m', rngTape := rest })
                      else .error (.rangeError "randomFillSync out of bounds")
                    else .error (.rngError "randomFillSync length mismatch")
                | [] => .error (.rngError "randomFillSync tape exhausted")
            | _, _ => evalPCall prog genv fuel fn vs st1
    | .mcall obj method args => do
        match ← evalPExpr prog genv fuel env st obj with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val vo st1 =>
            match ← evalPExprs prog genv fuel env st1 args with
            | .inr (k, m, st2) => .ok (.thrown k m st2)
            | .inl (vs, st2) =>
                match vo, method, vs with
                | .mathObj, "floor", [.num f] =>
                    match Float64.floor f with
                    | some z => do let r ← pCheckSafeInt z; .ok (.val r st2)
                    | none => .error (.typeError "Math.floor non-finite")
                | .mathObj, "clz32", [.num f] => do
                    let z ← pAsSafeInt f
                    .ok (.val (pNumOfNat (ecmaClz32 z)) st2)
                | .objectObj, "freeze", [v] => .ok (.val v st2)
                | .objectObj, "hasOwn", [.obj fields, .str k] =>
                    .ok (.val (.bool ((pObjGet fields k).isSome)) st2)
                | .objectObj, "hasOwn", [.obj _, _] =>
                    .ok (.val (.bool false) st2)
                | .bytes bs, "subarray", [.num fs, .num fe] => do
                    let s ← pAsSafeNat fs
                    let e ← pAsSafeNat fe
                    if s ≤ e ∧ e ≤ bs.length then
                      .ok (.val (.bytes ((bs.drop s).take (e - s))) st2)
                    else .error (.rangeError "subarray bounds")
                | .memView, "set", [.bytes bs, .num foff] => do
                    let off ← pAsSafeNat foff
                    if off + bs.length ≤ st2.wasmMem.size then
                      let m' := Wasm.writeBytes st2.wasmMem off bs
                      .ok (.val .undef { st2 with wasmMem := m' })
                    else .error (.rangeError "memView.set out of bounds")
                | .memView, "slice", [.num fs, .num fe] => do
                    let s ← pAsSafeNat fs
                    let e ← pAsSafeNat fe
                    if s ≤ e ∧ e ≤ st2.wasmMem.size then
                      .ok (.val (.bytes (Wasm.readBytes st2.wasmMem s (e - s))) st2)
                    else .error (.rangeError "memView.slice out of bounds")
                | .memView, "fill", [.num fv, .num fs, .num fe] => do
                    let v ← pAsSafeNat fv
                    let s ← pAsSafeNat fs
                    let e ← pAsSafeNat fe
                    if s ≤ e ∧ e ≤ st2.wasmMem.size then
                      match Wasm.memFill st2.wasmMem s (BitVec.ofNat 8 (v % 256)) (e - s) with
                      | .ok m' => .ok (.val .undef { st2 with wasmMem := m' })
                      | .error _ => .error (.rangeError "memView.fill failed")
                    else .error (.rangeError "memView.fill out of bounds")
                | .wasmExports, fn, argVals => do
                    let wargs ← toWasmI32Args argVals
                    match st2.wasmMod with
                    | none => .error (.wasmError "no wasm module instantiated")
                    | some mod =>
                        match Wasm.evalExport mod fuel fn wargs st2.wasmMem with
                        | .error .outOfFuel => .error .outOfFuel
                        | .error _ => .error (.wasmError s!"wasm export {fn} trapped")
                        | .ok (retVals, mem', tr) =>
                            let st3 : PubState := { st2 with wasmMem := mem', leak := st2.leak ++ tr }
                            match retVals with
                            | [] => .ok (.val .undef st3)
                            | [.i32 r] => .ok (.val (pNumOfNat r.toNat) st3)
                            | _ => .error (.wasmError s!"unexpected wasm return from {fn}")
                | _, _, _ => .error (.typeError s!"unsupported method .{method}")

def evalPExprs (prog : PProgram) (genv : PEnv) :
    Nat → PEnv → PubState → List PExpr → PM (Sum (List PVal × PubState) (PErrorKind × String × PubState))
  | 0, _, _, _ => .error .outOfFuel
  | _, _, st, [] => .ok (.inl ([], st))
  | fuel + 1, env, st, e :: es => do
      match ← evalPExpr prog genv fuel env st e with
      | .thrown k m st1 => .ok (.inr (k, m, st1))
      | .val v st1 =>
          match ← evalPExprs prog genv fuel env st1 es with
          | .inr err => .ok (.inr err)
          | .inl (vs, st2) => .ok (.inl (v :: vs, st2))

def evalPFields (prog : PProgram) (genv : PEnv) :
    Nat → PEnv → PubState → List (String × PExpr) →
    PM (Sum (List (String × PVal) × PubState) (PErrorKind × String × PubState))
  | 0, _, _, _ => .error .outOfFuel
  | _, _, st, [] => .ok (.inl ([], st))
  | fuel + 1, env, st, (k, e) :: rest => do
      match ← evalPExpr prog genv fuel env st e with
      | .thrown kind msg st1 => .ok (.inr (kind, msg, st1))
      | .val v st1 =>
          match ← evalPFields prog genv fuel env st1 rest with
          | .inr err => .ok (.inr err)
          | .inl (kvs, st2) => .ok (.inl ((k, v) :: kvs, st2))

def evalPWhile (prog : PProgram) (genv : PEnv) :
    Nat → PEnv → PubState → PExpr → List PStmt → PM PStmtRes
  | 0, _, _, _, _ => .error .outOfFuel
  | fuel + 1, env, st, cond, body => do
      match ← evalPExpr prog genv fuel env st cond with
      | .thrown k m st1 => .ok (.thrown k m st1)
      | .val (.bool false) st1 => .ok (.next env st1)
      | .val (.bool true) st1 => do
          match ← evalPStmts prog genv fuel env st1 body with
          | .next env1 st2 => evalPWhile prog genv fuel env1 st2 cond body
          | .ret v st2 => .ok (.ret v st2)
          | .thrown k m st2 => .ok (.thrown k m st2)
      | .val _ _ => .error (.typeError "while condition must be bool")

def evalPStmt (prog : PProgram) (genv : PEnv) : Nat → PEnv → PubState → PStmt → PM PStmtRes
  | 0, _, _, _ => .error .outOfFuel
  | fuel + 1, env, st, s =>
    match s with
    | .decl name init => do
        match ← evalPExpr prog genv fuel env st init with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val v st1 => .ok (.next (pEnvDecl env name v) st1)
    | .assign name val => do
        match ← evalPExpr prog genv fuel env st val with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val v st1 => .ok (.next (pEnvSet env name v) st1)
    | .expr e => do
        match ← evalPExpr prog genv fuel env st e with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val _ st1 => .ok (.next env st1)
    | .ifStmt cond thn els => do
        match ← evalPExpr prog genv fuel env st cond with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val (.bool true) st1 => evalPStmts prog genv fuel env st1 thn
        | .val (.bool false) st1 => evalPStmts prog genv fuel env st1 els
        | .val _ _ => .error (.typeError "if condition must be bool")
    | .whileStmt cond body => evalPWhile prog genv fuel env st cond body
    | .ret e => do
        match ← evalPExpr prog genv fuel env st e with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val v st1 => .ok (.ret v st1)
    | .throwErr kind msgExpr => do
        match ← evalPExpr prog genv fuel env st msgExpr with
        | .thrown k m st1 => .ok (.thrown k m st1)
        | .val (.str m) st1 => .ok (.thrown kind m st1)
        | .val v st1 => .ok (.thrown kind (pvalToString v) st1)
    | .tryFinally body fin => do
        let bodyRes ← evalPStmts prog genv fuel env st body
        let (envFin, st1) := match bodyRes with
          | .next env1 st1 => (env1, st1)
          | .ret _ st1 => (env, st1)
          | .thrown _ _ st1 => (env, st1)
        let finRes ← evalPStmts prog genv fuel envFin st1 fin
        match finRes with
        | .thrown k m st2 => .ok (.thrown k m st2)
        | .ret v st2 => .ok (.ret v st2)
        | .next _ st2 =>
            match bodyRes with
            | .next env1 _ => .ok (.next env1 st2)
            | .ret v _ => .ok (.ret v st2)
            | .thrown k m _ => .ok (.thrown k m st2)

def evalPStmts (prog : PProgram) (genv : PEnv) : Nat → PEnv → PubState → List PStmt → PM PStmtRes
  | 0, _, _, _ => .error .outOfFuel
  | _, env, st, [] => .ok (.next env st)
  | fuel + 1, env, st, s :: ss => do
      match ← evalPStmt prog genv fuel env st s with
      | .next env1 st1 => evalPStmts prog genv fuel env1 st1 ss
      | .ret v st1 => .ok (.ret v st1)
      | .thrown k m st1 => .ok (.thrown k m st1)

def bindPParams (prog : PProgram) (genv : PEnv) :
    Nat → PEnv → PubState → List PParam → List PVal →
    PM (Sum (PEnv × PubState) (PErrorKind × String × PubState))
  | 0, _, _, _, _ => .error .outOfFuel
  | _, env, st, [], _ => .ok (.inl (env, st))
  | fuel + 1, env, st, p :: ps, args =>
      let (headOpt, tailArgs) := match args with
        | [] => (none, [])
        | a :: rest => (some a, rest)
      match headOpt with
      | some v =>
          match v with
          | .undef =>
              match p.defaultVal with
              | some dExpr => do
                  match ← evalPExpr prog genv fuel env st dExpr with
                  | .thrown k m st1 => .ok (.inr (k, m, st1))
                  | .val dv st1 => bindPParams prog genv fuel (pEnvDecl env p.name dv) st1 ps tailArgs
              | none => bindPParams prog genv fuel (pEnvDecl env p.name .undef) st ps tailArgs
          | _ => bindPParams prog genv fuel (pEnvDecl env p.name v) st ps tailArgs
      | none =>
          match p.defaultVal with
          | some dExpr => do
              match ← evalPExpr prog genv fuel env st dExpr with
              | .thrown k m st1 => .ok (.inr (k, m, st1))
              | .val dv st1 => bindPParams prog genv fuel (pEnvDecl env p.name dv) st1 ps tailArgs
          | none => bindPParams prog genv fuel (pEnvDecl env p.name .undef) st ps tailArgs

def evalPCall (prog : PProgram) (genv : PEnv) : Nat → String → List PVal → PubState → PM PExprRes
  | 0, _, _, _ => .error .outOfFuel
  | fuel + 1, fnName, args, st =>
      match pLookupFn prog.funcs fnName with
      | none => .error (.unboundFn fnName)
      | some fn => do
          match ← bindPParams prog genv fuel genv st fn.params args with
          | .inr (k, m, st1) => .ok (.thrown k m st1)
          | .inl (env0, st1) =>
              match ← evalPStmts prog genv fuel env0 st1 fn.body with
              | .next _ st2 => .ok (.val .undef st2)
              | .ret v st2 => .ok (.val v st2)
              | .thrown k m st2 => .ok (.thrown k m st2)

end

/-- Initialize module top-level constants sequentially (including `new WebAssembly.Module`
    and `new WebAssembly.Instance`). -/
def evalPConsts (prog : PProgram) (fuel : Nat) (genv : PEnv) (st : PubState) :
    List PConst → PM (PEnv × PubState)
  | [] => .ok (genv, st)
  | c :: cs => do
      match ← evalPExpr prog genv fuel genv st c.init with
      | .thrown _ msg _ => .error (.wasmError s!"const {c.name} threw: {msg}")
      | .val v st1 => evalPConsts prog fuel (pEnvDecl genv c.name v) st1 cs

/-- Boot the full module (`dist/params.js` + `dist/index.js`) from the compiled Wasm bytes. -/
def bootPublicProgram (prog : PProgram) (fuel : Nat) (wasmBytes : List (BitVec 8))
    (rngTape : List (List (BitVec 8)) := []) : PM (PEnv × PubState) :=
  evalPConsts prog fuel (initialPubGlobals wasmBytes) (emptyPubState rngTape) prog.consts

/-! ## Fuel-Erased Big-Step Relational Predicates -/

def PEvalTo (prog : PProgram) (genv env : PEnv) (st : PubState) (e : PExpr) (res : PExprRes) : Prop :=
  ∃ fuel, evalPExpr prog genv fuel env st e = .ok res

def PExecStmt (prog : PProgram) (genv env : PEnv) (st : PubState) (s : PStmt) (res : PStmtRes) : Prop :=
  ∃ fuel, evalPStmt prog genv fuel env st s = .ok res

def PExecStmts (prog : PProgram) (genv env : PEnv) (st : PubState) (ss : List PStmt) (res : PStmtRes) : Prop :=
  ∃ fuel, evalPStmts prog genv fuel env st ss = .ok res

def PRunsTo (prog : PProgram) (genv : PEnv) (fnName : String) (args : List PVal)
    (st : PubState) (res : PExprRes) : Prop :=
  ∃ fuel, evalPCall prog genv fuel fnName args st = .ok res

def PBootsTo (prog : PProgram) (wasmBytes : List (BitVec 8))
    (rngTape : List (List (BitVec 8))) (genv : PEnv) (st : PubState) : Prop :=
  ∃ fuel, bootPublicProgram prog fuel wasmBytes rngTape = .ok (genv, st)

end PublicJS
