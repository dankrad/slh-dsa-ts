import CoreJS.EcmaNumbers
import CoreJS.Syntax
import Wasm.Host

/-!
# CoreJS Runnable Big-Step ECMA-262 Interpreter

Fuel-bounded big-step operational semantics for the CoreJS AST (\`CoreJS.Syntax\`),
using explicit IEEE-754 binary64 numbers (\`Float64\`), signed Int32 bitwise
intermediates, arbitrary-precision \`BigInt\`, \`Uint8Array\` bytes, JS arrays,
JS objects, and first-class function references (\`fnRef\`, e.g. \`VERIFIED_PRIMITIVES\`).

- Runnable in Lean (\`evalCall\`, \`evalConsts\`) for differential testing vs. Node/V8.
- Monotone in fuel (\`eval_mono\`), yielding fuel-free relational \`EvalTo\`,
  \`ExecStmts\`, and \`RunsTo\` predicates with compositional big-step rules.
-/

namespace CoreJS

inductive JSError where
  | outOfFuel
  | unboundVar (name : String)
  | unboundFn (name : String)
  | typeError (msg : String)
  | rangeError (msg : String)
  | overflow
  deriving DecidableEq, Repr

inductive JSVal where
  | num   (f : Float64)
  | big   (z : Int)
  | str   (s : String)
  | bool  (b : Bool)
  | null
  | bytes (bs : List (BitVec 8))
  | arr   (elems : List JSVal)
  | obj   (fields : List (String × JSVal))
  | fnRef (name : String)
  deriving Repr

abbrev JSM (α : Type) := Except JSError α
abbrev Env := List (String × JSVal)

def envLookup : Env → String → Option JSVal
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else envLookup rest name

def envSet : Env → String → JSVal → Env
  | [], name, v => [(name, v)]
  | (k, v0) :: rest, name, v =>
      if k == name then (k, v) :: rest else (k, v0) :: envSet rest name v

def envDecl (env : Env) (name : String) (v : JSVal) : Env := (name, v) :: env

def lookupFn (fns : List FnDef) (name : String) : Option FnDef :=
  fns.find? (fun f => f.name == name)

def objGet : List (String × JSVal) → String → Option JSVal
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else objGet rest name

def jsNumOfNat (n : Nat) : JSVal := .num (Float64.ofSafeInt (Int.ofNat n))
def jsNumOfInt (z : Int) : JSVal := .num (Float64.ofSafeInt z)

def asSafeInt (f : Float64) : JSM Int :=
  match Float64.toIntExact f with
  | some z => if z.natAbs ≤ MAX_SAFE then .ok z else .error .overflow
  | none => .error (.typeError "non-integer Float64")

def asSafeNat (f : Float64) : JSM Nat := do
  let z ← asSafeInt f
  if z ≥ 0 then .ok z.toNat else .error .overflow

def checkSafeInt (z : Int) : JSM JSVal :=
  if z.natAbs ≤ MAX_SAFE then .ok (.num (Float64.ofSafeInt z)) else .error .overflow

/-! ## Unary and binary ECMA-262 operators -/

def evalUnOp (op : UnOp) (v : JSVal) : JSM JSVal :=
  match op, v with
  | .bitNot, .num f => do
      let z ← asSafeInt f
      .ok (.num (Float64.ofSafeInt (ecmaBitNot z)))
  | .logNot, .bool b => .ok (.bool (!b))
  | _, _ => .error (.typeError "unary op type mismatch")

def evalBinOp (op : BinOp) (v1 v2 : JSVal) : JSM JSVal :=
  match op, v1, v2 with
  -- Number arithmetic
  | .add, .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; checkSafeInt (a + b)
  | .sub, .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; checkSafeInt (a - b)
  | .mul, .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; checkSafeInt (a * b)
  | .div, .num f1, .num f2 => do
      let a ← asSafeNat f1; let b ← asSafeNat f2
      if b > 0 then .ok (.num (Float64.divNat a b)) else .error (.rangeError "div by zero")
  | .mod, .num f1, .num f2 => do
      let a ← asSafeNat f1; let b ← asSafeNat f2
      if b > 0 then .ok (jsNumOfNat (a % b)) else .error (.rangeError "mod by zero")
  -- Number 32-bit bitwise (signed Int32 result!) & unsigned right shift (Uint32 result!)
  | .bitAnd, .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; .ok (jsNumOfInt (ecmaBitAnd a b))
  | .bitOr,  .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; .ok (jsNumOfInt (ecmaBitOr a b))
  | .bitXor, .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; .ok (jsNumOfInt (ecmaBitXor a b))
  | .shl,    .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; .ok (jsNumOfInt (ecmaShl a b))
  | .shr,    .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; .ok (jsNumOfInt (ecmaShr a b))
  | .ushr,   .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; .ok (jsNumOfNat (ecmaUshr a b))
  -- Number comparisons
  | .eq,  .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; .ok (.bool (a == b))
  | .neq, .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; .ok (.bool (a != b))
  | .lt,  .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; .ok (.bool (decide (a < b)))
  | .gt,  .num f1, .num f2 => do let a ← asSafeInt f1; let b ← asSafeInt f2; .ok (.bool (decide (a > b)))
  -- String equality
  | .eq,  .str s1, .str s2 => .ok (.bool (s1 == s2))
  | .neq, .str s1, .str s2 => .ok (.bool (s1 != s2))
  -- Bool equality
  | .eq,  .bool b1, .bool b2 => .ok (.bool (b1 == b2))
  | .neq, .bool b1, .bool b2 => .ok (.bool (b1 != b2))
  -- BigInt ops (exact arbitrary-precision non-negative / integer arithmetic)
  | .add, .big a, .big b => .ok (.big (a + b))
  | .sub, .big a, .big b => .ok (.big (a - b))
  | .mul, .big a, .big b => .ok (.big (a * b))
  | .shl, .big a, .big b =>
      if a ≥ 0 ∧ b ≥ 0 then .ok (.big (Int.ofNat (a.toNat <<< b.toNat)))
      else .error (.rangeError "negative bigint shl")
  | .shr, .big a, .big b =>
      if a ≥ 0 ∧ b ≥ 0 then .ok (.big (Int.ofNat (a.toNat >>> b.toNat)))
      else .error (.rangeError "negative bigint shr")
  | .bitAnd, .big a, .big b =>
      if a ≥ 0 ∧ b ≥ 0 then .ok (.big (Int.ofNat (a.toNat &&& b.toNat)))
      else .error (.rangeError "negative bigint bitAnd")
  | .bitOr, .big a, .big b =>
      if a ≥ 0 ∧ b ≥ 0 then .ok (.big (Int.ofNat (a.toNat ||| b.toNat)))
      else .error (.rangeError "negative bigint bitOr")
  | .bitXor, .big a, .big b =>
      if a ≥ 0 ∧ b ≥ 0 then .ok (.big (Int.ofNat (a.toNat ^^^ b.toNat)))
      else .error (.rangeError "negative bigint bitXor")
  | .eq,  .big a, .big b => .ok (.bool (a == b))
  | .neq, .big a, .big b => .ok (.bool (a != b))
  | .lt,  .big a, .big b => .ok (.bool (decide (a < b)))
  | .gt,  .big a, .big b => .ok (.bool (decide (a > b)))
  | _, _, _ => .error (.typeError "binary op type mismatch")

/-! ## Built-in ECMA-262 & \`dist/core-runtime.js\` helpers -/

def evalBuiltinCall (fn : String) (args : List JSVal) : Option (JSM JSVal) :=
  match fn, args with
  | "BigInt", [.num f] => some (do let z ← asSafeInt f; .ok (.big z))
  | "Number", [.big z] => some (checkSafeInt z)
  | "zeroBytes", [.num f] => some (do let n ← asSafeNat f; .ok (.bytes (List.replicate n 0)))
  | "sliceBytes", [.bytes bs, .num fs, .num fe] => some (do
      let s ← asSafeNat fs; let e ← asSafeNat fe
      if s ≤ e ∧ e ≤ bs.length then .ok (.bytes ((bs.drop s).take (e - s)))
      else .error (.rangeError "sliceBytes out of bounds"))
  | "concat", [.arr parts] => some (do
      let bsList ← parts.mapM (fun v => match v with
        | .bytes bs => .ok bs
        | _ => .error (.typeError "concat expects bytes"))
      .ok (.bytes bsList.flatten))
  | "bytesFromNumbers", [.arr elems] => some (do
      let bs ← elems.mapM (fun v => match v with
        | .num f => do
            let n ← asSafeNat f
            if n < 256 then .ok (BitVec.ofNat 8 n) else .error (.rangeError "byte out of range")
        | _ => .error (.typeError "bytesFromNumbers expects numbers"))
      .ok (.bytes bs))
  | "concatNums", [.arr a, .arr b] => some (.ok (.arr (a ++ b)))
  | _, _ => none

/-! ## WebAssembly host-backed primitive calls -/

def wasmErrToJS : Wasm.WasmError → JSError
  | .outOfFuel => .outOfFuel
  | .outOfBounds _ _ _ => .rangeError "wasm outOfBounds"
  | .typeError msg => .typeError msg
  | _ => .rangeError "wasm error"

def evalWasmHostCall (fuel : Nat) (fn : String) (args : List JSVal) : JSM JSVal :=
  match fn, args with
  | "sha256Core", [.bytes msg] =>
      match Wasm.Host.evalSha256Host fuel msg with
      | .ok out => .ok (.bytes out)
      | .error e => .error (wasmErrToJS e)
  | "sha512Core", [.bytes msg] =>
      match Wasm.Host.evalSha512Host fuel msg with
      | .ok out => .ok (.bytes out)
      | .error e => .error (wasmErrToJS e)
  | "shake256Core", [.bytes msg, .num fOut] => do
      let outLen ← asSafeNat fOut
      match Wasm.Host.evalShake256Host fuel msg outLen with
      | .ok out => .ok (.bytes out)
      | .error e => .error (wasmErrToJS e)
  | "hmacSha256Core", [.bytes key, .bytes msg] =>
      match Wasm.Host.evalHmacSha256Host fuel key msg with
      | .ok out => .ok (.bytes out)
      | .error e => .error (wasmErrToJS e)
  | "hmacSha512Core", [.bytes key, .bytes msg] =>
      match Wasm.Host.evalHmacSha512Host fuel key msg with
      | .ok out => .ok (.bytes out)
      | .error e => .error (wasmErrToJS e)
  | "bytesEqualCore", [.bytes a, .bytes b] =>
      match Wasm.Host.evalBytesEqualHost fuel a b with
      | .ok eq => .ok (.bool eq)
      | .error e => .error (wasmErrToJS e)
  | _, _ => .error (.typeError s!"wasm host call mismatch: {fn}")

theorem evalWasmHostCall_mono {f1 f2 fn args v} (hle : f1 ≤ f2)
    (h : evalWasmHostCall f1 fn args = .ok v) : evalWasmHostCall f2 fn args = .ok v := by
  unfold evalWasmHostCall at h ⊢
  split at h
  · split at h
    · rename_i out he; rw [Wasm.Host.evalSha256Host_mono hle he]; exact h
    · cases h
  · split at h
    · rename_i out he; rw [Wasm.Host.evalSha512Host_mono hle he]; exact h
    · cases h
  · simp only [bind, Except.bind] at h ⊢
    cases hs : asSafeNat _ with
    | error _ => rw [hs] at h; cases h
    | ok outLen =>
      simp only [hs] at h ⊢
      split at h
      · rename_i out he; rw [Wasm.Host.evalShake256Host_mono hle he]; exact h
      · cases h
  · split at h
    · rename_i out he; rw [Wasm.Host.evalHmacSha256Host_mono hle he]; exact h
    · cases h
  · split at h
    · rename_i out he; rw [Wasm.Host.evalHmacSha512Host_mono hle he]; exact h
    · cases h
  · split at h
    · rename_i eq he; rw [Wasm.Host.evalBytesEqualHost_mono hle he]; exact h
    · cases h
  · cases h

/-! ## Fuel-bounded big-step evaluator -/

inductive StmtRes where
  | cont (env : Env)
  | returned (v : JSVal)
  deriving Repr

mutual

def evalExpr (prog : Program) (globals : Env) : Nat → Env → Expr → JSM JSVal
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, env, e =>
    match e with
    | .num n => .ok (jsNumOfNat n)
    | .big n => .ok (.big (Int.ofNat n))
    | .str s => .ok (.str s)
    | .bool b => .ok (.bool b)
    | .null => .ok .null
    | .var name =>
        match envLookup env name with
        | some v => .ok v
        | none =>
          match envLookup globals name with
          | some v => .ok v
          | none =>
            match lookupFn prog.fns name with
            | some _ => .ok (.fnRef name)
            | none =>
              if Wasm.Host.isWasmHostFn name then .ok (.fnRef name)
              else .error (.unboundVar name)
    | .arr elems => do
        let vs ← evalExprList prog globals fuel env elems
        .ok (.arr vs)
    | .obj fields => do
        let fvs ← evalFieldList prog globals fuel env fields
        .ok (.obj fvs)
    | .prop recv field => do
        let rv ← evalExpr prog globals fuel env recv
        match rv, field with
        | .bytes bs, "length" =>
            if bs.length ≤ MAX_SAFE then .ok (jsNumOfNat bs.length) else .error .overflow
        | .arr xs, "length" =>
            if xs.length ≤ MAX_SAFE then .ok (jsNumOfNat xs.length) else .error .overflow
        | .obj fvs, _ =>
            match objGet fvs field with
            | some v => .ok v
            | none => .error (.typeError s!"missing field {field}")
        | _, _ => .error (.typeError s!"prop access {field}")
    | .index recv idx => do
        let rv ← evalExpr prog globals fuel env recv
        let iv ← evalExpr prog globals fuel env idx
        match iv with
        | .num fi => do
            let i ← asSafeNat fi
            match rv with
            | .bytes bs =>
                if h : i < bs.length then .ok (jsNumOfNat (bs[i]'h).toNat)
                else .error (.rangeError "bytes index out of bounds")
            | .arr xs =>
                if h : i < xs.length then .ok (xs[i]'h)
                else .error (.rangeError "array index out of bounds")
            | _ => .error (.typeError "index on non-array")
        | _ => .error (.typeError "index not a number")
    | .unop op e1 => do
        let v1 ← evalExpr prog globals fuel env e1
        evalUnOp op v1
    | .binop op e1 e2 => do
        let v1 ← evalExpr prog globals fuel env e1
        let v2 ← evalExpr prog globals fuel env e2
        evalBinOp op v1 v2
    | .cond c t f => do
        let cv ← evalExpr prog globals fuel env c
        match cv with
        | .bool true  => evalExpr prog globals fuel env t
        | .bool false => evalExpr prog globals fuel env f
        | _ => .error (.typeError "ternary condition not bool")
    | .call fn args => do
        let vs ← evalExprList prog globals fuel env args
        match evalBuiltinCall fn vs with
        | some r => r
        | none => evalCall prog globals fuel fn vs
    | .mcall recv method args =>
        match recv, method with
        | .var "Math", "floor" => do
            let vs ← evalExprList prog globals fuel env args
            match vs with
            | [.num f] =>
                match Float64.floor f with
                | some z => checkSafeInt z
                | none => .error (.rangeError "Math.floor non-finite")
            | _ => .error (.typeError "Math.floor args")
        | .var "Math", "clz32" => do
            let vs ← evalExprList prog globals fuel env args
            match vs with
            | [.num f] => do let z ← asSafeInt f; .ok (jsNumOfNat (ecmaClz32 z))
            | _ => .error (.typeError "Math.clz32 args")
        | .var "Object", "freeze" => do
            let vs ← evalExprList prog globals fuel env args
            match vs with
            | [v] => .ok v
            | _ => .error (.typeError "Object.freeze args")
        | _, _ => do
            let rv ← evalExpr prog globals fuel env recv
            let vs ← evalExprList prog globals fuel env args
            match rv with
            | .obj fvs =>
                match objGet fvs method with
                | some (.fnRef fnName) => evalCall prog globals fuel fnName vs
                | _ => .error (.typeError s!"method {method} not a function")
            | _ => .error (.typeError s!"mcall {method} on non-object")

def evalExprList (prog : Program) (globals : Env) : Nat → Env → List Expr → JSM (List JSVal)
  | 0, _, _ => .error .outOfFuel
  | _, _, [] => .ok []
  | fuel + 1, env, e :: es => do
      let v ← evalExpr prog globals fuel env e
      let vs ← evalExprList prog globals fuel env es
      .ok (v :: vs)

def evalFieldList (prog : Program) (globals : Env) : Nat → Env → List (String × Expr) → JSM (List (String × JSVal))
  | 0, _, _ => .error .outOfFuel
  | _, _, [] => .ok []
  | fuel + 1, env, (k, e) :: rest => do
      let v ← evalExpr prog globals fuel env e
      let rvs ← evalFieldList prog globals fuel env rest
      .ok ((k, v) :: rvs)

def execStmt (prog : Program) (globals : Env) : Nat → Env → Stmt → JSM StmtRes
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, env, s =>
    match s with
    | .decl name init => do
        let v ← evalExpr prog globals fuel env init
        .ok (.cont (envDecl env name v))
    | .assign name rhs => do
        let v ← evalExpr prog globals fuel env rhs
        .ok (.cont (envSet env name v))
    | .push arrName elem => do
        let v ← evalExpr prog globals fuel env elem
        match envLookup env arrName with
        | some (.arr xs) => .ok (.cont (envSet env arrName (.arr (xs ++ [v]))))
        | _ => .error (.typeError s!"push on non-array {arrName}")
    | .ifStmt cond thenB elseB => do
        let cv ← evalExpr prog globals fuel env cond
        match cv with
        | .bool true  => execStmts prog globals fuel env thenB
        | .bool false => execStmts prog globals fuel env elseB
        | _ => .error (.typeError "if condition not bool")
    | .forRange idxVar bound body => do
        let bv ← evalExpr prog globals fuel env bound
        match bv with
        | .num fb => do
            let n ← asSafeNat fb
            execForGo prog globals fuel (envDecl env idxVar (jsNumOfNat 0)) idxVar 0 n body
        | _ => .error (.typeError "forRange bound not number")
    | .whileStmt cond body =>
        execWhileGo prog globals fuel env cond body
    | .ret e => do
        let v ← evalExpr prog globals fuel env e
        .ok (.returned v)

def execForGo (prog : Program) (globals : Env) : Nat → Env → String → Nat → Nat → List Stmt → JSM StmtRes
  | 0, _, _, _, _, _ => .error .outOfFuel
  | fuel + 1, env, idxVar, i, n, body =>
      if i < n then do
        let r ← execStmts prog globals fuel (envSet env idxVar (jsNumOfNat i)) body
        match r with
        | .returned v => .ok (.returned v)
        | .cont env' =>
            -- Drop block-local bindings added inside body? No: envSet updates outer vars,
            -- and next iteration re-declares fresh inner locals (shadowing cleanly via envDecl).
            execForGo prog globals fuel env' idxVar (i + 1) n body
      else
        .ok (.cont env)

def execWhileGo (prog : Program) (globals : Env) : Nat → Env → Expr → List Stmt → JSM StmtRes
  | 0, _, _, _ => .error .outOfFuel
  | fuel + 1, env, cond, body => do
      let cv ← evalExpr prog globals fuel env cond
      match cv with
      | .bool false => .ok (.cont env)
      | .bool true => do
          let r ← execStmts prog globals fuel env body
          match r with
          | .returned v => .ok (.returned v)
          | .cont env' => execWhileGo prog globals fuel env' cond body
      | _ => .error (.typeError "while condition not bool")

def execStmts (prog : Program) (globals : Env) : Nat → Env → List Stmt → JSM StmtRes
  | 0, _, _ => .error .outOfFuel
  | _, env, [] => .ok (.cont env)
  | fuel + 1, env, s :: ss => do
      let r ← execStmt prog globals fuel env s
      match r with
      | .returned v => .ok (.returned v)
      | .cont env' => execStmts prog globals fuel env' ss

def evalCall (prog : Program) (globals : Env) : Nat → String → List JSVal → JSM JSVal
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, fnName, args =>
      match lookupFn prog.fns fnName with
      | none =>
          if Wasm.Host.isWasmHostFn fnName then evalWasmHostCall fuel fnName args
          else .error (.unboundFn fnName)
      | some f =>
          if f.params.length == args.length then
            let initEnv := (f.params.zip args).reverse
            match execStmts prog globals fuel initEnv f.body with
            | .ok (.returned v) => .ok v
            | .ok (.cont _) => .error (.typeError s!"function {fnName} fell off end")
            | .error e => .error e
          else .error (.typeError s!"arity mismatch calling {fnName}")

end

/-- Evaluate top-level \`consts\` sequentially to build the module's global environment. -/
def evalConsts (prog : Program) (fuel : Nat) : JSM Env :=
  prog.consts.foldlM (fun env c => do
    let v ← evalExpr prog env fuel [] c.init
    .ok (envDecl env c.name v)) []

/-! ## Fuel monotonicity & fuel-free relational big-step judgments -/

def EvalTo (prog : Program) (globals env : Env) (e : Expr) (v : JSVal) : Prop :=
  ∃ fuel, evalExpr prog globals fuel env e = .ok v

def ExecTo (prog : Program) (globals env : Env) (ss : List Stmt) (r : StmtRes) : Prop :=
  ∃ fuel, execStmts prog globals fuel env ss = .ok r

def RunsTo (prog : Program) (globals : Env) (fnName : String) (args : List JSVal) (ret : JSVal) : Prop :=
  ∃ fuel, evalCall prog globals fuel fnName args = .ok ret

theorem eval_mono_all (prog : Program) (globals : Env) : ∀ (fuel : Nat),
    (∀ env e v fuel', fuel ≤ fuel' → evalExpr prog globals fuel env e = .ok v → evalExpr prog globals fuel' env e = .ok v) ∧
    (∀ env es vs fuel', fuel ≤ fuel' → evalExprList prog globals fuel env es = .ok vs → evalExprList prog globals fuel' env es = .ok vs) ∧
    (∀ env fs fvs fuel', fuel ≤ fuel' → evalFieldList prog globals fuel env fs = .ok fvs → evalFieldList prog globals fuel' env fs = .ok fvs) ∧
    (∀ env s r fuel', fuel ≤ fuel' → execStmt prog globals fuel env s = .ok r → execStmt prog globals fuel' env s = .ok r) ∧
    (∀ env iv i n b r fuel', fuel ≤ fuel' → execForGo prog globals fuel env iv i n b = .ok r → execForGo prog globals fuel' env iv i n b = .ok r) ∧
    (∀ env c b r fuel', fuel ≤ fuel' → execWhileGo prog globals fuel env c b = .ok r → execWhileGo prog globals fuel' env c b = .ok r) ∧
    (∀ env ss r fuel', fuel ≤ fuel' → execStmts prog globals fuel env ss = .ok r → execStmts prog globals fuel' env ss = .ok r) ∧
    (∀ fn args v fuel', fuel ≤ fuel' → evalCall prog globals fuel fn args = .ok v → evalCall prog globals fuel' fn args = .ok v) := by
  intro fuel; induction fuel with
  | zero =>
    refine ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
            fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
            fun _ _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ h => (by cases h),
            fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | succ fuel ih =>
    rcases ih with ⟨ihE, ihEL, ihFL, ihS, ihF, ihW, ihSS, ihC⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. evalExpr
    · intro env e v fuel' hle hok
      cases fuel' with
      | zero => omega
      | succ fuel' =>
        have hle' : fuel ≤ fuel' := by omega
        cases e <;> simp only [evalExpr] at hok ⊢
        case num | big | str | bool | null | var => exact hok
        case arr elems =>
          cases h1 : evalExprList prog globals fuel env elems with
          | error _ => rw [h1] at hok; cases hok
          | ok vs => rw [h1] at hok; rw [ihEL env elems vs fuel' hle' h1]; exact hok
        case obj fields =>
          cases h1 : evalFieldList prog globals fuel env fields with
          | error _ => rw [h1] at hok; cases hok
          | ok fvs => rw [h1] at hok; rw [ihFL env fields fvs fuel' hle' h1]; exact hok
        case prop recv field =>
          cases h1 : evalExpr prog globals fuel env recv with
          | error _ => rw [h1] at hok; cases hok
          | ok rv => rw [h1] at hok; rw [ihE env recv rv fuel' hle' h1]; exact hok
        case index recv idx =>
          cases h1 : evalExpr prog globals fuel env recv with
          | error _ => rw [h1] at hok; cases hok
          | ok rv =>
            rw [h1] at hok; simp only [bind, Except.bind] at hok ⊢
            cases h2 : evalExpr prog globals fuel env idx with
            | error _ => rw [h2] at hok; cases hok
            | ok iv => rw [h2] at hok; rw [ihE env recv rv fuel' hle' h1, ihE env idx iv fuel' hle' h2]; exact hok
        case unop op e1 =>
          cases h1 : evalExpr prog globals fuel env e1 with
          | error _ => rw [h1] at hok; cases hok
          | ok v1 => rw [h1] at hok; rw [ihE env e1 v1 fuel' hle' h1]; exact hok
        case binop op e1 e2 =>
          cases h1 : evalExpr prog globals fuel env e1 with
          | error _ => rw [h1] at hok; cases hok
          | ok v1 =>
            rw [h1] at hok; simp only [bind, Except.bind] at hok ⊢
            cases h2 : evalExpr prog globals fuel env e2 with
            | error _ => rw [h2] at hok; cases hok
            | ok v2 => rw [h2] at hok; rw [ihE env e1 v1 fuel' hle' h1, ihE env e2 v2 fuel' hle' h2]; exact hok
        case cond c t f =>
          cases h1 : evalExpr prog globals fuel env c with
          | error _ => rw [h1] at hok; cases hok
          | ok cv =>
            rw [h1] at hok; simp only [bind, Except.bind] at hok ⊢
            rw [ihE env c cv fuel' hle' h1]
            cases cv <;> try (cases hok)
            rename_i b; cases b
            · exact ihE env f v fuel' hle' hok
            · exact ihE env t v fuel' hle' hok
        case call fn args =>
          cases h1 : evalExprList prog globals fuel env args with
          | error _ => rw [h1] at hok; cases hok
          | ok vs =>
            rw [h1] at hok; simp only [bind, Except.bind] at hok ⊢
            rw [ihEL env args vs fuel' hle' h1]; dsimp only at hok ⊢
            cases hbi : evalBuiltinCall fn vs with
            | some _ => rw [hbi] at hok; exact hok
            | none => rw [hbi] at hok; exact ihC fn vs v fuel' hle' hok
        case mcall recv method args =>
          split at hok <;> simp only [bind, Except.bind] at hok ⊢
          · cases h1 : evalExprList prog globals fuel env args with
            | error _ => rw [h1] at hok; cases hok
            | ok vs => rw [h1] at hok; rw [ihEL env args vs fuel' hle' h1]; exact hok
          · cases h1 : evalExprList prog globals fuel env args with
            | error _ => rw [h1] at hok; cases hok
            | ok vs => rw [h1] at hok; rw [ihEL env args vs fuel' hle' h1]; exact hok
          · cases h1 : evalExprList prog globals fuel env args with
            | error _ => rw [h1] at hok; cases hok
            | ok vs => rw [h1] at hok; rw [ihEL env args vs fuel' hle' h1]; exact hok
          · cases h1 : evalExpr prog globals fuel env recv with
            | error _ => rw [h1] at hok; cases hok
            | ok rv =>
              rw [h1] at hok
              cases h2 : evalExprList prog globals fuel env args with
              | error _ => rw [h2] at hok; cases hok
              | ok vs =>
                rw [h2] at hok; rw [ihE env recv rv fuel' hle' h1, ihEL env args vs fuel' hle' h2]
                cases rv <;> try (cases hok)
                rename_i fvs; dsimp only at hok ⊢
                cases hobj : objGet fvs method with
                | none => rw [hobj] at hok; cases hok
                | some mv =>
                  rw [hobj] at hok
                  cases mv <;> try (cases hok)
                  rename_i fnName; exact ihC fnName vs v fuel' hle' hok
    -- 2. evalExprList
    · intro env es vs fuel' hle hok
      cases fuel' with
      | zero => omega
      | succ fuel' =>
        have hle' : fuel ≤ fuel' := by omega
        cases es with
        | nil => simp only [evalExprList] at hok ⊢; exact hok
        | cons e es =>
          simp only [evalExprList] at hok ⊢
          cases h1 : evalExpr prog globals fuel env e with
          | error _ => rw [h1] at hok; cases hok
          | ok v1 =>
            rw [h1] at hok
            cases h2 : evalExprList prog globals fuel env es with
            | error _ => rw [h2] at hok; cases hok
            | ok vs' => rw [h2] at hok; rw [ihE env e v1 fuel' hle' h1, ihEL env es vs' fuel' hle' h2]; exact hok
    -- 3. evalFieldList
    · intro env fs fvs fuel' hle hok
      cases fuel' with
      | zero => omega
      | succ fuel' =>
        have hle' : fuel ≤ fuel' := by omega
        cases fs with
        | nil => simp only [evalFieldList] at hok ⊢; exact hok
        | cons kv rest =>
          rcases kv with ⟨k, e⟩
          simp only [evalFieldList] at hok ⊢
          cases h1 : evalExpr prog globals fuel env e with
          | error _ => rw [h1] at hok; cases hok
          | ok v1 =>
            rw [h1] at hok
            cases h2 : evalFieldList prog globals fuel env rest with
            | error _ => rw [h2] at hok; cases hok
            | ok rvs => rw [h2] at hok; rw [ihE env e v1 fuel' hle' h1, ihFL env rest rvs fuel' hle' h2]; exact hok
    -- 4. execStmt
    · intro env s r fuel' hle hok
      cases fuel' with
      | zero => omega
      | succ fuel' =>
        have hle' : fuel ≤ fuel' := by omega
        cases s <;> simp only [execStmt] at hok ⊢
        case decl name init =>
          cases h1 : evalExpr prog globals fuel env init with
          | error _ => rw [h1] at hok; cases hok
          | ok v => rw [h1] at hok; rw [ihE env init v fuel' hle' h1]; exact hok
        case assign name rhs =>
          cases h1 : evalExpr prog globals fuel env rhs with
          | error _ => rw [h1] at hok; cases hok
          | ok v => rw [h1] at hok; rw [ihE env rhs v fuel' hle' h1]; exact hok
        case push arrName elem =>
          cases h1 : evalExpr prog globals fuel env elem with
          | error _ => rw [h1] at hok; cases hok
          | ok v => rw [h1] at hok; rw [ihE env elem v fuel' hle' h1]; exact hok
        case ifStmt cond thenB elseB =>
          cases h1 : evalExpr prog globals fuel env cond with
          | error _ => rw [h1] at hok; cases hok
          | ok cv =>
            rw [h1] at hok; rw [ihE env cond cv fuel' hle' h1]
            cases cv <;> try (cases hok)
            rename_i b; cases b
            · exact ihSS env elseB r fuel' hle' hok
            · exact ihSS env thenB r fuel' hle' hok
        case forRange idxVar bound body =>
          cases h1 : evalExpr prog globals fuel env bound with
          | error _ => rw [h1] at hok; cases hok
          | ok bv =>
            rw [h1] at hok; rw [ihE env bound bv fuel' hle' h1]
            cases bv <;> try (cases hok)
            rename_i fb; simp only [bind, Except.bind] at hok ⊢
            cases h2 : asSafeNat fb with
            | error _ => rw [h2] at hok; cases hok
            | ok n => rw [h2] at hok; exact ihF (envDecl env idxVar (jsNumOfNat 0)) idxVar 0 n body r fuel' hle' hok
        case whileStmt cond body => exact ihW env cond body r fuel' hle' hok
        case ret e =>
          cases h1 : evalExpr prog globals fuel env e with
          | error _ => rw [h1] at hok; cases hok
          | ok v => rw [h1] at hok; rw [ihE env e v fuel' hle' h1]; exact hok
    -- 5. execForGo
    · intro env iv i n b r fuel' hle hok
      cases fuel' with
      | zero => omega
      | succ fuel' =>
        have hle' : fuel ≤ fuel' := by omega
        simp only [execForGo] at hok ⊢
        by_cases hlt : i < n
        · simp only [hlt, ↓reduceIte] at hok ⊢
          cases h1 : execStmts prog globals fuel (envSet env iv (jsNumOfNat i)) b with
          | error _ => rw [h1] at hok; cases hok
          | ok r1 =>
            rw [h1] at hok; rw [ihSS _ b r1 fuel' hle' h1]
            cases r1 with
            | returned v => exact hok
            | cont env' => exact ihF env' iv (i + 1) n b r fuel' hle' hok
        · simp only [hlt, ↓reduceIte] at hok ⊢; exact hok
    -- 6. execWhileGo
    · intro env c b r fuel' hle hok
      cases fuel' with
      | zero => omega
      | succ fuel' =>
        have hle' : fuel ≤ fuel' := by omega
        simp only [execWhileGo] at hok ⊢
        cases h1 : evalExpr prog globals fuel env c with
        | error _ => rw [h1] at hok; cases hok
        | ok cv =>
          rw [h1] at hok; rw [ihE env c cv fuel' hle' h1]
          cases cv <;> try (cases hok)
          rename_i cb; cases cb
          · exact hok
          · cases h2 : execStmts prog globals fuel env b with
            | error _ => rw [h2] at hok; cases hok
            | ok r1 =>
              rw [h2] at hok; rw [ihSS env b r1 fuel' hle' h2]
              cases r1 with
              | returned v => exact hok
              | cont env' => exact ihW env' c b r fuel' hle' hok
    -- 7. execStmts
    · intro env ss r fuel' hle hok
      cases fuel' with
      | zero => omega
      | succ fuel' =>
        have hle' : fuel ≤ fuel' := by omega
        cases ss with
        | nil => simp only [execStmts] at hok ⊢; exact hok
        | cons s ss =>
          simp only [execStmts] at hok ⊢
          cases h1 : execStmt prog globals fuel env s with
          | error _ => rw [h1] at hok; cases hok
          | ok r1 =>
            rw [h1] at hok; rw [ihS env s r1 fuel' hle' h1]
            cases r1 with
            | returned v => exact hok
            | cont env' => exact ihSS env' ss r fuel' hle' hok
    -- 8. evalCall
    · intro fn args v fuel' hle hok
      cases fuel' with
      | zero => omega
      | succ fuel' =>
        have hle' : fuel ≤ fuel' := by omega
        simp only [evalCall] at hok ⊢
        cases hfn : lookupFn prog.fns fn with
        | none =>
          rw [hfn] at hok
          by_cases hw : Wasm.Host.isWasmHostFn fn = true
          · simp only [hw, ↓reduceIte] at hok ⊢
            exact evalWasmHostCall_mono hle' hok
          · simp only [hw] at hok; cases hok
        | some f =>
          rw [hfn] at hok
          by_cases har : (f.params.length == args.length) = true
          · simp only [har, ↓reduceIte] at hok ⊢
            cases h1 : execStmts prog globals fuel (f.params.zip args).reverse f.body with
            | error _ => rw [h1] at hok; cases hok
            | ok r1 => rw [h1] at hok; rw [ihSS _ f.body r1 fuel' hle' h1]; exact hok
          · simp only [har] at hok; cases hok

theorem evalExpr_mono {prog globals fuel fuel' env e v} (hle : fuel ≤ fuel')
    (h : evalExpr prog globals fuel env e = .ok v) : evalExpr prog globals fuel' env e = .ok v :=
  (eval_mono_all prog globals fuel).1 env e v fuel' hle h

theorem execStmts_mono {prog globals fuel fuel' env ss r} (hle : fuel ≤ fuel')
    (h : execStmts prog globals fuel env ss = .ok r) : execStmts prog globals fuel' env ss = .ok r :=
  (eval_mono_all prog globals fuel).2.2.2.2.2.2.1 env ss r fuel' hle h

theorem evalCall_mono {prog globals fuel fuel' fn args v} (hle : fuel ≤ fuel')
    (h : evalCall prog globals fuel fn args = .ok v) : evalCall prog globals fuel' fn args = .ok v :=
  (eval_mono_all prog globals fuel).2.2.2.2.2.2.2 fn args v fuel' hle h

/-- Determinism of \`RunsTo\`: a function call evaluates to at most one value. -/
theorem runsTo_det {prog globals fn args v1 v2}
    (h1 : RunsTo prog globals fn args v1) (h2 : RunsTo prog globals fn args v2) : v1 = v2 := by
  rcases h1 with ⟨f1, h1⟩; rcases h2 with ⟨f2, h2⟩
  have e1 := evalCall_mono (Nat.le_max_left f1 f2) h1
  have e2 := evalCall_mono (Nat.le_max_right f1 f2) h2
  rw [e1] at e2; cases e2; rfl

end CoreJS

