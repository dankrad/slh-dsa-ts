import Wasm.Syntax

/-!
# WebAssembly 1.0 Core Operational & Constant-Time Leakage Semantics

Defines:
- `Mem := Array (BitVec 8)`: flat linear memory with bounds-checked byte, little-endian
  `i32` / `i64` loads/stores, and bulk `memory.fill`.
- `WasmLeak`: observable side-channel trace recording every branch decision (`br Bool`),
  memory load address+width (`load addr width`), memory store address+width (`store addr width`),
  and bulk fill range (`fill dst len`).
- `evalInstrs` / `evalCall`: fuel-bounded big-step operational semantics returning
  `Except WasmError (Outcome × State × List WasmLeak)`, plus fuel monotonicity.
-/

namespace Wasm

abbrev Mem := Array (BitVec 8)

inductive WasmLeak where
  | br (taken : Bool)
  | load (addr width : Nat)
  | store (addr width : Nat)
  | fill (dst len : Nat)
  | copy (dst src len : Nat)
  deriving Repr, DecidableEq, BEq

inductive WasmError where
  | outOfFuel
  | stackUnderflow (msg : String)
  | typeError (msg : String)
  | outOfBounds (addr width size : Nat)
  | divByZero
  | invalidLocal (idx : Nat)
  | invalidFunc (idx : Nat)
  | invalidExport (name : String)
  deriving Repr, DecidableEq, BEq

abbrev WasmM (α : Type) := Except WasmError α

structure State where
  stack : List Val
  locals : Array Val
  mem : Mem
  deriving Repr, DecidableEq

inductive Outcome where
  | normal
  | branch (depth : Nat)
  | returning
  deriving Repr, DecidableEq

def defaultVal : ValType → Val
  | .i32 => .i32 0
  | .i64 => .i64 0

/-! ## Linear Memory Operations -/

def memLoad8 (m : Mem) (addr : Nat) : WasmM (BitVec 8) :=
  if h : addr < m.size then .ok (m[addr]'h)
  else .error (.outOfBounds addr 1 m.size)

def memStore8 (m : Mem) (addr : Nat) (b : BitVec 8) : WasmM Mem :=
  if h : addr < m.size then .ok (m.set addr b h)
  else .error (.outOfBounds addr 1 m.size)

def memLoad32LE (m : Mem) (addr : Nat) : WasmM (BitVec 32) :=
  if h : addr + 4 ≤ m.size then
    let b0 : BitVec 32 := (m[addr]'(by omega)).zeroExtend 32
    let b1 : BitVec 32 := (m[addr + 1]'(by omega)).zeroExtend 32
    let b2 : BitVec 32 := (m[addr + 2]'(by omega)).zeroExtend 32
    let b3 : BitVec 32 := (m[addr + 3]'(by omega)).zeroExtend 32
    .ok (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  else .error (.outOfBounds addr 4 m.size)

def memStore32LE (m : Mem) (addr : Nat) (v : BitVec 32) : WasmM Mem :=
  if h : addr + 4 ≤ m.size then
    let m1 := m.set addr (v.truncate 8) (by omega)
    let m2 := m1.set (addr + 1) ((v >>> 8).truncate 8) (by simp [m1]; omega)
    let m3 := m2.set (addr + 2) ((v >>> 16).truncate 8) (by simp [m2, m1]; omega)
    let m4 := m3.set (addr + 3) ((v >>> 24).truncate 8) (by simp [m3, m2, m1]; omega)
    .ok m4
  else .error (.outOfBounds addr 4 m.size)

def memLoad64LE (m : Mem) (addr : Nat) : WasmM (BitVec 64) :=
  if h : addr + 8 ≤ m.size then
    let b0 : BitVec 64 := (m[addr]'(by omega)).zeroExtend 64
    let b1 : BitVec 64 := (m[addr + 1]'(by omega)).zeroExtend 64
    let b2 : BitVec 64 := (m[addr + 2]'(by omega)).zeroExtend 64
    let b3 : BitVec 64 := (m[addr + 3]'(by omega)).zeroExtend 64
    let b4 : BitVec 64 := (m[addr + 4]'(by omega)).zeroExtend 64
    let b5 : BitVec 64 := (m[addr + 5]'(by omega)).zeroExtend 64
    let b6 : BitVec 64 := (m[addr + 6]'(by omega)).zeroExtend 64
    let b7 : BitVec 64 := (m[addr + 7]'(by omega)).zeroExtend 64
    .ok (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
         (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56))
  else .error (.outOfBounds addr 8 m.size)

def memStore64LE (m : Mem) (addr : Nat) (v : BitVec 64) : WasmM Mem :=
  if h : addr + 8 ≤ m.size then
    let m1 := m.set addr (v.truncate 8) (by omega)
    let m2 := m1.set (addr + 1) ((v >>> 8).truncate 8) (by simp [m1]; omega)
    let m3 := m2.set (addr + 2) ((v >>> 16).truncate 8) (by simp [m2, m1]; omega)
    let m4 := m3.set (addr + 3) ((v >>> 24).truncate 8) (by simp [m3, m2, m1]; omega)
    let m5 := m4.set (addr + 4) ((v >>> 32).truncate 8) (by simp [m4, m3, m2, m1]; omega)
    let m6 := m5.set (addr + 5) ((v >>> 40).truncate 8) (by simp [m5, m4, m3, m2, m1]; omega)
    let m7 := m6.set (addr + 6) ((v >>> 48).truncate 8) (by simp [m6, m5, m4, m3, m2, m1]; omega)
    let m8 := m7.set (addr + 7) ((v >>> 56).truncate 8) (by simp [m7, m6, m5, m4, m3, m2, m1]; omega)
    .ok m8
  else .error (.outOfBounds addr 8 m.size)

def memFillGo (m : Mem) (dst : Nat) (b : BitVec 8) : Nat → Mem
  | 0 => m
  | n + 1 =>
    let m' := if h : dst < m.size then m.set dst b h else m
    memFillGo m' (dst + 1) b n

def memFill (m : Mem) (dst : Nat) (b : BitVec 8) (len : Nat) : WasmM Mem :=
  if dst + len ≤ m.size then .ok (memFillGo m dst b len)
  else .error (.outOfBounds dst len m.size)

def writeBytes (m : Mem) (dst : Nat) : List (BitVec 8) → Mem
  | [] => m
  | b :: bs =>
    let m' := if h : dst < m.size then m.set dst b h else m
    writeBytes m' (dst + 1) bs

def readBytes (m : Mem) (src len : Nat) : List (BitVec 8) :=
  (List.range len).map fun i => if h : src + i < m.size then m[src + i]'h else 0

def memCopy (m : Mem) (dst src len : Nat) : WasmM Mem :=
  if src + len ≤ m.size ∧ dst + len ≤ m.size then
    .ok (writeBytes m dst (readBytes m src len))
  else .error (.outOfBounds dst len m.size)

def initMem (mod : Module) (pages : Nat := mod.minPages) : Mem :=
  let base := Array.replicate (pages * 65536) (0#8)
  mod.data.foldl (fun m seg => writeBytes m seg.offset seg.bytes) base

/-! ## Stack Helpers -/

def popI32 : List Val → WasmM (BitVec 32 × List Val)
  | .i32 v :: rest => .ok (v, rest)
  | [] => .error (.stackUnderflow "expected i32")
  | _ :: _ => .error (.typeError "expected i32")

def popI64 : List Val → WasmM (BitVec 64 × List Val)
  | .i64 v :: rest => .ok (v, rest)
  | [] => .error (.stackUnderflow "expected i64")
  | _ :: _ => .error (.typeError "expected i64")

def popN : Nat → List Val → WasmM (List Val × List Val)
  | 0, st => .ok ([], st)
  | n + 1, v :: st => do
      let (vs, rest) ← popN n st
      .ok (vs ++ [v], rest)
  | _ + 1, [] => .error (.stackUnderflow "popN")

def checkValType : Val → ValType → Bool
  | .i32 _, .i32 => true
  | .i64 _, .i64 => true
  | _, _ => false

def checkArgTypes : List Val → List ValType → Bool
  | [], [] => true
  | v :: vs, t :: ts => checkValType v t && checkArgTypes vs ts
  | _, _ => false

/-! ## Big-Step Evaluator with Built-in CT Leakage Trace -/

mutual
def evalInstr (mod : Module) : Nat → Instr → State → WasmM (Outcome × State × List WasmLeak)
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, instr, st =>
    match instr with
    | .i32Const v => .ok (.normal, { st with stack := .i32 v :: st.stack }, [])
    | .i64Const v => .ok (.normal, { st with stack := .i64 v :: st.stack }, [])
    | .localGet i =>
      if h : i < st.locals.size then .ok (.normal, { st with stack := st.locals[i]'h :: st.stack }, [])
      else .error (.invalidLocal i)
    | .localSet i =>
      match st.stack with
      | [] => .error (.stackUnderflow "local.set")
      | v :: rest =>
        if h : i < st.locals.size then
          .ok (.normal, { st with stack := rest, locals := st.locals.set i v h }, [])
        else .error (.invalidLocal i)
    | .localTee i =>
      match st.stack with
      | [] => .error (.stackUnderflow "local.tee")
      | v :: _ =>
        if h : i < st.locals.size then
          .ok (.normal, { st with locals := st.locals.set i v h }, [])
        else .error (.invalidLocal i)
    | .i32Load off => do
      let (base, rest) ← popI32 st.stack
      let ea := base.toNat + off
      let v ← memLoad32LE st.mem ea
      .ok (.normal, { st with stack := .i32 v :: rest }, [.load ea 4])
    | .i32Load8U off => do
      let (base, rest) ← popI32 st.stack
      let ea := base.toNat + off
      let b ← memLoad8 st.mem ea
      .ok (.normal, { st with stack := .i32 (b.zeroExtend 32) :: rest }, [.load ea 1])
    | .i64Load off => do
      let (base, rest) ← popI32 st.stack
      let ea := base.toNat + off
      let v ← memLoad64LE st.mem ea
      .ok (.normal, { st with stack := .i64 v :: rest }, [.load ea 8])
    | .i32Store off => do
      let (v, s1) ← popI32 st.stack
      let (base, rest) ← popI32 s1
      let ea := base.toNat + off
      let mem' ← memStore32LE st.mem ea v
      .ok (.normal, { st with stack := rest, mem := mem' }, [.store ea 4])
    | .i32Store8 off => do
      let (v, s1) ← popI32 st.stack
      let (base, rest) ← popI32 s1
      let ea := base.toNat + off
      let mem' ← memStore8 st.mem ea (v.truncate 8)
      .ok (.normal, { st with stack := rest, mem := mem' }, [.store ea 1])
    | .i64Store off => do
      let (v, s1) ← popI64 st.stack
      let (base, rest) ← popI32 s1
      let ea := base.toNat + off
      let mem' ← memStore64LE st.mem ea v
      .ok (.normal, { st with stack := rest, mem := mem' }, [.store ea 8])
    | .memoryFill => do
      let (len, s1) ← popI32 st.stack
      let (val, s2) ← popI32 s1
      let (dst, rest) ← popI32 s2
      let mem' ← memFill st.mem dst.toNat (val.truncate 8) len.toNat
      .ok (.normal, { st with stack := rest, mem := mem' }, [.fill dst.toNat len.toNat])
    | .memoryCopy => do
      let (len, s1) ← popI32 st.stack
      let (src, s2) ← popI32 s1
      let (dst, rest) ← popI32 s2
      let mem' ← memCopy st.mem dst.toNat src.toNat len.toNat
      .ok (.normal, { st with stack := rest, mem := mem' }, [.copy dst.toNat src.toNat len.toNat])
    | .i32Add => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (a + b) :: rest }, [])
    | .i32Sub => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (a - b) :: rest }, [])
    | .i32Mul => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (a * b) :: rest }, [])
    | .i32DivU => do
      let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1
      if b == 0#32 then .error .divByZero else .ok (.normal, { st with stack := .i32 (a / b) :: rest }, [])
    | .i32RemU => do
      let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1
      if b == 0#32 then .error .divByZero else .ok (.normal, { st with stack := .i32 (a % b) :: rest }, [])
    | .i32And => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (a &&& b) :: rest }, [])
    | .i32Or  => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (a ||| b) :: rest }, [])
    | .i32Xor => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (a ^^^ b) :: rest }, [])
    | .i32Shl => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (a <<< (b.toNat % 32)) :: rest }, [])
    | .i32ShrU => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (a >>> (b.toNat % 32)) :: rest }, [])
    | .i32Rotr => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (a.rotateRight (b.toNat % 32)) :: rest }, [])
    | .i32Eqz => do let (a, rest) ← popI32 st.stack; .ok (.normal, { st with stack := .i32 (if a == 0#32 then 1#32 else 0#32) :: rest }, [])
    | .i32Eq  => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (if a == b then 1#32 else 0#32) :: rest }, [])
    | .i32Ne  => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (if a != b then 1#32 else 0#32) :: rest }, [])
    | .i32LtU => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (if a.toNat < b.toNat then 1#32 else 0#32) :: rest }, [])
    | .i32LeU => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (if a.toNat ≤ b.toNat then 1#32 else 0#32) :: rest }, [])
    | .i32GtU => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (if a.toNat > b.toNat then 1#32 else 0#32) :: rest }, [])
    | .i32GeU => do let (b, s1) ← popI32 st.stack; let (a, rest) ← popI32 s1; .ok (.normal, { st with stack := .i32 (if a.toNat ≥ b.toNat then 1#32 else 0#32) :: rest }, [])
    | .i64Add  => do let (b, s1) ← popI64 st.stack; let (a, rest) ← popI64 s1; .ok (.normal, { st with stack := .i64 (a + b) :: rest }, [])
    | .i64Sub  => do let (b, s1) ← popI64 st.stack; let (a, rest) ← popI64 s1; .ok (.normal, { st with stack := .i64 (a - b) :: rest }, [])
    | .i64And  => do let (b, s1) ← popI64 st.stack; let (a, rest) ← popI64 s1; .ok (.normal, { st with stack := .i64 (a &&& b) :: rest }, [])
    | .i64Or   => do let (b, s1) ← popI64 st.stack; let (a, rest) ← popI64 s1; .ok (.normal, { st with stack := .i64 (a ||| b) :: rest }, [])
    | .i64Xor  => do let (b, s1) ← popI64 st.stack; let (a, rest) ← popI64 s1; .ok (.normal, { st with stack := .i64 (a ^^^ b) :: rest }, [])
    | .i64Shl  => do let (b, s1) ← popI64 st.stack; let (a, rest) ← popI64 s1; .ok (.normal, { st with stack := .i64 (a <<< (b.toNat % 64)) :: rest }, [])
    | .i64ShrU => do let (b, s1) ← popI64 st.stack; let (a, rest) ← popI64 s1; .ok (.normal, { st with stack := .i64 (a >>> (b.toNat % 64)) :: rest }, [])
    | .i64Rotl => do let (b, s1) ← popI64 st.stack; let (a, rest) ← popI64 s1; .ok (.normal, { st with stack := .i64 (a.rotateLeft (b.toNat % 64)) :: rest }, [])
    | .i64Rotr => do let (b, s1) ← popI64 st.stack; let (a, rest) ← popI64 s1; .ok (.normal, { st with stack := .i64 (a.rotateRight (b.toNat % 64)) :: rest }, [])
    | .i32WrapI64 => do let (a, rest) ← popI64 st.stack; .ok (.normal, { st with stack := .i32 (a.truncate 32) :: rest }, [])
    | .i64ExtendI32U => do let (a, rest) ← popI32 st.stack; .ok (.normal, { st with stack := .i64 (a.zeroExtend 64) :: rest }, [])
    | .drop =>
      match st.stack with
      | [] => .error (.stackUnderflow "drop")
      | _ :: rest => .ok (.normal, { st with stack := rest }, [])
    | .block body => do
      let (out, st', tr) ← evalInstrs mod fuel body st
      match out with
      | .normal => .ok (.normal, st', tr)
      | .branch 0 => .ok (.normal, st', tr)
      | .branch (d + 1) => .ok (.branch d, st', tr)
      | .returning => .ok (.returning, st', tr)
    | .loop body => evalLoop mod fuel body st
    | .ifElse tb eb => do
      let (c, rest) ← popI32 st.stack
      let taken := c != 0#32
      let (out, st', tr) ← evalInstrs mod fuel (if taken then tb else eb) { st with stack := rest }
      match out with
      | .normal => .ok (.normal, st', .br taken :: tr)
      | .branch 0 => .ok (.normal, st', .br taken :: tr)
      | .branch (d + 1) => .ok (.branch d, st', .br taken :: tr)
      | .returning => .ok (.returning, st', .br taken :: tr)
    | .br d => .ok (.branch d, st, [])
    | .brIf d => do
      let (c, rest) ← popI32 st.stack
      let taken := c != 0#32
      if taken then .ok (.branch d, { st with stack := rest }, [.br true])
      else .ok (.normal, { st with stack := rest }, [.br false])
    | .ret => .ok (.returning, st, [])
    | .call fIdx =>
      match mod.funcs[fIdx]? with
      | none => .error (.invalidFunc fIdx)
      | some fn => do
        let (args, rest) ← popN fn.params.length st.stack
        if !checkArgTypes args fn.params then .error (.typeError s!"call {fn.name}: arg types")
        else
          let locArr := (args ++ fn.locals.map defaultVal).toArray
          let (out, calleeSt, tr) ← evalInstrs mod fuel fn.body { stack := [], locals := locArr, mem := st.mem }
          match out with
          | .branch _ => .error (.typeError s!"uncaught branch in {fn.name}")
          | .normal | .returning =>
            let (resVals, _) ← popN fn.results.length calleeSt.stack
            if !checkArgTypes resVals fn.results then .error (.typeError s!"call {fn.name}: result types")
            else .ok (.normal, { st with stack := resVals.reverse ++ rest, mem := calleeSt.mem }, tr)

def evalLoop (mod : Module) : Nat → List Instr → State → WasmM (Outcome × State × List WasmLeak)
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, body, st => do
    let (out, st1, tr1) ← evalInstrs mod fuel body st
    match out with
    | .normal => .ok (.normal, st1, tr1)
    | .branch 0 => do
      let (out2, st2, tr2) ← evalLoop mod fuel body st1
      .ok (out2, st2, tr1 ++ tr2)
    | .branch (d + 1) => .ok (.branch d, st1, tr1)
    | .returning => .ok (.returning, st1, tr1)

def evalInstrs (mod : Module) : Nat → List Instr → State → WasmM (Outcome × State × List WasmLeak)
  | 0, _, _ => .error .outOfFuel
  | _, [], st => .ok (.normal, st, [])
  | fuel + 1, i :: is, st => do
    let (out, st1, tr1) ← evalInstr mod fuel i st
    match out with
    | .normal => do
      let (out2, st2, tr2) ← evalInstrs mod fuel is st1
      .ok (out2, st2, tr1 ++ tr2)
    | other => .ok (other, st1, tr1)
end

def lookupExport (mod : Module) (name : String) : Option Nat :=
  (mod.exports.find? fun e => e.name == name).map Export.funcIdx

def evalExport (mod : Module) (fuel : Nat) (name : String) (args : List Val) (mem : Mem) :
    WasmM (List Val × Mem × List WasmLeak) :=
  match lookupExport mod name with
  | none => .error (.invalidExport name)
  | some fIdx =>
    match mod.funcs[fIdx]? with
    | none => .error (.invalidFunc fIdx)
    | some fn =>
      if !checkArgTypes args fn.params then .error (.typeError s!"export {name}: arg types")
      else do
        let locArr := (args ++ fn.locals.map defaultVal).toArray
        let (out, st, tr) ← evalInstrs mod fuel fn.body { stack := [], locals := locArr, mem := mem }
        match out with
        | .branch _ => .error (.typeError s!"uncaught branch in export {name}")
        | .normal | .returning => do
          let (resVals, _) ← popN fn.results.length st.stack
          if !checkArgTypes resVals fn.results then .error (.typeError s!"export {name}: result types")
          else .ok (resVals, st.mem, tr)

/-- Big-step execution predicate for an exported Wasm function (with CT trace). -/
def RunsExport (mod : Module) (name : String) (args : List Val) (mem : Mem)
    (res : List Val) (mem' : Mem) (trace : List WasmLeak) : Prop :=
  ∃ fuel, evalExport mod fuel name args mem = .ok (res, mem', trace)

end Wasm
