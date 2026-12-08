import Wasm.Syntax

/-!
# WebAssembly 1.0 Core (+ Bulk Memory) Binary Decoder

Spec-faithful decoder for the standard WebAssembly binary format
(`\0asm\x01\0\0\0`), supporting sections 1 (type), 3 (function), 5 (memory),
7 (export), 10 (code), and 11 (data), ULEB128/SLEB128 (32-bit and 64-bit),
UTF-8 strings via `String.fromUTF8?`, grouped locals expansion, structured
control flow (including `if` with or without `0x05` else branch), bulk memory
(`memory.copy` / `memory.fill`), and active data segments.
-/

namespace Wasm

/-- Clear the non-encoded `Func.name` field (standard Wasm binaries omit function names). -/
def Func.stripName (fn : Func) : Func := { fn with name := "" }

/-- Strip all function names from a `Module` (the canonical form recovered by binary decoding). -/
def Module.stripNames (m : Module) : Module := { m with funcs := m.funcs.map Func.stripName }

end Wasm

namespace Wasm.Decode

abbrev Bytes := List UInt8

/-! ## LEB128 Integer Decoders -/

def decodeUlebGo : Nat → Bytes → Except String (Nat × Bytes)
  | 0, _ => .error "ULEB128: integer representation too long"
  | _ + 1, [] => .error "ULEB128: unexpected EOF"
  | fuel + 1, b :: rest =>
    let lo := (b &&& 0x7F).toNat
    if b &&& 0x80 == 0 then
      .ok (lo, rest)
    else do
      let (hi, rest') ← decodeUlebGo fuel rest
      .ok (lo + 128 * hi, rest')

/-- Decode an unsigned 32-bit LEB128 integer (at most 5 bytes, value `< 2^32`). -/
def decodeUleb (bs : Bytes) : Except String (Nat × Bytes) := do
  let (n, rest) ← decodeUlebGo 5 bs
  if n < 2^32 then .ok (n, rest)
  else .error "ULEB128: u32 overflow"

def decodeSlebGo : Nat → Bytes → Except String (Int × Bytes)
  | 0, _ => .error "SLEB128: integer representation too long"
  | _ + 1, [] => .error "SLEB128: unexpected EOF"
  | fuel + 1, b :: rest =>
    let lo : Int := ((b &&& 0x7F).toNat : Int)
    if b &&& 0x80 == 0 then
      if b &&& 0x40 == 0 then
        .ok (lo, rest)
      else
        .ok (lo - 128, rest)
    else do
      let (hi, rest') ← decodeSlebGo fuel rest
      .ok (lo + 128 * hi, rest')

/-- Decode a signed 32-bit LEB128 integer (at most 5 bytes, value in `[-2^31, 2^31)`). -/
def decodeSleb32 (bs : Bytes) : Except String (BitVec 32 × Bytes) := do
  let (n, rest) ← decodeSlebGo 5 bs
  if -(2^31 : Int) ≤ n && n < (2^31 : Int) then
    .ok (BitVec.ofInt 32 n, rest)
  else
    .error "SLEB128: i32 overflow"

/-- Decode a signed 64-bit LEB128 integer (at most 10 bytes, value in `[-2^63, 2^63)`). -/
def decodeSleb64 (bs : Bytes) : Except String (BitVec 64 × Bytes) := do
  let (n, rest) ← decodeSlebGo 10 bs
  if -(2^63 : Int) ≤ n && n < (2^63 : Int) then
    .ok (BitVec.ofInt 64 n, rest)
  else
    .error "SLEB128: i64 overflow"

/-! ## Primitive Combinators -/

def takeBytes (n : Nat) (bs : Bytes) : Except String (Bytes × Bytes) :=
  if bs.length ≥ n then .ok (bs.take n, bs.drop n)
  else .error "unexpected EOF"

def decodeRepeat (f : Bytes → Except String (α × Bytes)) :
    Nat → Bytes → Except String (List α × Bytes)
  | 0, bs => .ok ([], bs)
  | n + 1, bs => do
    let (x, bs1) ← f bs
    let (xs, bs2) ← decodeRepeat f n bs1
    .ok (x :: xs, bs2)

def decodeVec (f : Bytes → Except String (α × Bytes)) (bs : Bytes) :
    Except String (List α × Bytes) := do
  let (n, bs1) ← decodeUleb bs
  decodeRepeat f n bs1

def decodeStr (bs : Bytes) : Except String (String × Bytes) := do
  let (n, bs1) ← decodeUleb bs
  let (raw, bs2) ← takeBytes n bs1
  match String.fromUTF8? (ByteArray.mk raw.toArray) with
  | some s => .ok (s, bs2)
  | none => .error "invalid UTF-8 string"

def decodeValType : Bytes → Except String (ValType × Bytes)
  | 0x7F :: rest => .ok (.i32, rest)
  | 0x7E :: rest => .ok (.i64, rest)
  | b :: _ => .error s!"unknown value type: {b}"
  | [] => .error "value type: unexpected EOF"

def finishExact (ctx : String) (res : α × Bytes) : Except String α :=
  match res with
  | (a, []) => .ok a
  | (_, _) => .error s!"{ctx}: trailing bytes"

/-! ## Instructions -/

def decodeMemArg (maxAlign : Nat) (bs : Bytes) : Except String (Nat × Bytes) := do
  let (align, bs1) ← decodeUleb bs
  if align ≤ maxAlign then
    decodeUleb bs1
  else
    .error s!"memarg: alignment {align} exceeds max {maxAlign}"

mutual
def decodeInstrGo : Nat → Bytes → Except String (Instr × Bytes)
  | 0, _ => .error "instruction: decoder fuel exhausted"
  | fuel + 1, bs =>
    match bs with
    | [] => .error "instruction: unexpected EOF"
    | 0x02 :: 0x40 :: rest => do
      let (body, rest1) ← decodeInstrsGo fuel rest
      match rest1 with
      | 0x0B :: rest2 => .ok (.block body, rest2)
      | _ => .error "block: expected 0x0B end"
    | 0x03 :: 0x40 :: rest => do
      let (body, rest1) ← decodeInstrsGo fuel rest
      match rest1 with
      | 0x0B :: rest2 => .ok (.loop body, rest2)
      | _ => .error "loop: expected 0x0B end"
    | 0x04 :: 0x40 :: rest => do
      let (tb, rest1) ← decodeInstrsGo fuel rest
      match rest1 with
      | 0x0B :: rest2 => .ok (.ifElse tb [], rest2)
      | 0x05 :: rest2 => do
        let (eb, rest3) ← decodeInstrsGo fuel rest2
        match rest3 with
        | 0x0B :: rest4 => .ok (.ifElse tb eb, rest4)
        | _ => .error "if/else: expected 0x0B end"
      | _ => .error "if: expected 0x05 else or 0x0B end"
    | 0x0C :: rest => do let (d, bs1) ← decodeUleb rest; .ok (.br d, bs1)
    | 0x0D :: rest => do let (d, bs1) ← decodeUleb rest; .ok (.brIf d, bs1)
    | 0x0F :: rest => .ok (.ret, rest)
    | 0x10 :: rest => do let (f, bs1) ← decodeUleb rest; .ok (.call f, bs1)
    | 0x1A :: rest => .ok (.drop, rest)
    | 0x20 :: rest => do let (i, bs1) ← decodeUleb rest; .ok (.localGet i, bs1)
    | 0x21 :: rest => do let (i, bs1) ← decodeUleb rest; .ok (.localSet i, bs1)
    | 0x22 :: rest => do let (i, bs1) ← decodeUleb rest; .ok (.localTee i, bs1)
    | 0x28 :: rest => do let (off, bs1) ← decodeMemArg 2 rest; .ok (.i32Load off, bs1)
    | 0x29 :: rest => do let (off, bs1) ← decodeMemArg 3 rest; .ok (.i64Load off, bs1)
    | 0x2D :: rest => do let (off, bs1) ← decodeMemArg 0 rest; .ok (.i32Load8U off, bs1)
    | 0x36 :: rest => do let (off, bs1) ← decodeMemArg 2 rest; .ok (.i32Store off, bs1)
    | 0x37 :: rest => do let (off, bs1) ← decodeMemArg 3 rest; .ok (.i64Store off, bs1)
    | 0x3A :: rest => do let (off, bs1) ← decodeMemArg 0 rest; .ok (.i32Store8 off, bs1)
    | 0x41 :: rest => do let (v, bs1) ← decodeSleb32 rest; .ok (.i32Const v, bs1)
    | 0x42 :: rest => do let (v, bs1) ← decodeSleb64 rest; .ok (.i64Const v, bs1)
    | 0x45 :: rest => .ok (.i32Eqz, rest)
    | 0x46 :: rest => .ok (.i32Eq, rest)
    | 0x47 :: rest => .ok (.i32Ne, rest)
    | 0x49 :: rest => .ok (.i32LtU, rest)
    | 0x4B :: rest => .ok (.i32GtU, rest)
    | 0x4D :: rest => .ok (.i32LeU, rest)
    | 0x4F :: rest => .ok (.i32GeU, rest)
    | 0x6A :: rest => .ok (.i32Add, rest)
    | 0x6B :: rest => .ok (.i32Sub, rest)
    | 0x6C :: rest => .ok (.i32Mul, rest)
    | 0x6E :: rest => .ok (.i32DivU, rest)
    | 0x70 :: rest => .ok (.i32RemU, rest)
    | 0x71 :: rest => .ok (.i32And, rest)
    | 0x72 :: rest => .ok (.i32Or, rest)
    | 0x73 :: rest => .ok (.i32Xor, rest)
    | 0x74 :: rest => .ok (.i32Shl, rest)
    | 0x76 :: rest => .ok (.i32ShrU, rest)
    | 0x78 :: rest => .ok (.i32Rotr, rest)
    | 0x7C :: rest => .ok (.i64Add, rest)
    | 0x7D :: rest => .ok (.i64Sub, rest)
    | 0x83 :: rest => .ok (.i64And, rest)
    | 0x84 :: rest => .ok (.i64Or, rest)
    | 0x85 :: rest => .ok (.i64Xor, rest)
    | 0x86 :: rest => .ok (.i64Shl, rest)
    | 0x88 :: rest => .ok (.i64ShrU, rest)
    | 0x89 :: rest => .ok (.i64Rotl, rest)
    | 0x8A :: rest => .ok (.i64Rotr, rest)
    | 0xA7 :: rest => .ok (.i32WrapI64, rest)
    | 0xAD :: rest => .ok (.i64ExtendI32U, rest)
    | 0xFC :: rest => do
      let (subOp, bs1) ← decodeUleb rest
      match subOp, bs1 with
      | 10, 0x00 :: 0x00 :: bs2 => .ok (.memoryCopy, bs2)
      | 11, 0x00 :: bs2 => .ok (.memoryFill, bs2)
      | _, _ => .error s!"0xFC prefix: unsupported sub-opcode {subOp}"
    | b :: _ => .error s!"unknown opcode: {b}"

def decodeInstrsGo : Nat → Bytes → Except String (List Instr × Bytes)
  | 0, bs =>
    match bs with
    | [] | 0x0B :: _ | 0x05 :: _ => .ok ([], bs)
    | _ => .error "instruction list: decoder fuel exhausted"
  | fuel + 1, bs =>
    match bs with
    | [] | 0x0B :: _ | 0x05 :: _ => .ok ([], bs)
    | _ => do
      let (i, rest1) ← decodeInstrGo fuel bs
      let (is, rest2) ← decodeInstrsGo fuel rest1
      .ok (i :: is, rest2)
end

def decodeInstr (bs : Bytes) : Except String (Instr × Bytes) :=
  decodeInstrGo (bs.length + 1) bs

def decodeInstrs (bs : Bytes) : Except String (List Instr × Bytes) :=
  decodeInstrsGo (bs.length + 1) bs

/-! ## Sections -/

structure FuncType where
  params : List ValType
  results : List ValType
  deriving Repr, DecidableEq, BEq

def decodeFuncType : Bytes → Except String (FuncType × Bytes)
  | 0x60 :: rest => do
    let (params, bs1) ← decodeVec decodeValType rest
    let (results, bs2) ← decodeVec decodeValType bs1
    .ok ({ params, results }, bs2)
  | b :: _ => .error s!"functype: expected 0x60, got {b}"
  | [] => .error "functype: unexpected EOF"

def decodeTypeSection (payload : Bytes) : Except String (List FuncType) := do
  let res ← decodeVec decodeFuncType payload
  finishExact "type section" res

def decodeFuncSection (payload : Bytes) : Except String (List Nat) := do
  let res ← decodeVec decodeUleb payload
  finishExact "function section" res

def decodeLimits : Bytes → Except String ((Nat × Option Nat) × Bytes)
  | 0x00 :: rest => do
    let (minP, bs1) ← decodeUleb rest
    .ok ((minP, none), bs1)
  | 0x01 :: rest => do
    let (minP, bs1) ← decodeUleb rest
    let (maxP, bs2) ← decodeUleb bs1
    if minP ≤ maxP then .ok ((minP, some maxP), bs2)
    else .error "limits: min > max"
  | b :: _ => .error s!"limits: invalid tag {b}"
  | [] => .error "limits: unexpected EOF"

def decodeMemSection (payload : Bytes) : Except String Nat := do
  let res ← decodeVec decodeLimits payload
  let mems ← finishExact "memory section" res
  match mems with
  | [(minP, _)] => .ok minP
  | _ => .error s!"memory section: expected 1 memory, got {mems.length}"

inductive ExportDesc where
  | func (idx : Nat)
  | table (idx : Nat)
  | mem (idx : Nat)
  | global (idx : Nat)
  deriving Repr, DecidableEq, BEq

structure RawExport where
  name : String
  desc : ExportDesc
  deriving Repr, DecidableEq, BEq

def decodeExport (bs : Bytes) : Except String (RawExport × Bytes) := do
  let (name, bs1) ← decodeStr bs
  match bs1 with
  | 0x00 :: rest => do let (idx, bs2) ← decodeUleb rest; .ok ({ name, desc := .func idx }, bs2)
  | 0x01 :: rest => do let (idx, bs2) ← decodeUleb rest; .ok ({ name, desc := .table idx }, bs2)
  | 0x02 :: rest => do let (idx, bs2) ← decodeUleb rest; .ok ({ name, desc := .mem idx }, bs2)
  | 0x03 :: rest => do let (idx, bs2) ← decodeUleb rest; .ok ({ name, desc := .global idx }, bs2)
  | b :: _ => .error s!"export: unknown desc tag {b}"
  | [] => .error "export: unexpected EOF"

def decodeExportSection (payload : Bytes) : Except String (List RawExport) := do
  let res ← decodeVec decodeExport payload
  finishExact "export section" res

def extractFuncExports : List RawExport → Except String (List Export)
  | [] => .ok []
  | e :: es => do
    let rest ← extractFuncExports es
    match e.desc with
    | .func idx => .ok ({ name := e.name, funcIdx := idx } :: rest)
    | .mem 0 => .ok rest
    | .mem idx => .error s!"export: invalid memory index {idx}"
    | .table _ => .error "export: unsupported table export"
    | .global _ => .error "export: unsupported global export"

def decodeLocalGroup (bs : Bytes) : Except String ((Nat × ValType) × Bytes) := do
  let (k, bs1) ← decodeUleb bs
  let (t, bs2) ← decodeValType bs1
  .ok ((k, t), bs2)

def expandLocals (groups : List (Nat × ValType)) : List ValType :=
  groups.flatMap fun (k, t) => List.replicate k t

def decodeFuncBody (bs : Bytes) : Except String ((List ValType × List Instr) × Bytes) := do
  let (bodyLen, bs1) ← decodeUleb bs
  let (bodyBytes, bs2) ← takeBytes bodyLen bs1
  let (groups, afterLocs) ← decodeVec decodeLocalGroup bodyBytes
  if (groups.map Prod.fst).sum < 2^32 then do
    let (instrs, afterInstrs) ← decodeInstrs afterLocs
    match afterInstrs with
    | [0x0B] => .ok ((expandLocals groups, instrs), bs2)
    | _ => .error "function body: expected trailing 0x0B end"
  else
    .error "function body: too many locals"

def decodeCodeSection (payload : Bytes) : Except String (List (List ValType × List Instr)) := do
  let res ← decodeVec decodeFuncBody payload
  finishExact "code section" res

def decodeDataSeg : Bytes → Except String (DataSeg × Bytes)
  | 0x00 :: 0x41 :: rest => do
    let (offBv, bs1) ← decodeSleb32 rest
    match bs1 with
    | 0x0B :: bs2 =>
      if offBv.toInt < 0 then
        .error "data segment: negative i32.const offset"
      else do
        let (len, bs3) ← decodeUleb bs2
        let (raw, bs4) ← takeBytes len bs3
        .ok ({ offset := offBv.toNat, bytes := raw.map UInt8.toBitVec }, bs4)
    | _ => .error "data segment: expected 0x0B end after offset expression"
  | _ => .error "data segment: expected active segment [0x00, 0x41, ...]"

def decodeDataSection (payload : Bytes) : Except String (List DataSeg) := do
  let res ← decodeVec decodeDataSeg payload
  finishExact "data section" res

/-! ## Module Decoder -/

def wasmHeader : Bytes := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

def skipCustomSectionsGo : Nat → Bytes → Except String Bytes
  | 0, bs => .ok bs
  | fuel + 1, 0x00 :: rest => do
    let (len, bs1) ← decodeUleb rest
    let (_, bs2) ← takeBytes len bs1
    skipCustomSectionsGo fuel bs2
  | _, bs => .ok bs

def skipCustomSections (bs : Bytes) : Except String Bytes :=
  skipCustomSectionsGo bs.length bs

def decodeOptSection (expectedId : UInt8) (default : α) (parse : Bytes → Except String α)
    (bs : Bytes) : Except String (α × Bytes) := do
  let bs ← skipCustomSections bs
  match bs with
  | id :: rest =>
    if id == expectedId then do
      let (len, bs1) ← decodeUleb rest
      let (payload, bs2) ← takeBytes len bs1
      let val ← parse payload
      .ok (val, bs2)
    else
      .ok (default, id :: rest)
  | [] => .ok (default, [])

def assembleFuncs (types : List FuncType) :
    List Nat → List (List ValType × List Instr) → Except String (List Func)
  | [], [] => .ok []
  | tIdx :: tIdxs, (locs, body) :: bodies =>
    match types[tIdx]? with
    | none => .error s!"function section: invalid type index {tIdx}"
    | some ft => do
      let rest ← assembleFuncs types tIdxs bodies
      .ok ({ name := "", params := ft.params, results := ft.results, locals := locs, body := body } :: rest)
  | _, _ => .error "function/code section length mismatch"

/-- Decode a WebAssembly 1.0 (+ bulk memory) binary module into `Wasm.Module`. -/
def decodeModule (bytes : List UInt8) : Except String Module := do
  let (hdr, bs0) ← takeBytes 8 bytes
  if hdr != wasmHeader then
    .error "invalid Wasm magic/version header"
  else do
    let (types, bs1) ← decodeOptSection 1 [] decodeTypeSection bs0
    let (funcTypeIdxs, bs2) ← decodeOptSection 3 [] decodeFuncSection bs1
    let (minPages, bs3) ← decodeOptSection 5 0 decodeMemSection bs2
    let (rawExports, bs4) ← decodeOptSection 7 [] decodeExportSection bs3
    let exports ← extractFuncExports rawExports
    let (bodies, bs5) ← decodeOptSection 10 [] decodeCodeSection bs4
    let (data, bs6) ← decodeOptSection 11 [] decodeDataSection bs5
    let bsEnd ← skipCustomSections bs6
    if !bsEnd.isEmpty then
      .error "trailing bytes after final section"
    else do
      let funcs ← assembleFuncs types funcTypeIdxs bodies
      .ok { minPages, funcs, exports, data }

end Wasm.Decode
