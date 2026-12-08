import Wasm.Syntax

/-!
# WebAssembly 1.0 Core (+ Bulk Memory) Binary Encoder

Directly serializes `Wasm.Module` to the standard WebAssembly binary format
(`\0asm\x01\0\0\0`), eliminating any external `wat2wasm` / LLVM / Rust dependency.
-/

namespace Wasm.Encode

abbrev Bytes := List UInt8

def uleb128Go : Nat → Nat → Bytes
  | 0, n => [UInt8.ofNat (n % 128)]
  | fuel + 1, n =>
    let lo := n % 128
    let hi := n / 128
    if hi == 0 then [UInt8.ofNat lo]
    else UInt8.ofNat (lo + 128) :: uleb128Go fuel hi

def uleb128 (n : Nat) : Bytes := uleb128Go 16 n

def sleb128Go : Nat → Int → Bytes
  | 0, n => [UInt8.ofNat (n.emod 128).toNat]
  | fuel + 1, n =>
    let byte := (n.emod 128).toNat
    let rest := n.ediv 128
    if (rest == 0 && byte < 64) || (rest == -1 && byte ≥ 64) then
      [UInt8.ofNat byte]
    else
      UInt8.ofNat (byte + 128) :: sleb128Go fuel rest

def sleb32 (v : BitVec 32) : Bytes := sleb128Go 16 v.toInt
def sleb64 (v : BitVec 64) : Bytes := sleb128Go 16 v.toInt

def encVec (items : List Bytes) : Bytes :=
  uleb128 items.length ++ items.flatten

def encStr (s : String) : Bytes :=
  let bs := s.toUTF8.toList
  uleb128 bs.length ++ bs

def encValType : ValType → UInt8
  | .i32 => 0x7F
  | .i64 => 0x7E

def encSection (id : UInt8) (payload : Bytes) : Bytes :=
  [id] ++ uleb128 payload.length ++ payload

mutual
def encInstr : Instr → Bytes
  | .i32Const v => [0x41] ++ sleb32 v
  | .i64Const v => [0x42] ++ sleb64 v
  | .localGet i => [0x20] ++ uleb128 i
  | .localSet i => [0x21] ++ uleb128 i
  | .localTee i => [0x22] ++ uleb128 i
  | .i32Load off   => [0x28, 0x00] ++ uleb128 off
  | .i32Load8U off => [0x2D, 0x00] ++ uleb128 off
  | .i64Load off   => [0x29, 0x00] ++ uleb128 off
  | .i32Store off  => [0x36, 0x00] ++ uleb128 off
  | .i32Store8 off => [0x3A, 0x00] ++ uleb128 off
  | .i64Store off  => [0x37, 0x00] ++ uleb128 off
  | .memoryFill    => [0xFC, 0x0B, 0x00]
  | .memoryCopy    => [0xFC, 0x0A, 0x00, 0x00]
  | .i32Add  => [0x6A] | .i32Sub => [0x6B] | .i32Mul => [0x6C]
  | .i32DivU => [0x6E] | .i32RemU => [0x70]
  | .i32And  => [0x71] | .i32Or  => [0x72] | .i32Xor => [0x73]
  | .i32Shl  => [0x74] | .i32ShrU => [0x76] | .i32Rotr => [0x78]
  | .i32Eqz  => [0x45] | .i32Eq  => [0x46] | .i32Ne  => [0x47]
  | .i32LtU  => [0x49] | .i32GtU => [0x4B] | .i32LeU => [0x4D] | .i32GeU => [0x4F]
  | .i64Add  => [0x7C] | .i64Sub => [0x7D] | .i64And => [0x83] | .i64Or  => [0x84] | .i64Xor => [0x85]
  | .i64Shl  => [0x86] | .i64ShrU => [0x88] | .i64Rotl => [0x89] | .i64Rotr => [0x8A]
  | .i32WrapI64 => [0xA7] | .i64ExtendI32U => [0xAD]
  | .drop => [0x1A]
  | .block body => [0x02, 0x40] ++ encInstrs body ++ [0x0B]
  | .loop body  => [0x03, 0x40] ++ encInstrs body ++ [0x0B]
  | .ifElse tb [] => [0x04, 0x40] ++ encInstrs tb ++ [0x0B]
  | .ifElse tb eb => [0x04, 0x40] ++ encInstrs tb ++ [0x05] ++ encInstrs eb ++ [0x0B]
  | .br d   => [0x0C] ++ uleb128 d
  | .brIf d => [0x0D] ++ uleb128 d
  | .call f => [0x10] ++ uleb128 f
  | .ret    => [0x0F]

def encInstrs : List Instr → Bytes
  | [] => []
  | i :: is => encInstr i ++ encInstrs is
end

def encFuncType (fn : Func) : Bytes :=
  [0x60] ++ uleb128 fn.params.length ++ fn.params.map encValType ++
  uleb128 fn.results.length ++ fn.results.map encValType

def groupLocals : List ValType → List (Nat × ValType)
  | [] => []
  | t :: ts =>
    match groupLocals ts with
    | (k, t') :: rest => if t == t' then (k + 1, t') :: rest else (1, t) :: (k, t') :: rest
    | [] => [(1, t)]

def encFuncBody (fn : Func) : Bytes :=
  let groups := groupLocals fn.locals
  let locBytes := encVec (groups.map fun (k, t) => uleb128 k ++ [encValType t])
  let body := locBytes ++ encInstrs fn.body ++ [0x0B]
  uleb128 body.length ++ body

def encDataSeg (seg : DataSeg) : Bytes :=
  [0x00, 0x41] ++ sleb32 (BitVec.ofNat 32 seg.offset) ++ [0x0B] ++
  uleb128 seg.bytes.length ++ seg.bytes.map (fun b => UInt8.ofNat b.toNat)

def encodeModule (mod : Module) : Bytes :=
  let header : Bytes := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  -- Type section (one type per function for simple 1-to-1 indexing)
  let typeSec := encSection 1 (encVec (mod.funcs.map encFuncType))
  -- Function section
  let funcSec := encSection 3 (encVec ((List.range mod.funcs.length).map uleb128))
  -- Memory section (1 memory with minPages, unbounded max for dynamic growth)
  let memSec := encSection 5 (encVec [[0x00] ++ uleb128 mod.minPages])
  -- Export section (memory + all exported functions)
  let memExp : Bytes := encStr "memory" ++ [0x02, 0x00]
  let fnExps : List Bytes := mod.exports.map fun e => encStr e.name ++ [0x00] ++ uleb128 e.funcIdx
  let expSec := encSection 7 (encVec (memExp :: fnExps))
  -- Code section
  let codeSec := encSection 10 (encVec (mod.funcs.map encFuncBody))
  -- Data section
  let dataSec := encSection 11 (encVec (mod.data.map encDataSeg))
  header ++ typeSec ++ funcSec ++ memSec ++ expSec ++ codeSec ++ dataSec

end Wasm.Encode
