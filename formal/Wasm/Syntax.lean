/-!
# WebAssembly 1.0 Core (+ Bulk Memory `memory.fill`) Abstract Syntax

Minimal, self-contained Wasm 1.0 Core AST covering native `i32` / `i64` arithmetic,
bitwise and rotate operations, linear memory loads/stores, `memory.fill`, structured
control flow (`block`, `loop`, `br`, `br_if`, `if/else`), and function calls.
-/

namespace Wasm

inductive ValType where
  | i32
  | i64
  deriving Repr, DecidableEq, BEq

inductive Val where
  | i32 (v : BitVec 32)
  | i64 (v : BitVec 64)
  deriving Repr, DecidableEq, BEq

inductive Instr where
  | i32Const (v : BitVec 32)
  | i64Const (v : BitVec 64)
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  | i32Load (offset : Nat := 0)
  | i32Load8U (offset : Nat := 0)
  | i64Load (offset : Nat := 0)
  | i32Store (offset : Nat := 0)
  | i32Store8 (offset : Nat := 0)
  | i64Store (offset : Nat := 0)
  | memoryFill
  | memoryCopy
  | i32Add | i32Sub | i32Mul | i32DivU | i32RemU
  | i32And | i32Or | i32Xor | i32Shl | i32ShrU | i32Rotr
  | i32Eqz | i32Eq | i32Ne | i32LtU | i32LeU | i32GtU | i32GeU
  | i64Add | i64Sub | i64And | i64Or | i64Xor | i64Shl | i64ShrU | i64Rotl | i64Rotr
  | i32WrapI64 | i64ExtendI32U
  | drop
  | block (body : List Instr)
  | loop (body : List Instr)
  | ifElse (thenBody : List Instr) (elseBody : List Instr)
  | br (depth : Nat)
  | brIf (depth : Nat)
  | call (funcIdx : Nat)
  | ret
  deriving Repr, BEq

structure Func where
  name : String
  params : List ValType
  results : List ValType
  locals : List ValType
  body : List Instr
  deriving Repr

structure DataSeg where
  offset : Nat
  bytes : List (BitVec 8)
  deriving Repr

structure Export where
  name : String
  funcIdx : Nat
  deriving Repr

structure Module where
  minPages : Nat
  funcs : List Func
  exports : List Export
  data : List DataSeg
  deriving Repr

end Wasm
