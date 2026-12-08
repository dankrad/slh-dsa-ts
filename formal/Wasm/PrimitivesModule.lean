import Wasm.Syntax
import Spec.Sha256
import Spec.Sha512
import Spec.Shake256

namespace Wasm.PrimitivesModule

open Wasm

def ADDR_H256          : Nat := 0
def ADDR_K256          : Nat := 32
def ADDR_H512          : Nat := 288
def ADDR_K512          : Nat := 352
def ADDR_KECCAK_RC     : Nat := 992
def ADDR_KECCAK_ROT    : Nat := 1184
def ADDR_KECCAK_PI_SRC : Nat := 1216

def SCRATCH_BASE       : Nat := 4096
def SCRATCH_LEN        : Nat := 12288

def ADDR_ST256         : Nat := 4096
def ADDR_W256          : Nat := 4128
def ADDR_TAIL256       : Nat := 4384

def ADDR_ST512         : Nat := 4608
def ADDR_W512          : Nat := 4672
def ADDR_TAIL512       : Nat := 5312

def ADDR_KECCAK_A      : Nat := 5632
def ADDR_KECCAK_B      : Nat := 5832
def ADDR_KECCAK_C      : Nat := 6032
def ADDR_KECCAK_D      : Nat := 6072

def ADDR_HMAC_K0       : Nat := 6400
def ADDR_HMAC_IPAD     : Nat := 6528
def ADDR_HMAC_OPAD     : Nat := 6656
def ADDR_HMAC_INNER    : Nat := 6784

def IO_BASE            : Nat := 65536

def FN_SHA256_COMPRESS    : Nat := 0
def FN_SHA256_CORE_INNER  : Nat := 1
def FN_SHA256_CORE        : Nat := 2
def FN_SHA512_COMPRESS    : Nat := 3
def FN_SHA512_CORE_INNER  : Nat := 4
def FN_SHA512_CORE        : Nat := 5
def FN_KECCAK_PERMUTE     : Nat := 6
def FN_SHAKE256_CORE      : Nat := 7
def FN_HMAC_SHA256_CORE   : Nat := 8
def FN_HMAC_SHA512_CORE   : Nat := 9
def FN_BYTES_EQUAL_CORE   : Nat := 10

def u32 (n : Nat) : Instr := .i32Const (BitVec.ofNat 32 n)
def u64 (n : Nat) : Instr := .i64Const (BitVec.ofNat 64 n)

def wasmFor (idx : Nat) (bound : List Instr) (body : List Instr) : List Instr :=
  [u32 0, .localSet idx,
   .block [.loop (
     [.localGet idx] ++ bound ++ [.i32GeU, .brIf 1] ++
     body ++
     [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0]
   )]]

def zeroScratch : List Instr :=
  [u32 SCRATCH_BASE, u32 0, u32 SCRATCH_LEN, .memoryFill]

def loadBE32 (ptrLoc : Nat) : List Instr :=
  [.localGet ptrLoc, .i32Load8U 0, u32 24, .i32Shl,
   .localGet ptrLoc, .i32Load8U 1, u32 16, .i32Shl, .i32Or,
   .localGet ptrLoc, .i32Load8U 2, u32 8,  .i32Shl, .i32Or,
   .localGet ptrLoc, .i32Load8U 3, .i32Or]

def storeBE32 (ptrLoc valLoc : Nat) : List Instr :=
  [.localGet ptrLoc, .localGet valLoc, u32 24, .i32ShrU, .i32Store8 0,
   .localGet ptrLoc, .localGet valLoc, u32 16, .i32ShrU, .i32Store8 1,
   .localGet ptrLoc, .localGet valLoc, u32 8,  .i32ShrU, .i32Store8 2,
   .localGet ptrLoc, .localGet valLoc, .i32Store8 3]

def loadBE64 (ptrLoc : Nat) : List Instr :=
  [.localGet ptrLoc, .i32Load8U 0, .i64ExtendI32U, u64 56, .i64Shl,
   .localGet ptrLoc, .i32Load8U 1, .i64ExtendI32U, u64 48, .i64Shl, .i64Or,
   .localGet ptrLoc, .i32Load8U 2, .i64ExtendI32U, u64 40, .i64Shl, .i64Or,
   .localGet ptrLoc, .i32Load8U 3, .i64ExtendI32U, u64 32, .i64Shl, .i64Or,
   .localGet ptrLoc, .i32Load8U 4, .i64ExtendI32U, u64 24, .i64Shl, .i64Or,
   .localGet ptrLoc, .i32Load8U 5, .i64ExtendI32U, u64 16, .i64Shl, .i64Or,
   .localGet ptrLoc, .i32Load8U 6, .i64ExtendI32U, u64 8,  .i64Shl, .i64Or,
   .localGet ptrLoc, .i32Load8U 7, .i64ExtendI32U, .i64Or]

def storeBE64 (ptrLoc valLoc : Nat) : List Instr :=
  [.localGet ptrLoc, .localGet valLoc, u64 56, .i64ShrU, .i32WrapI64, .i32Store8 0,
   .localGet ptrLoc, .localGet valLoc, u64 48, .i64ShrU, .i32WrapI64, .i32Store8 1,
   .localGet ptrLoc, .localGet valLoc, u64 40, .i64ShrU, .i32WrapI64, .i32Store8 2,
   .localGet ptrLoc, .localGet valLoc, u64 32, .i64ShrU, .i32WrapI64, .i32Store8 3,
   .localGet ptrLoc, .localGet valLoc, u64 24, .i64ShrU, .i32WrapI64, .i32Store8 4,
   .localGet ptrLoc, .localGet valLoc, u64 16, .i64ShrU, .i32WrapI64, .i32Store8 5,
   .localGet ptrLoc, .localGet valLoc, u64 8,  .i64ShrU, .i32WrapI64, .i32Store8 6,
   .localGet ptrLoc, .localGet valLoc, .i32WrapI64, .i32Store8 7]

def encodeU32LE (w : BitVec 32) : List (BitVec 8) :=
  [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

def encodeU64LE (w : BitVec 64) : List (BitVec 8) :=
  [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8,
   (w >>> 32).truncate 8, (w >>> 40).truncate 8, (w >>> 48).truncate 8, (w >>> 56).truncate 8]

def keccakPiSrcList : List (BitVec 8) :=
  (List.range 25).map fun i =>
    let x := i % 5
    let y := i / 5
    BitVec.ofNat 8 ((x + 3 * y) % 5 + 5 * x)

def dataSegments : List DataSeg := [
  { offset := ADDR_H256, bytes := Spec.SHA256.H0.flatMap encodeU32LE },
  { offset := ADDR_K256, bytes := Spec.SHA256.K.flatMap encodeU32LE },
  { offset := ADDR_H512, bytes := Spec.SHA512.H0.flatMap encodeU64LE },
  { offset := ADDR_K512, bytes := Spec.SHA512.K.flatMap encodeU64LE },
  { offset := ADDR_KECCAK_RC, bytes := Spec.Keccak.rc.toList.flatMap encodeU64LE },
  { offset := ADDR_KECCAK_ROT, bytes := Spec.Keccak.rotations.toList.map (BitVec.ofNat 8) },
  { offset := ADDR_KECCAK_PI_SRC, bytes := keccakPiSrcList }
]

def fnSha256Compress : Func :=
  let blockPtr := 0; let i := 1; let ptr := 2
  let a := 3; let b := 4; let c := 5; let d := 6
  let e := 7; let f := 8; let g := 9; let h := 10
  let t1 := 11; let t2 := 12; let x := 13; let s0 := 14; let s1 := 15
  { name := "sha256_compress", params := [.i32], results := [],
    locals := List.replicate 15 .i32,
    body :=
      wasmFor i [u32 16] (
        [.localGet blockPtr, .localGet i, u32 4, .i32Mul, .i32Add, .localSet ptr,
         u32 ADDR_W256, .localGet i, u32 4, .i32Mul, .i32Add] ++
        loadBE32 ptr ++ [.i32Store 0]
      ) ++
      wasmFor i [u32 48] [
        .localGet i, u32 16, .i32Add, .localSet ptr,
        u32 ADDR_W256, .localGet ptr, u32 15, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .localTee x,
        u32 7, .i32Rotr,
        .localGet x, u32 18, .i32Rotr, .i32Xor,
        .localGet x, u32 3, .i32ShrU, .i32Xor, .localSet s0,
        u32 ADDR_W256, .localGet ptr, u32 2, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .localTee x,
        u32 17, .i32Rotr,
        .localGet x, u32 19, .i32Rotr, .i32Xor,
        .localGet x, u32 10, .i32ShrU, .i32Xor, .localSet s1,
        u32 ADDR_W256, .localGet ptr, u32 4, .i32Mul, .i32Add,
        .localGet s1,
        u32 ADDR_W256, .localGet ptr, u32 7, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add,
        .localGet s0, .i32Add,
        u32 ADDR_W256, .localGet ptr, u32 16, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add,
        .i32Store 0
      ] ++
      [u32 ADDR_ST256, .i32Load 0,  .localSet a,
       u32 ADDR_ST256, .i32Load 4,  .localSet b,
       u32 ADDR_ST256, .i32Load 8,  .localSet c,
       u32 ADDR_ST256, .i32Load 12, .localSet d,
       u32 ADDR_ST256, .i32Load 16, .localSet e,
       u32 ADDR_ST256, .i32Load 20, .localSet f,
       u32 ADDR_ST256, .i32Load 24, .localSet g,
       u32 ADDR_ST256, .i32Load 28, .localSet h] ++
      wasmFor i [u32 64] [
        .localGet e, u32 6, .i32Rotr,
        .localGet e, u32 11, .i32Rotr, .i32Xor,
        .localGet e, u32 25, .i32Rotr, .i32Xor, .localSet s1,
        .localGet h, .localGet s1, .i32Add,
        .localGet e, .localGet f, .i32And,
        .localGet e, .i32Const 0xFFFFFFFF#32, .i32Xor, .localGet g, .i32And, .i32Xor, .i32Add,
        u32 ADDR_K256, .localGet i, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add,
        u32 ADDR_W256, .localGet i, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add, .localSet t1,
        .localGet a, u32 2, .i32Rotr,
        .localGet a, u32 13, .i32Rotr, .i32Xor,
        .localGet a, u32 22, .i32Rotr, .i32Xor, .localSet s0,
        .localGet s0,
        .localGet a, .localGet b, .i32And,
        .localGet a, .localGet c, .i32And, .i32Xor,
        .localGet b, .localGet c, .i32And, .i32Xor, .i32Add, .localSet t2,
        .localGet g, .localSet h,
        .localGet f, .localSet g,
        .localGet e, .localSet f,
        .localGet d, .localGet t1, .i32Add, .localSet e,
        .localGet c, .localSet d,
        .localGet b, .localSet c,
        .localGet a, .localSet b,
        .localGet t1, .localGet t2, .i32Add, .localSet a
      ] ++
      [u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 0,  .localGet a, .i32Add, .i32Store 0,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 4,  .localGet b, .i32Add, .i32Store 4,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 8,  .localGet c, .i32Add, .i32Store 8,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 12, .localGet d, .i32Add, .i32Store 12,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 16, .localGet e, .i32Add, .i32Store 16,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 20, .localGet f, .i32Add, .i32Store 20,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 24, .localGet g, .i32Add, .i32Store 24,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 28, .localGet h, .i32Add, .i32Store 28] }

def fnSha256CoreInner : Func :=
  let hasPrefix := 0; let prefixPtr := 1; let msgPtr := 2; let msgLen := 3; let outPtr := 4
  let i := 5; let fullBlocks := 6; let rem := 7; let tailLen := 8; let ptr := 9; let w := 10; let bitLen := 11
  { name := "sha256_core_inner",
    params := [.i32, .i32, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i64],
    body :=
      wasmFor i [u32 8] [
        u32 ADDR_ST256, .localGet i, u32 4, .i32Mul, .i32Add,
        u32 ADDR_H256,  .localGet i, u32 4, .i32Mul, .i32Add, .i32Load 0,
        .i32Store 0
      ] ++
      [.localGet hasPrefix, .ifElse [.localGet prefixPtr, .call FN_SHA256_COMPRESS] [],
       .localGet msgLen, u32 64, .i32DivU, .localSet fullBlocks,
       .localGet msgLen, u32 64, .i32RemU, .localSet rem] ++
      wasmFor i [.localGet fullBlocks] [
        .localGet msgPtr, .localGet i, u32 64, .i32Mul, .i32Add, .call FN_SHA256_COMPRESS
      ] ++
      [u32 ADDR_TAIL256, u32 0, u32 128, .memoryFill] ++
      wasmFor i [.localGet rem] [
        u32 ADDR_TAIL256, .localGet i, .i32Add,
        .localGet msgPtr, .localGet fullBlocks, u32 64, .i32Mul, .i32Add, .localGet i, .i32Add, .i32Load8U 0,
        .i32Store8 0
      ] ++
      [u32 ADDR_TAIL256, .localGet rem, .i32Add, u32 0x80, .i32Store8 0,
       .localGet rem, u32 56, .i32LtU,
       .ifElse [u32 64, .localSet tailLen] [u32 128, .localSet tailLen],
       .localGet msgLen, .i64ExtendI32U, .localSet bitLen,
       .localGet hasPrefix, .ifElse [.localGet bitLen, u64 64, .i64Add, .localSet bitLen] [],
       .localGet bitLen, u64 3, .i64Shl, .localSet bitLen,
       u32 ADDR_TAIL256, .localGet tailLen, .i32Add, u32 8, .i32Sub, .localSet ptr] ++
      storeBE64 ptr bitLen ++
      [u32 ADDR_TAIL256, .call FN_SHA256_COMPRESS,
       .localGet tailLen, u32 128, .i32Eq, .ifElse [u32 (ADDR_TAIL256 + 64), .call FN_SHA256_COMPRESS] []] ++
      wasmFor i [u32 8] (
        [.localGet outPtr, .localGet i, u32 4, .i32Mul, .i32Add, .localSet ptr,
         u32 ADDR_ST256, .localGet i, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet w] ++
        storeBE32 ptr w
      ) }

def fnSha256Core : Func :=
  { name := "sha256_core", params := [.i32, .i32, .i32], results := [], locals := [],
    body := [u32 0, u32 0, .localGet 0, .localGet 1, .localGet 2, .call FN_SHA256_CORE_INNER] ++ zeroScratch }

def fnSha512Compress : Func :=
  let blockPtr := 0; let i := 1; let ptr := 2
  let a := 3; let b := 4; let c := 5; let d := 6
  let e := 7; let f := 8; let g := 9; let h := 10
  let t1 := 11; let t2 := 12; let x := 13; let s0 := 14; let s1 := 15
  { name := "sha512_compress", params := [.i32], results := [],
    locals := [.i32, .i32] ++ List.replicate 13 .i64,
    body :=
      wasmFor i [u32 16] (
        [.localGet blockPtr, .localGet i, u32 8, .i32Mul, .i32Add, .localSet ptr,
         u32 ADDR_W512, .localGet i, u32 8, .i32Mul, .i32Add] ++
        loadBE64 ptr ++ [.i64Store 0]
      ) ++
      wasmFor i [u32 64] [
        .localGet i, u32 16, .i32Add, .localSet ptr,
        u32 ADDR_W512, .localGet ptr, u32 15, .i32Sub, u32 8, .i32Mul, .i32Add, .i64Load 0, .localTee x,
        u64 1, .i64Rotr,
        .localGet x, u64 8, .i64Rotr, .i64Xor,
        .localGet x, u64 7, .i64ShrU, .i64Xor, .localSet s0,
        u32 ADDR_W512, .localGet ptr, u32 2, .i32Sub, u32 8, .i32Mul, .i32Add, .i64Load 0, .localTee x,
        u64 19, .i64Rotr,
        .localGet x, u64 61, .i64Rotr, .i64Xor,
        .localGet x, u64 6, .i64ShrU, .i64Xor, .localSet s1,
        u32 ADDR_W512, .localGet ptr, u32 8, .i32Mul, .i32Add,
        .localGet s1,
        u32 ADDR_W512, .localGet ptr, u32 7, .i32Sub, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Add,
        .localGet s0, .i64Add,
        u32 ADDR_W512, .localGet ptr, u32 16, .i32Sub, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Add,
        .i64Store 0
      ] ++
      [u32 ADDR_ST512, .i64Load 0,  .localSet a,
       u32 ADDR_ST512, .i64Load 8,  .localSet b,
       u32 ADDR_ST512, .i64Load 16, .localSet c,
       u32 ADDR_ST512, .i64Load 24, .localSet d,
       u32 ADDR_ST512, .i64Load 32, .localSet e,
       u32 ADDR_ST512, .i64Load 40, .localSet f,
       u32 ADDR_ST512, .i64Load 48, .localSet g,
       u32 ADDR_ST512, .i64Load 56, .localSet h] ++
      wasmFor i [u32 80] [
        .localGet e, u64 14, .i64Rotr,
        .localGet e, u64 18, .i64Rotr, .i64Xor,
        .localGet e, u64 41, .i64Rotr, .i64Xor, .localSet s1,
        .localGet h, .localGet s1, .i64Add,
        .localGet e, .localGet f, .i64And,
        .localGet e, .i64Const 0xFFFFFFFFFFFFFFFF#64, .i64Xor, .localGet g, .i64And, .i64Xor, .i64Add,
        u32 ADDR_K512, .localGet i, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Add,
        u32 ADDR_W512, .localGet i, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Add, .localSet t1,
        .localGet a, u64 28, .i64Rotr,
        .localGet a, u64 34, .i64Rotr, .i64Xor,
        .localGet a, u64 39, .i64Rotr, .i64Xor, .localSet s0,
        .localGet s0,
        .localGet a, .localGet b, .i64And,
        .localGet a, .localGet c, .i64And, .i64Xor,
        .localGet b, .localGet c, .i64And, .i64Xor, .i64Add, .localSet t2,
        .localGet g, .localSet h,
        .localGet f, .localSet g,
        .localGet e, .localSet f,
        .localGet d, .localGet t1, .i64Add, .localSet e,
        .localGet c, .localSet d,
        .localGet b, .localSet c,
        .localGet a, .localSet b,
        .localGet t1, .localGet t2, .i64Add, .localSet a
      ] ++
      [u32 ADDR_ST512, u32 ADDR_ST512, .i64Load 0,  .localGet a, .i64Add, .i64Store 0,
       u32 ADDR_ST512, u32 ADDR_ST512, .i64Load 8,  .localGet b, .i64Add, .i64Store 8,
       u32 ADDR_ST512, u32 ADDR_ST512, .i64Load 16, .localGet c, .i64Add, .i64Store 16,
       u32 ADDR_ST512, u32 ADDR_ST512, .i64Load 24, .localGet d, .i64Add, .i64Store 24,
       u32 ADDR_ST512, u32 ADDR_ST512, .i64Load 32, .localGet e, .i64Add, .i64Store 32,
       u32 ADDR_ST512, u32 ADDR_ST512, .i64Load 40, .localGet f, .i64Add, .i64Store 40,
       u32 ADDR_ST512, u32 ADDR_ST512, .i64Load 48, .localGet g, .i64Add, .i64Store 48,
       u32 ADDR_ST512, u32 ADDR_ST512, .i64Load 56, .localGet h, .i64Add, .i64Store 56] }

def fnSha512CoreInner : Func :=
  let hasPrefix := 0; let prefixPtr := 1; let msgPtr := 2; let msgLen := 3; let outPtr := 4
  let i := 5; let fullBlocks := 6; let rem := 7; let tailLen := 8; let ptr := 9; let w := 10; let bitLen := 11
  { name := "sha512_core_inner",
    params := [.i32, .i32, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i64],
    body :=
      wasmFor i [u32 8] [
        u32 ADDR_ST512, .localGet i, u32 8, .i32Mul, .i32Add,
        u32 ADDR_H512,  .localGet i, u32 8, .i32Mul, .i32Add, .i64Load 0,
        .i64Store 0
      ] ++
      [.localGet hasPrefix, .ifElse [.localGet prefixPtr, .call FN_SHA512_COMPRESS] [],
       .localGet msgLen, u32 128, .i32DivU, .localSet fullBlocks,
       .localGet msgLen, u32 128, .i32RemU, .localSet rem] ++
      wasmFor i [.localGet fullBlocks] [
        .localGet msgPtr, .localGet i, u32 128, .i32Mul, .i32Add, .call FN_SHA512_COMPRESS
      ] ++
      [u32 ADDR_TAIL512, u32 0, u32 256, .memoryFill] ++
      wasmFor i [.localGet rem] [
        u32 ADDR_TAIL512, .localGet i, .i32Add,
        .localGet msgPtr, .localGet fullBlocks, u32 128, .i32Mul, .i32Add, .localGet i, .i32Add, .i32Load8U 0,
        .i32Store8 0
      ] ++
      [u32 ADDR_TAIL512, .localGet rem, .i32Add, u32 0x80, .i32Store8 0,
       .localGet rem, u32 112, .i32LtU,
       .ifElse [u32 128, .localSet tailLen] [u32 256, .localSet tailLen],
       .localGet msgLen, .i64ExtendI32U, .localSet bitLen,
       .localGet hasPrefix, .ifElse [.localGet bitLen, u64 128, .i64Add, .localSet bitLen] [],
       .localGet bitLen, u64 3, .i64Shl, .localSet bitLen,
       u32 ADDR_TAIL512, .localGet tailLen, .i32Add, u32 8, .i32Sub, .localSet ptr] ++
      storeBE64 ptr bitLen ++
      [u32 ADDR_TAIL512, .call FN_SHA512_COMPRESS,
       .localGet tailLen, u32 256, .i32Eq, .ifElse [u32 (ADDR_TAIL512 + 128), .call FN_SHA512_COMPRESS] []] ++
      wasmFor i [u32 8] (
        [.localGet outPtr, .localGet i, u32 8, .i32Mul, .i32Add, .localSet ptr,
         u32 ADDR_ST512, .localGet i, u32 8, .i32Mul, .i32Add, .i64Load 0, .localSet w] ++
        storeBE64 ptr w
      ) }

def fnSha512Core : Func :=
  { name := "sha512_core", params := [.i32, .i32, .i32], results := [], locals := [],
    body := [u32 0, u32 0, .localGet 0, .localGet 1, .localGet 2, .call FN_SHA512_CORE_INNER] ++ zeroScratch }

def fnKeccakPermute : Func :=
  let r := 0; let i := 1; let src := 2; let row := 3; let i1 := 4; let i2 := 5
  { name := "keccak_permute", params := [], results := [],
    locals := List.replicate 6 .i32,
    body :=
      wasmFor r [u32 24] (
        wasmFor i [u32 5] [
          u32 ADDR_KECCAK_C, .localGet i, u32 8, .i32Mul, .i32Add,
          u32 ADDR_KECCAK_A, .localGet i, u32 8, .i32Mul, .i32Add, .i64Load 0,
          u32 ADDR_KECCAK_A, .localGet i, u32 5, .i32Add, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
          u32 ADDR_KECCAK_A, .localGet i, u32 10, .i32Add, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
          u32 ADDR_KECCAK_A, .localGet i, u32 15, .i32Add, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
          u32 ADDR_KECCAK_A, .localGet i, u32 20, .i32Add, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
          .i64Store 0
        ] ++
        wasmFor i [u32 5] [
          u32 ADDR_KECCAK_D, .localGet i, u32 8, .i32Mul, .i32Add,
          u32 ADDR_KECCAK_C, .localGet i, u32 4, .i32Add, u32 5, .i32RemU, u32 8, .i32Mul, .i32Add, .i64Load 0,
          u32 ADDR_KECCAK_C, .localGet i, u32 1, .i32Add, u32 5, .i32RemU, u32 8, .i32Mul, .i32Add, .i64Load 0,
          u64 1, .i64Rotl, .i64Xor,
          .i64Store 0
        ] ++
        wasmFor i [u32 25] [
          u32 ADDR_KECCAK_PI_SRC, .localGet i, .i32Add, .i32Load8U 0, .localSet src,
          u32 ADDR_KECCAK_B, .localGet i, u32 8, .i32Mul, .i32Add,
          u32 ADDR_KECCAK_A, .localGet src, u32 8, .i32Mul, .i32Add, .i64Load 0,
          u32 ADDR_KECCAK_D, .localGet src, u32 5, .i32RemU, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
          u32 ADDR_KECCAK_ROT, .localGet src, .i32Add, .i32Load8U 0, .i64ExtendI32U, .i64Rotl,
          .i64Store 0
        ] ++
        wasmFor i [u32 25] [
          .localGet i, u32 5, .i32DivU, u32 5, .i32Mul, .localSet row,
          .localGet row, .localGet i, u32 1, .i32Add, u32 5, .i32RemU, .i32Add, .localSet i1,
          .localGet row, .localGet i, u32 2, .i32Add, u32 5, .i32RemU, .i32Add, .localSet i2,
          u32 ADDR_KECCAK_A, .localGet i, u32 8, .i32Mul, .i32Add,
          u32 ADDR_KECCAK_B, .localGet i, u32 8, .i32Mul, .i32Add, .i64Load 0,
          u32 ADDR_KECCAK_B, .localGet i1, u32 8, .i32Mul, .i32Add, .i64Load 0,
          .i64Const 0xFFFFFFFFFFFFFFFF#64, .i64Xor,
          u32 ADDR_KECCAK_B, .localGet i2, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64And, .i64Xor,
          .i64Store 0
        ] ++
        [u32 ADDR_KECCAK_A,
         u32 ADDR_KECCAK_A, .i64Load 0,
         u32 ADDR_KECCAK_RC, .localGet r, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
         .i64Store 0]
      ) }

def fnShake256Core : Func :=
  let msgPtr := 0; let msgLen := 1; let outPtr := 2; let outLen := 3
  let i := 4; let pos := 5
  { name := "shake256_core", params := [.i32, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32],
    body :=
      [u32 ADDR_KECCAK_A, u32 0, u32 200, .memoryFill,
       u32 0, .localSet pos] ++
      wasmFor i [.localGet msgLen] [
        u32 ADDR_KECCAK_A, .localGet pos, .i32Add,
        u32 ADDR_KECCAK_A, .localGet pos, .i32Add, .i32Load8U 0,
        .localGet msgPtr, .localGet i, .i32Add, .i32Load8U 0, .i32Xor,
        .i32Store8 0,
        .localGet pos, u32 1, .i32Add, .localTee pos,
        u32 136, .i32Eq,
        .ifElse [.call FN_KECCAK_PERMUTE, u32 0, .localSet pos] []
      ] ++
      [u32 ADDR_KECCAK_A, .localGet pos, .i32Add,
       u32 ADDR_KECCAK_A, .localGet pos, .i32Add, .i32Load8U 0, u32 0x1F, .i32Xor, .i32Store8 0,
       u32 (ADDR_KECCAK_A + 135),
       u32 (ADDR_KECCAK_A + 135), .i32Load8U 0, u32 0x80, .i32Xor, .i32Store8 0,
       .call FN_KECCAK_PERMUTE,
       u32 0, .localSet pos] ++
      wasmFor i [.localGet outLen] [
        .localGet pos, u32 136, .i32Eq,
        .ifElse [.call FN_KECCAK_PERMUTE, u32 0, .localSet pos] [],
        .localGet outPtr, .localGet i, .i32Add,
        u32 ADDR_KECCAK_A, .localGet pos, .i32Add, .i32Load8U 0,
        .i32Store8 0,
        .localGet pos, u32 1, .i32Add, .localSet pos
      ] ++
      zeroScratch }

def fnHmacSha256Core : Func :=
  let keyPtr := 0; let keyLen := 1; let msgPtr := 2; let msgLen := 3; let outPtr := 4
  let i := 5; let b := 6
  { name := "hmac_sha256_core", params := [.i32, .i32, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32],
    body :=
      [u32 ADDR_HMAC_K0, u32 0, u32 64, .memoryFill,
       .localGet keyLen, u32 64, .i32GtU,
       .ifElse
         [u32 0, u32 0, .localGet keyPtr, .localGet keyLen, u32 ADDR_HMAC_K0, .call FN_SHA256_CORE_INNER]
         (wasmFor i [.localGet keyLen] [
           u32 ADDR_HMAC_K0, .localGet i, .i32Add,
           .localGet keyPtr, .localGet i, .i32Add, .i32Load8U 0,
           .i32Store8 0
         ])] ++
      wasmFor i [u32 64] [
        u32 ADDR_HMAC_K0, .localGet i, .i32Add, .i32Load8U 0, .localSet b,
        u32 ADDR_HMAC_IPAD, .localGet i, .i32Add, .localGet b, u32 0x36, .i32Xor, .i32Store8 0,
        u32 ADDR_HMAC_OPAD, .localGet i, .i32Add, .localGet b, u32 0x5C, .i32Xor, .i32Store8 0
      ] ++
      [u32 1, u32 ADDR_HMAC_IPAD, .localGet msgPtr, .localGet msgLen, u32 ADDR_HMAC_INNER, .call FN_SHA256_CORE_INNER,
       u32 1, u32 ADDR_HMAC_OPAD, u32 ADDR_HMAC_INNER, u32 32, .localGet outPtr, .call FN_SHA256_CORE_INNER] ++
      zeroScratch }

def fnHmacSha512Core : Func :=
  let keyPtr := 0; let keyLen := 1; let msgPtr := 2; let msgLen := 3; let outPtr := 4
  let i := 5; let b := 6
  { name := "hmac_sha512_core", params := [.i32, .i32, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32],
    body :=
      [u32 ADDR_HMAC_K0, u32 0, u32 128, .memoryFill,
       .localGet keyLen, u32 128, .i32GtU,
       .ifElse
         [u32 0, u32 0, .localGet keyPtr, .localGet keyLen, u32 ADDR_HMAC_K0, .call FN_SHA512_CORE_INNER]
         (wasmFor i [.localGet keyLen] [
           u32 ADDR_HMAC_K0, .localGet i, .i32Add,
           .localGet keyPtr, .localGet i, .i32Add, .i32Load8U 0,
           .i32Store8 0
         ])] ++
      wasmFor i [u32 128] [
        u32 ADDR_HMAC_K0, .localGet i, .i32Add, .i32Load8U 0, .localSet b,
        u32 ADDR_HMAC_IPAD, .localGet i, .i32Add, .localGet b, u32 0x36, .i32Xor, .i32Store8 0,
        u32 ADDR_HMAC_OPAD, .localGet i, .i32Add, .localGet b, u32 0x5C, .i32Xor, .i32Store8 0
      ] ++
      [u32 1, u32 ADDR_HMAC_IPAD, .localGet msgPtr, .localGet msgLen, u32 ADDR_HMAC_INNER, .call FN_SHA512_CORE_INNER,
       u32 1, u32 ADDR_HMAC_OPAD, u32 ADDR_HMAC_INNER, u32 64, .localGet outPtr, .call FN_SHA512_CORE_INNER] ++
      zeroScratch }

def fnBytesEqualCore : Func :=
  let aPtr := 0; let aLen := 1; let bPtr := 2; let bLen := 3
  let i := 4; let diff := 5
  { name := "bytes_equal_core", params := [.i32, .i32, .i32, .i32], results := [.i32],
    locals := [.i32, .i32],
    body :=
      [.localGet aLen, .localGet bLen, .i32Ne,
       .ifElse [u32 0, .ret] [],
       u32 0, .localSet diff] ++
      wasmFor i [.localGet aLen] [
        .localGet diff,
        .localGet aPtr, .localGet i, .i32Add, .i32Load8U 0,
        .localGet bPtr, .localGet i, .i32Add, .i32Load8U 0, .i32Xor,
        .i32Or, .localSet diff
      ] ++
      [.localGet diff, .i32Eqz] }

def primitivesModule : Module := {
  minPages := 4,
  funcs := [
    fnSha256Compress,
    fnSha256CoreInner,
    fnSha256Core,
    fnSha512Compress,
    fnSha512CoreInner,
    fnSha512Core,
    fnKeccakPermute,
    fnShake256Core,
    fnHmacSha256Core,
    fnHmacSha512Core,
    fnBytesEqualCore
  ],
  exports := [
    { name := "sha256_core",      funcIdx := FN_SHA256_CORE },
    { name := "sha512_core",      funcIdx := FN_SHA512_CORE },
    { name := "shake256_core",    funcIdx := FN_SHAKE256_CORE },
    { name := "hmac_sha256_core", funcIdx := FN_HMAC_SHA256_CORE },
    { name := "hmac_sha512_core", funcIdx := FN_HMAC_SHA512_CORE },
    { name := "bytes_equal_core", funcIdx := FN_BYTES_EQUAL_CORE }
  ],
  data := dataSegments
}

end Wasm.PrimitivesModule
