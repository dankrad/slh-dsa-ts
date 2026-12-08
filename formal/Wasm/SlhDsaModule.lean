import Wasm.Syntax
import Wasm.Eval
import Wasm.PrimitivesModule
import Spec.SlhDsa

/-!
# Full FIPS 205 SLH-DSA WebAssembly Module (`Wasm.SlhDsaModule`)

Extends `Wasm.PrimitivesModule` (functions `0..10`) with:
- Streaming SHA-256, SHA-512, and SHAKE256 (`11..19`) supporting arbitrary message
  lengths up to `< 2^61` bytes in fixed O(1) 4-page (256 KiB) linear memory (no `memory.grow`).
- Full FIPS 205 SLH-DSA core (`20..41`) for all 12 pure parameter sets, with:
  - Static read-only parameter table at `[1280 .. 2240)`
  - Branchless 15-step `wots_sign_and_pk` and branchless `climb` (universal constant-time
    leakage trace for `keygen` and `sign`, independent of keys, randomness, and message contents)
  - Full deterministic scratch-memory zeroization (`[4096 .. 65536)`) before returning from
    every top-level SLH-DSA export.
-/

namespace Wasm.SlhDsaModule

open Wasm
open Wasm.PrimitivesModule

/-! ## Memory Layout (Fixed 4 Pages = 262,144 Bytes) -/

-- Read-only constants: [0 .. 4096)
-- [0 .. 1241) inherited verbatim from PrimitivesModule.
def ADDR_PARAMS          : Nat := 1280   -- 12 * 80 = 960 bytes [1280 .. 2240)
def PARAM_STRIDE         : Nat := 80

-- Offsets within each 80-byte parameter row
def P_OFF_FAMILY         : Nat := 0
def P_OFF_N              : Nat := 4
def P_OFF_H              : Nat := 8
def P_OFF_D              : Nat := 12
def P_OFF_HP             : Nat := 16
def P_OFF_A              : Nat := 20
def P_OFF_K              : Nat := 24
def P_OFF_M              : Nat := 28
def P_OFF_LEN1           : Nat := 32
def P_OFF_LEN            : Nat := 36
def P_OFF_MD_BYTES       : Nat := 40
def P_OFF_TREE_BYTES     : Nat := 44
def P_OFF_LEAF_BYTES     : Nat := 48
def P_OFF_SIG_BYTES      : Nat := 52
def P_OFF_TREE_MASK      : Nat := 56  -- u64 (8 bytes)
def P_OFF_FORS_SIG_BYTES : Nat := 64
def P_OFF_XMSS_SIG_BYTES : Nat := 68
def P_OFF_LEAF_MASK      : Nat := 72

-- Full Wasm scratch region: [4096 .. 65536) (zeroed on export exit)
-- [4096 .. 16384): primitive scratch inherited from PrimitivesModule.
def FULL_SCRATCH_BASE    : Nat := 4096
def FULL_SCRATCH_LEN     : Nat := 61440  -- 65536 - 4096

-- Streaming hash state: [16384 .. 20480)
def ADDR_STR_SHA256_H    : Nat := 16384  -- 32B
def ADDR_STR_SHA256_BUF  : Nat := 16416  -- 64B
def ADDR_STR_SHA256_BLEN : Nat := 16480  -- 4B
def ADDR_STR_SHA256_TLEN : Nat := 16488  -- 8B

def ADDR_STR_SHA512_H    : Nat := 16512  -- 64B
def ADDR_STR_SHA512_BUF  : Nat := 16576  -- 128B
def ADDR_STR_SHA512_BLEN : Nat := 16704  -- 4B
def ADDR_STR_SHA512_TLEN : Nat := 16712  -- 8B

def ADDR_STR_KECCAK_A    : Nat := 16736  -- 200B
def ADDR_STR_KECCAK_POS  : Nat := 16936  -- 4B

def ADDR_STR_HMAC_OPAD   : Nat := 16960  -- 128B
def ADDR_STR_TMP         : Nat := 17088  -- 128B (ipad / innerHash / ctx header)
def ADDR_STR_MGF_SEED    : Nat := 17216  -- 192B (R || pkSeed || hash || counter)
def ADDR_SLH_R           : Nat := 17536  -- 32B
def ADDR_SLH_DIGEST      : Nat := 17568  -- 64B

-- SLH-DSA working memory: [20480 .. 65536)
def ADDR_HASH_IN         : Nat := 20480  -- 4096B [20480 .. 24576)
def ADDR_HASH_OUT        : Nat := 24576  -- 64B
def ADDR_WOTS_DIG        : Nat := 24704  -- 272B (68 * 4)
def ADDR_WOTS_TMP        : Nat := 25088  -- 2176B (68 * 32)
def ADDR_WOTS_CHAIN      : Nat := 27264  -- 64B (cur[32], sigSlot[32])
def ADDR_FORS_IDX        : Nat := 27392  -- 144B (36 * 4)
def ADDR_FORS_ROOTS      : Nat := 27648  -- 1152B (36 * 32)
def ADDR_FORS_SK         : Nat := 28800  -- 32B
def ADDR_CLIMB_PAIR      : Nat := 28864  -- 64B
def ADDR_CLIMB_NODE      : Nat := 28928  -- 32B
def ADDR_HT_ROOT         : Nat := 28960  -- 32B
def ADDR_PK_FORS         : Nat := 28992  -- 32B
def ADDR_NODE_STACK      : Nat := 29184  -- 1024B (16 * 64)

-- Caller I/O region: [65536 .. 262144) (wiped by JS finally)
def IO_CHUNK             : Nat := 65536   -- 64 KiB [65536 .. 131072)
def IO_SIG               : Nat := 131072  -- 64 KiB [131072 .. 196608)
def IO_SK                : Nat := 196608  -- 128B
def IO_PK                : Nat := 196736  -- 64B
def IO_RAND              : Nat := 196800  -- 32B
def IO_CTX               : Nat := 196864  -- 256B
def IO_END               : Nat := 197120

/-! ## Function Indices -/

-- 0..10 inherited from PrimitivesModule
def FN_SHA256_STREAM_INIT   : Nat := 11
def FN_SHA256_STREAM_UPDATE : Nat := 12
def FN_SHA256_STREAM_FINAL  : Nat := 13
def FN_SHA512_STREAM_INIT   : Nat := 14
def FN_SHA512_STREAM_UPDATE : Nat := 15
def FN_SHA512_STREAM_FINAL  : Nat := 16
def FN_SHAKE256_STREAM_INIT : Nat := 17
def FN_SHAKE256_STREAM_UPDATE : Nat := 18
def FN_SHAKE256_STREAM_FINAL : Nat := 19
def FN_SLH_HASH             : Nat := 20
def FN_BASE2B               : Nat := 21
def FN_WOTS_DIGITS          : Nat := 22
def FN_WOTS_PK_GEN          : Nat := 23
def FN_WOTS_SIGN_AND_PK     : Nat := 24
def FN_WOTS_PK_FROM_SIG     : Nat := 25
def FN_XMSS_NODE            : Nat := 26
def FN_CLIMB                : Nat := 27
def FN_XMSS_SIGN_AND_ROOT   : Nat := 28
def FN_XMSS_PK_FROM_SIG     : Nat := 29
def FN_FORS_NODE            : Nat := 30
def FN_FORS_SIGN            : Nat := 31
def FN_FORS_PK_FROM_SIG     : Nat := 32
def FN_SLH_KEYGEN_INTERNAL  : Nat := 33
def FN_SLH_PRFMSG_INIT      : Nat := 34
def FN_SLH_STREAM_UPDATE    : Nat := 35
def FN_SLH_PRFMSG_FINAL     : Nat := 36
def FN_SLH_HMSG_INIT        : Nat := 37
def FN_SLH_HMSG_FINAL       : Nat := 38
def FN_SLH_SIGN_FINISH      : Nat := 39
def FN_SLH_VERIFY_FINISH    : Nat := 40
def FN_SLH_ZERO_SCRATCH     : Nat := 41

/-! ## Parameter Table Data Segment -/

def paramTableList : List Spec.Params := [
  Spec.sha2_128s, Spec.sha2_128f,
  Spec.sha2_192s, Spec.sha2_192f,
  Spec.sha2_256s, Spec.sha2_256f,
  Spec.shake_128s, Spec.shake_128f,
  Spec.shake_192s, Spec.shake_192f,
  Spec.shake_256s, Spec.shake_256f
]

def encodeParamRow (p : Spec.Params) : List (BitVec 8) :=
  let fam := match p.family with | .sha2 => 0 | .shake => 1
  let treeMask : BitVec 64 := BitVec.ofNat 64 (2 ^ (p.h - p.hp) - 1)
  let leafMask : BitVec 32 := BitVec.ofNat 32 (2 ^ p.hp - 1)
  encodeU32LE (BitVec.ofNat 32 fam) ++
  encodeU32LE (BitVec.ofNat 32 p.n) ++
  encodeU32LE (BitVec.ofNat 32 p.h) ++
  encodeU32LE (BitVec.ofNat 32 p.d) ++
  encodeU32LE (BitVec.ofNat 32 p.hp) ++
  encodeU32LE (BitVec.ofNat 32 p.a) ++
  encodeU32LE (BitVec.ofNat 32 p.k) ++
  encodeU32LE (BitVec.ofNat 32 p.m) ++
  encodeU32LE (BitVec.ofNat 32 p.len1) ++
  encodeU32LE (BitVec.ofNat 32 p.len) ++
  encodeU32LE (BitVec.ofNat 32 p.mdBytes) ++
  encodeU32LE (BitVec.ofNat 32 p.treeBytes) ++
  encodeU32LE (BitVec.ofNat 32 p.leafBytes) ++
  encodeU32LE (BitVec.ofNat 32 p.sigBytes) ++
  encodeU64LE treeMask ++
  encodeU32LE (BitVec.ofNat 32 p.forsSigBytes) ++
  encodeU32LE (BitVec.ofNat 32 p.xmssSigBytes) ++
  encodeU32LE leafMask ++
  encodeU32LE 0#32

def slhDataSegments : List DataSeg :=
  dataSegments ++ [{ offset := ADDR_PARAMS, bytes := paramTableList.flatMap encodeParamRow }]

/-! ## Code Generation Helpers -/

def zeroScratchFull : List Instr :=
  [u32 FULL_SCRATCH_BASE, u32 0, u32 FULL_SCRATCH_LEN, .memoryFill]

def loadParam32 (pBaseLoc off : Nat) : List Instr :=
  [.localGet pBaseLoc, .i32Load off]

def loadParam64 (pBaseLoc off : Nat) : List Instr :=
  [.localGet pBaseLoc, .i64Load off]

def setParamBase (paramIdLoc pBaseLoc : Nat) : List Instr :=
  [u32 ADDR_PARAMS, .localGet paramIdLoc, u32 PARAM_STRIDE, .i32Mul, .i32Add, .localSet pBaseLoc]

/-- Store a 32-bit value big-endian at `mem[ptrLoc + off .. ptrLoc + off + 4)`. -/
def storeBE32Off (ptrLoc off valLoc : Nat) : List Instr :=
  [.localGet ptrLoc, .localGet valLoc, u32 24, .i32ShrU, .i32Store8 off,
   .localGet ptrLoc, .localGet valLoc, u32 16, .i32ShrU, .i32Store8 (off + 1),
   .localGet ptrLoc, .localGet valLoc, u32 8,  .i32ShrU, .i32Store8 (off + 2),
   .localGet ptrLoc, .localGet valLoc, .i32Store8 (off + 3)]

/-- Store a 64-bit value big-endian at `mem[ptrLoc + off .. ptrLoc + off + 8)`. -/
def storeBE64Off (ptrLoc off valLoc : Nat) : List Instr :=
  [.localGet ptrLoc, .localGet valLoc, u64 56, .i64ShrU, .i32WrapI64, .i32Store8 off,
   .localGet ptrLoc, .localGet valLoc, u64 48, .i64ShrU, .i32WrapI64, .i32Store8 (off + 1),
   .localGet ptrLoc, .localGet valLoc, u64 40, .i64ShrU, .i32WrapI64, .i32Store8 (off + 2),
   .localGet ptrLoc, .localGet valLoc, u64 32, .i64ShrU, .i32WrapI64, .i32Store8 (off + 3),
   .localGet ptrLoc, .localGet valLoc, u64 24, .i64ShrU, .i32WrapI64, .i32Store8 (off + 4),
   .localGet ptrLoc, .localGet valLoc, u64 16, .i64ShrU, .i32WrapI64, .i32Store8 (off + 5),
   .localGet ptrLoc, .localGet valLoc, u64 8,  .i64ShrU, .i32WrapI64, .i32Store8 (off + 6),
   .localGet ptrLoc, .localGet valLoc, .i32WrapI64, .i32Store8 (off + 7)]

/-! ## Streaming SHA-256 (`FN 11..13`) -/

def fnSha256StreamInit : Func :=
  { name := "sha256_stream_init", params := [], results := [], locals := [],
    body := [
      u32 ADDR_STR_SHA256_H, u32 ADDR_H256, u32 32, .memoryCopy,
      u32 ADDR_STR_SHA256_BLEN, u32 0, .i32Store 0,
      u32 ADDR_STR_SHA256_TLEN, u64 0, .i64Store 0
    ] }

def fnSha256StreamUpdate : Func :=
  let ptr := 0; let len := 1
  let i := 2; let blen := 3
  { name := "sha256_stream_update", params := [.i32, .i32], results := [],
    locals := [.i32, .i32],
    body :=
      [u32 ADDR_STR_SHA256_TLEN,
       u32 ADDR_STR_SHA256_TLEN, .i64Load 0,
       .localGet len, .i64ExtendI32U, .i64Add, .i64Store 0,
       u32 ADDR_STR_SHA256_BLEN, .i32Load 0, .localSet blen] ++
      wasmFor i [.localGet len] [
        u32 ADDR_STR_SHA256_BUF, .localGet blen, .i32Add,
        .localGet ptr, .localGet i, .i32Add, .i32Load8U 0, .i32Store8 0,
        .localGet blen, u32 1, .i32Add, .localTee blen,
        u32 64, .i32Eq,
        .ifElse [
          u32 ADDR_ST256, u32 ADDR_STR_SHA256_H, u32 32, .memoryCopy,
          u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS,
          u32 ADDR_STR_SHA256_H, u32 ADDR_ST256, u32 32, .memoryCopy,
          u32 0, .localSet blen
        ] []
      ] ++
      [u32 ADDR_STR_SHA256_BLEN, .localGet blen, .i32Store 0] }

def fnSha256StreamFinal : Func :=
  let outPtr := 0
  let blen := 1; let i := 2; let w := 3; let ptr := 4; let bits := 5
  { name := "sha256_stream_final", params := [.i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i64],
    body :=
      [u32 ADDR_STR_SHA256_BLEN, .i32Load 0, .localSet blen,
       u32 ADDR_STR_SHA256_TLEN, .i64Load 0, u64 3, .i64Shl, .localSet bits,
       u32 ADDR_ST256, u32 ADDR_STR_SHA256_H, u32 32, .memoryCopy,
       u32 ADDR_STR_SHA256_BUF, .localGet blen, .i32Add, u32 0x80, .i32Store8 0,
       .localGet blen, u32 1, .i32Add, .localSet blen,
       .localGet blen, u32 56, .i32GtU,
       .ifElse [
         u32 ADDR_STR_SHA256_BUF, .localGet blen, .i32Add,
         u32 0, u32 64, .localGet blen, .i32Sub, .memoryFill,
         u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS,
         u32 0, .localSet blen
       ] [],
       u32 ADDR_STR_SHA256_BUF, .localGet blen, .i32Add,
       u32 0, u32 56, .localGet blen, .i32Sub, .memoryFill,
       u32 (ADDR_STR_SHA256_BUF + 56), .localSet ptr] ++
      storeBE64 ptr bits ++
      [u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS] ++
      wasmFor i [u32 8] (
        [.localGet outPtr, .localGet i, u32 4, .i32Mul, .i32Add, .localSet ptr,
         u32 ADDR_ST256, .localGet i, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet w] ++
        storeBE32 ptr w
      ) }

/-! ## Streaming SHA-512 (`FN 14..16`) -/

def fnSha512StreamInit : Func :=
  { name := "sha512_stream_init", params := [], results := [], locals := [],
    body := [
      u32 ADDR_STR_SHA512_H, u32 ADDR_H512, u32 64, .memoryCopy,
      u32 ADDR_STR_SHA512_BLEN, u32 0, .i32Store 0,
      u32 ADDR_STR_SHA512_TLEN, u64 0, .i64Store 0
    ] }

def fnSha512StreamUpdate : Func :=
  let ptr := 0; let len := 1
  let i := 2; let blen := 3
  { name := "sha512_stream_update", params := [.i32, .i32], results := [],
    locals := [.i32, .i32],
    body :=
      [u32 ADDR_STR_SHA512_TLEN,
       u32 ADDR_STR_SHA512_TLEN, .i64Load 0,
       .localGet len, .i64ExtendI32U, .i64Add, .i64Store 0,
       u32 ADDR_STR_SHA512_BLEN, .i32Load 0, .localSet blen] ++
      wasmFor i [.localGet len] [
        u32 ADDR_STR_SHA512_BUF, .localGet blen, .i32Add,
        .localGet ptr, .localGet i, .i32Add, .i32Load8U 0, .i32Store8 0,
        .localGet blen, u32 1, .i32Add, .localTee blen,
        u32 128, .i32Eq,
        .ifElse [
          u32 ADDR_ST512, u32 ADDR_STR_SHA512_H, u32 64, .memoryCopy,
          u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS,
          u32 ADDR_STR_SHA512_H, u32 ADDR_ST512, u32 64, .memoryCopy,
          u32 0, .localSet blen
        ] []
      ] ++
      [u32 ADDR_STR_SHA512_BLEN, .localGet blen, .i32Store 0] }

def fnSha512StreamFinal : Func :=
  let outPtr := 0
  let blen := 1; let i := 2; let ptr := 3; let w := 4; let bits := 5
  { name := "sha512_stream_final", params := [.i32], results := [],
    locals := [.i32, .i32, .i32, .i64, .i64],
    body :=
      [u32 ADDR_STR_SHA512_BLEN, .i32Load 0, .localSet blen,
       u32 ADDR_STR_SHA512_TLEN, .i64Load 0, u64 3, .i64Shl, .localSet bits,
       u32 ADDR_ST512, u32 ADDR_STR_SHA512_H, u32 64, .memoryCopy,
       u32 ADDR_STR_SHA512_BUF, .localGet blen, .i32Add, u32 0x80, .i32Store8 0,
       .localGet blen, u32 1, .i32Add, .localSet blen,
       .localGet blen, u32 112, .i32GtU,
       .ifElse [
         u32 ADDR_STR_SHA512_BUF, .localGet blen, .i32Add,
         u32 0, u32 128, .localGet blen, .i32Sub, .memoryFill,
         u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS,
         u32 0, .localSet blen
       ] [],
       u32 ADDR_STR_SHA512_BUF, .localGet blen, .i32Add,
       u32 0, u32 120, .localGet blen, .i32Sub, .memoryFill,
       u32 (ADDR_STR_SHA512_BUF + 120), .localSet ptr] ++
      storeBE64 ptr bits ++
      [u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS] ++
      wasmFor i [u32 8] (
        [.localGet outPtr, .localGet i, u32 8, .i32Mul, .i32Add, .localSet ptr,
         u32 ADDR_ST512, .localGet i, u32 8, .i32Mul, .i32Add, .i64Load 0, .localSet w] ++
        storeBE64 ptr w
      ) }

/-! ## Streaming SHAKE256 (`FN 17..19`) -/

def fnShake256StreamInit : Func :=
  { name := "shake256_stream_init", params := [], results := [], locals := [],
    body := [
      u32 ADDR_STR_KECCAK_A, u32 0, u32 200, .memoryFill,
      u32 ADDR_STR_KECCAK_POS, u32 0, .i32Store 0
    ] }

def fnShake256StreamUpdate : Func :=
  let ptr := 0; let len := 1
  let i := 2; let pos := 3
  { name := "shake256_stream_update", params := [.i32, .i32], results := [],
    locals := [.i32, .i32],
    body :=
      [u32 ADDR_STR_KECCAK_POS, .i32Load 0, .localSet pos] ++
      wasmFor i [.localGet len] [
        u32 ADDR_STR_KECCAK_A, .localGet pos, .i32Add,
        u32 ADDR_STR_KECCAK_A, .localGet pos, .i32Add, .i32Load8U 0,
        .localGet ptr, .localGet i, .i32Add, .i32Load8U 0, .i32Xor, .i32Store8 0,
        .localGet pos, u32 1, .i32Add, .localTee pos,
        u32 136, .i32Eq,
        .ifElse [
          u32 ADDR_KECCAK_A, u32 ADDR_STR_KECCAK_A, u32 200, .memoryCopy,
          .call FN_KECCAK_PERMUTE,
          u32 ADDR_STR_KECCAK_A, u32 ADDR_KECCAK_A, u32 200, .memoryCopy,
          u32 0, .localSet pos
        ] []
      ] ++
      [u32 ADDR_STR_KECCAK_POS, .localGet pos, .i32Store 0] }

def fnShake256StreamFinal : Func :=
  let outPtr := 0; let outLen := 1
  let pos := 2; let i := 3
  { name := "shake256_stream_final", params := [.i32, .i32], results := [],
    locals := [.i32, .i32],
    body :=
      [u32 ADDR_STR_KECCAK_POS, .i32Load 0, .localSet pos,
       u32 ADDR_STR_KECCAK_A, .localGet pos, .i32Add,
       u32 ADDR_STR_KECCAK_A, .localGet pos, .i32Add, .i32Load8U 0,
       u32 0x1F, .i32Xor, .i32Store8 0,
       u32 (ADDR_STR_KECCAK_A + 135),
       u32 (ADDR_STR_KECCAK_A + 135), .i32Load8U 0,
       u32 0x80, .i32Xor, .i32Store8 0,
       u32 ADDR_KECCAK_A, u32 ADDR_STR_KECCAK_A, u32 200, .memoryCopy,
       .call FN_KECCAK_PERMUTE,
       u32 0, .localSet pos] ++
      wasmFor i [.localGet outLen] [
        .localGet pos, u32 136, .i32Eq,
        .ifElse [
          .call FN_KECCAK_PERMUTE,
          u32 0, .localSet pos
        ] [],
        .localGet outPtr, .localGet i, .i32Add,
        u32 ADDR_KECCAK_A, .localGet pos, .i32Add, .i32Load8U 0, .i32Store8 0,
        .localGet pos, u32 1, .i32Add, .localSet pos
      ] }

/-! ## Unified Tweakable Hash `slh_hash` (`F`, `PRF`, `H`, `T`) (`FN 20`) -/

def fnSlhHash : Func :=
  let paramId := 0; let isHT := 1; let pkSeedPtr := 2; let layer := 3
  let tree := 4; let typ := 5; let keypair := 6; let word2 := 7
  let word3 := 8; let msgPtr := 9; let msgLen := 10; let outPtr := 11
  let pBase := 12; let n := 13; let fam := 14; let aPtr := 15
  { name := "slh_hash",
    params := [.i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32, .i32, .i32, .i32],
    results := [],
    locals := [.i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_FAMILY ++ [.localSet fam] ++
      [.localGet fam,
       .ifElse (
         [u32 ADDR_HASH_IN, .localGet pkSeedPtr, .localGet n, .memoryCopy,
          u32 ADDR_HASH_IN, .localGet n, .i32Add, .localSet aPtr] ++
         storeBE32Off aPtr 0 layer ++
         [.localGet aPtr, u32 4, .i32Add, u32 0, u32 4, .memoryFill] ++
         storeBE64Off aPtr 8 tree ++
         storeBE32Off aPtr 16 typ ++
         storeBE32Off aPtr 20 keypair ++
         storeBE32Off aPtr 24 word2 ++
         storeBE32Off aPtr 28 word3 ++
         [.localGet aPtr, u32 32, .i32Add, .localGet msgPtr, .localGet msgLen, .memoryCopy,
          .call FN_SHAKE256_STREAM_INIT,
          u32 ADDR_HASH_IN, .localGet n, u32 32, .i32Add, .localGet msgLen, .i32Add,
          .call FN_SHAKE256_STREAM_UPDATE,
          .localGet outPtr, .localGet n, .call FN_SHAKE256_STREAM_FINAL]
       ) (
         [.localGet isHT, .i32Eqz, .localGet n, u32 16, .i32Eq, .i32Or,
          .ifElse (
            [u32 ADDR_HASH_IN, .localGet pkSeedPtr, .localGet n, .memoryCopy,
             u32 ADDR_HASH_IN, .localGet n, .i32Add, u32 0, u32 64, .localGet n, .i32Sub, .memoryFill,
             u32 (ADDR_HASH_IN + 64), .localSet aPtr,
             .localGet aPtr, .localGet layer, .i32Store8 0] ++
            storeBE64Off aPtr 1 tree ++
            [.localGet aPtr, .localGet typ, .i32Store8 9] ++
            storeBE32Off aPtr 10 keypair ++
            storeBE32Off aPtr 14 word2 ++
            storeBE32Off aPtr 18 word3 ++
            [u32 (ADDR_HASH_IN + 86), .localGet msgPtr, .localGet msgLen, .memoryCopy,
             u32 0, u32 0, u32 ADDR_HASH_IN, u32 86, .localGet msgLen, .i32Add, u32 ADDR_HASH_OUT,
             .call FN_SHA256_CORE_INNER,
             .localGet outPtr, u32 ADDR_HASH_OUT, .localGet n, .memoryCopy]
          ) (
            [u32 ADDR_HASH_IN, .localGet pkSeedPtr, .localGet n, .memoryCopy,
             u32 ADDR_HASH_IN, .localGet n, .i32Add, u32 0, u32 128, .localGet n, .i32Sub, .memoryFill,
             u32 (ADDR_HASH_IN + 128), .localSet aPtr,
             .localGet aPtr, .localGet layer, .i32Store8 0] ++
            storeBE64Off aPtr 1 tree ++
            [.localGet aPtr, .localGet typ, .i32Store8 9] ++
            storeBE32Off aPtr 10 keypair ++
            storeBE32Off aPtr 14 word2 ++
            storeBE32Off aPtr 18 word3 ++
            [u32 (ADDR_HASH_IN + 150), .localGet msgPtr, .localGet msgLen, .memoryCopy,
             u32 0, u32 0, u32 ADDR_HASH_IN, u32 150, .localGet msgLen, .i32Add, u32 ADDR_HASH_OUT,
             .call FN_SHA512_CORE_INNER,
             .localGet outPtr, u32 ADDR_HASH_OUT, .localGet n, .memoryCopy]
          )]
       )] }

/-! ## `base2b` & `wots_digits` (`FN 21..22`) -/

def fnBase2b : Func :=
  let xPtr := 0; let b := 1; let count := 2; let outPtr := 3
  let inp := 4; let bits := 5; let total := 6; let mask := 7; let i := 8
  { name := "base2b", params := [.i32, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32],
    body :=
      [u32 0, .localSet inp,
       u32 0, .localSet bits,
       u32 0, .localSet total,
       u32 1, .localGet b, .i32Shl, u32 1, .i32Sub, .localSet mask] ++
      wasmFor i [.localGet count] [
        .block [.loop [
          .localGet bits, .localGet b, .i32GeU, .brIf 1,
          .localGet total, u32 8, .i32Shl,
          .localGet xPtr, .localGet inp, .i32Add, .i32Load8U 0, .i32Add, .localSet total,
          .localGet inp, u32 1, .i32Add, .localSet inp,
          .localGet bits, u32 8, .i32Add, .localSet bits,
          .br 0
        ]],
        .localGet bits, .localGet b, .i32Sub, .localSet bits,
        .localGet outPtr, .localGet i, u32 4, .i32Mul, .i32Add,
        .localGet total, .localGet bits, .i32ShrU, .localGet mask, .i32And,
        .i32Store 0
      ] }

def fnWotsDigits : Func :=
  let paramId := 0; let msgPtr := 1; let outPtr := 2
  let pBase := 3; let len1 := 4; let i := 5; let csum := 6
  { name := "wots_digits", params := [.i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_LEN1 ++ [.localSet len1] ++
      [.localGet msgPtr, u32 4, .localGet len1, .localGet outPtr, .call FN_BASE2B,
       u32 0, .localSet csum] ++
      wasmFor i [.localGet len1] [
        .localGet csum,
        u32 15, .localGet outPtr, .localGet i, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Sub,
        .i32Add, .localSet csum
      ] ++
      [.localGet csum, u32 4, .i32Shl, .localSet csum,
       u32 ADDR_WOTS_CHAIN, .localGet csum, u32 8, .i32ShrU, .i32Store8 0,
       u32 (ADDR_WOTS_CHAIN + 1), .localGet csum, .i32Store8 0,
       u32 ADDR_WOTS_CHAIN, u32 4, u32 3,
       .localGet outPtr, .localGet len1, u32 4, .i32Mul, .i32Add,
       .call FN_BASE2B] }

/-! ## WOTS+ (`FN 23..25`) -/

def fnWotsPkGen : Func :=
  let paramId := 0; let skSeedPtr := 1; let pkSeedPtr := 2; let layer := 3
  let tree := 4; let keypair := 5; let outPtr := 6
  let pBase := 7; let n := 8; let len := 9; let i := 10; let s := 11
  { name := "wots_pk_gen",
    params := [.i32, .i32, .i32, .i32, .i64, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_LEN ++ [.localSet len] ++
      wasmFor i [.localGet len] (
        [.localGet paramId, u32 0, .localGet pkSeedPtr, .localGet layer, .localGet tree,
         u32 Spec.WOTS_PRF, .localGet keypair, .localGet i, u32 0,
         .localGet skSeedPtr, .localGet n, u32 ADDR_WOTS_CHAIN,
         .call FN_SLH_HASH] ++
        wasmFor s [u32 15] [
          .localGet paramId, u32 0, .localGet pkSeedPtr, .localGet layer, .localGet tree,
          u32 Spec.WOTS_HASH, .localGet keypair, .localGet i, .localGet s,
          u32 ADDR_WOTS_CHAIN, .localGet n, u32 ADDR_WOTS_CHAIN,
          .call FN_SLH_HASH
        ] ++
        [u32 ADDR_WOTS_TMP, .localGet i, .localGet n, .i32Mul, .i32Add,
         u32 ADDR_WOTS_CHAIN, .localGet n, .memoryCopy]
      ) ++
      [.localGet paramId, u32 1, .localGet pkSeedPtr, .localGet layer, .localGet tree,
       u32 Spec.WOTS_PK, .localGet keypair, u32 0, u32 0,
       u32 ADDR_WOTS_TMP, .localGet len, .localGet n, .i32Mul, .localGet outPtr,
       .call FN_SLH_HASH] }

def fnWotsSignAndPk : Func :=
  let paramId := 0; let msgPtr := 1; let skSeedPtr := 2; let pkSeedPtr := 3
  let layer := 4; let tree := 5; let keypair := 6; let sigOutPtr := 7; let pkOutPtr := 8
  let pBase := 9; let n := 10; let len := 11; let i := 12; let s := 13
  let d := 14; let mask := 15; let b := 16; let sb := 17
  { name := "wots_sign_and_pk",
    params := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_LEN ++ [.localSet len] ++
      [.localGet paramId, .localGet msgPtr, u32 ADDR_WOTS_DIG, .call FN_WOTS_DIGITS] ++
      wasmFor i [.localGet len] (
        [u32 ADDR_WOTS_DIG, .localGet i, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet d,
         .localGet paramId, u32 0, .localGet pkSeedPtr, .localGet layer, .localGet tree,
         u32 Spec.WOTS_PRF, .localGet keypair, .localGet i, u32 0,
         .localGet skSeedPtr, .localGet n, u32 ADDR_WOTS_CHAIN,
         .call FN_SLH_HASH,
         u32 (ADDR_WOTS_CHAIN + 32), u32 ADDR_WOTS_CHAIN, .localGet n, .memoryCopy] ++
        wasmFor s [u32 15] (
          [.localGet paramId, u32 0, .localGet pkSeedPtr, .localGet layer, .localGet tree,
           u32 Spec.WOTS_HASH, .localGet keypair, .localGet i, .localGet s,
           u32 ADDR_WOTS_CHAIN, .localGet n, u32 ADDR_WOTS_CHAIN,
           .call FN_SLH_HASH,
           u32 0, .localGet s, u32 1, .i32Add, .localGet d, .i32Eq, .i32Sub, .localSet mask] ++
          wasmFor b [.localGet n] [
            u32 (ADDR_WOTS_CHAIN + 32), .localGet b, .i32Add, .i32Load8U 0, .localSet sb,
            u32 (ADDR_WOTS_CHAIN + 32), .localGet b, .i32Add,
            .localGet sb,
            .localGet sb, u32 ADDR_WOTS_CHAIN, .localGet b, .i32Add, .i32Load8U 0, .i32Xor,
            .localGet mask, .i32And, .i32Xor,
            .i32Store8 0
          ]
        ) ++
        [.localGet sigOutPtr, .localGet i, .localGet n, .i32Mul, .i32Add,
         u32 (ADDR_WOTS_CHAIN + 32), .localGet n, .memoryCopy,
         u32 ADDR_WOTS_TMP, .localGet i, .localGet n, .i32Mul, .i32Add,
         u32 ADDR_WOTS_CHAIN, .localGet n, .memoryCopy]
      ) ++
      [.localGet paramId, u32 1, .localGet pkSeedPtr, .localGet layer, .localGet tree,
       u32 Spec.WOTS_PK, .localGet keypair, u32 0, u32 0,
       u32 ADDR_WOTS_TMP, .localGet len, .localGet n, .i32Mul, .localGet pkOutPtr,
       .call FN_SLH_HASH] }

def fnWotsPkFromSig : Func :=
  let paramId := 0; let sigPtr := 1; let msgPtr := 2; let pkSeedPtr := 3
  let layer := 4; let tree := 5; let keypair := 6; let outPtr := 7
  let pBase := 8; let n := 9; let len := 10; let i := 11; let s := 12; let d := 13
  { name := "wots_pk_from_sig",
    params := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_LEN ++ [.localSet len] ++
      [.localGet paramId, .localGet msgPtr, u32 ADDR_WOTS_DIG, .call FN_WOTS_DIGITS] ++
      wasmFor i [.localGet len] (
        [u32 ADDR_WOTS_DIG, .localGet i, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet d,
         u32 ADDR_WOTS_CHAIN,
         .localGet sigPtr, .localGet i, .localGet n, .i32Mul, .i32Add,
         .localGet n, .memoryCopy] ++
        wasmFor s [u32 15, .localGet d, .i32Sub] [
          .localGet paramId, u32 0, .localGet pkSeedPtr, .localGet layer, .localGet tree,
          u32 Spec.WOTS_HASH, .localGet keypair, .localGet i, .localGet d, .localGet s, .i32Add,
          u32 ADDR_WOTS_CHAIN, .localGet n, u32 ADDR_WOTS_CHAIN,
          .call FN_SLH_HASH
        ] ++
        [u32 ADDR_WOTS_TMP, .localGet i, .localGet n, .i32Mul, .i32Add,
         u32 ADDR_WOTS_CHAIN, .localGet n, .memoryCopy]
      ) ++
      [.localGet paramId, u32 1, .localGet pkSeedPtr, .localGet layer, .localGet tree,
       u32 Spec.WOTS_PK, .localGet keypair, u32 0, u32 0,
       u32 ADDR_WOTS_TMP, .localGet len, .localGet n, .i32Mul, .localGet outPtr,
       .call FN_SLH_HASH] }

/-! ## XMSS & Branchless `climb` (`FN 26..29`) -/

def fnXmssNode : Func :=
  let paramId := 0; let skSeedPtr := 1; let pkSeedPtr := 2; let layer := 3
  let tree := 4; let idx := 5; let height := 6; let outPtr := 7
  let pBase := 8; let n := 9; let slot := 10
  { name := "xmss_node",
    params := [.i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32],
    body :=
      [.localGet height, .i32Eqz,
       .ifElse [
         .localGet paramId, .localGet skSeedPtr, .localGet pkSeedPtr,
         .localGet layer, .localGet tree, .localGet idx, .localGet outPtr,
         .call FN_WOTS_PK_GEN
       ] (
         setParamBase paramId pBase ++
         loadParam32 pBase P_OFF_N ++ [.localSet n] ++
         [u32 ADDR_NODE_STACK, .localGet height, u32 1, .i32Sub, u32 64, .i32Mul, .i32Add, .localSet slot,
          .localGet paramId, .localGet skSeedPtr, .localGet pkSeedPtr,
          .localGet layer, .localGet tree,
          .localGet idx, u32 1, .i32Shl,
          .localGet height, u32 1, .i32Sub,
          .localGet slot,
          .call FN_XMSS_NODE,
          .localGet paramId, .localGet skSeedPtr, .localGet pkSeedPtr,
          .localGet layer, .localGet tree,
          .localGet idx, u32 1, .i32Shl, u32 1, .i32Add,
          .localGet height, u32 1, .i32Sub,
          .localGet slot, .localGet n, .i32Add,
          .call FN_XMSS_NODE,
          .localGet paramId, u32 1, .localGet pkSeedPtr,
          .localGet layer, .localGet tree, u32 Spec.TREE, u32 0,
          .localGet height, .localGet idx,
          .localGet slot, .localGet n, u32 1, .i32Shl, .localGet outPtr,
          .call FN_SLH_HASH]
       )] }

def fnClimb : Func :=
  let paramId := 0; let nodePtr := 1; let idx := 2; let treeIdx := 3
  let authPtr := 4; let height := 5; let pkSeedPtr := 6; let layer := 7
  let tree := 8; let typ := 9; let keypair := 10; let outPtr := 11
  let pBase := 12; let n := 13; let j := 14; let bit := 15; let mask := 16
  let b := 17; let nb := 18; let ab := 19; let diff := 20
  { name := "climb",
    params := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32],
    results := [],
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      [u32 ADDR_CLIMB_NODE, .localGet nodePtr, .localGet n, .memoryCopy] ++
      wasmFor j [.localGet height] (
        [.localGet idx, .localGet j, .i32ShrU, u32 1, .i32And, .localSet bit,
         u32 0, .localGet bit, .i32Sub, .localSet mask,
         .localGet treeIdx, .localGet bit, .i32Sub, u32 1, .i32ShrU, .localSet treeIdx] ++
        wasmFor b [.localGet n] [
          u32 ADDR_CLIMB_NODE, .localGet b, .i32Add, .i32Load8U 0, .localSet nb,
          .localGet authPtr, .localGet j, .localGet n, .i32Mul, .i32Add, .localGet b, .i32Add,
          .i32Load8U 0, .localSet ab,
          .localGet nb, .localGet ab, .i32Xor, .localGet mask, .i32And, .localSet diff,
          u32 ADDR_CLIMB_PAIR, .localGet b, .i32Add,
          .localGet nb, .localGet diff, .i32Xor, .i32Store8 0,
          u32 ADDR_CLIMB_PAIR, .localGet n, .i32Add, .localGet b, .i32Add,
          .localGet ab, .localGet diff, .i32Xor, .i32Store8 0
        ] ++
        [.localGet paramId, u32 1, .localGet pkSeedPtr, .localGet layer, .localGet tree,
         .localGet typ, .localGet keypair, .localGet j, u32 1, .i32Add, .localGet treeIdx,
         u32 ADDR_CLIMB_PAIR, .localGet n, u32 1, .i32Shl, u32 ADDR_CLIMB_NODE,
         .call FN_SLH_HASH]
      ) ++
      [.localGet outPtr, u32 ADDR_CLIMB_NODE, .localGet n, .memoryCopy] }

def fnXmssSignAndRoot : Func :=
  let paramId := 0; let msgPtr := 1; let skSeedPtr := 2; let pkSeedPtr := 3
  let layer := 4; let tree := 5; let leaf := 6; let sigOutPtr := 7; let rootOutPtr := 8
  let pBase := 9; let n := 10; let hp := 11; let authPtr := 12; let j := 13
  { name := "xmss_sign_and_root",
    params := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_HP ++ [.localSet hp] ++
      [.localGet sigOutPtr] ++ loadParam32 pBase P_OFF_LEN ++ [.localGet n, .i32Mul, .i32Add, .localSet authPtr,
       .localGet paramId, .localGet msgPtr, .localGet skSeedPtr, .localGet pkSeedPtr,
       .localGet layer, .localGet tree, .localGet leaf, .localGet sigOutPtr, u32 ADDR_CLIMB_NODE,
       .call FN_WOTS_SIGN_AND_PK] ++
      wasmFor j [.localGet hp] [
        .localGet paramId, .localGet skSeedPtr, .localGet pkSeedPtr,
        .localGet layer, .localGet tree,
        .localGet leaf, .localGet j, .i32ShrU, u32 1, .i32Xor,
        .localGet j,
        .localGet authPtr, .localGet j, .localGet n, .i32Mul, .i32Add,
        .call FN_XMSS_NODE
      ] ++
      [.localGet paramId, u32 ADDR_CLIMB_NODE, .localGet leaf, .localGet leaf,
       .localGet authPtr, .localGet hp, .localGet pkSeedPtr,
       .localGet layer, .localGet tree, u32 Spec.TREE, u32 0, .localGet rootOutPtr,
       .call FN_CLIMB] }

def fnXmssPkFromSig : Func :=
  let paramId := 0; let leaf := 1; let sigPtr := 2; let msgPtr := 3
  let pkSeedPtr := 4; let layer := 5; let tree := 6; let outPtr := 7
  let pBase := 8; let n := 9; let hp := 10; let authPtr := 11
  { name := "xmss_pk_from_sig",
    params := [.i32, .i32, .i32, .i32, .i32, .i32, .i64, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_HP ++ [.localSet hp] ++
      [.localGet sigPtr] ++ loadParam32 pBase P_OFF_LEN ++ [.localGet n, .i32Mul, .i32Add, .localSet authPtr,
       .localGet paramId, .localGet sigPtr, .localGet msgPtr, .localGet pkSeedPtr,
       .localGet layer, .localGet tree, .localGet leaf, u32 ADDR_CLIMB_NODE,
       .call FN_WOTS_PK_FROM_SIG,
       .localGet paramId, u32 ADDR_CLIMB_NODE, .localGet leaf, .localGet leaf,
       .localGet authPtr, .localGet hp, .localGet pkSeedPtr,
       .localGet layer, .localGet tree, u32 Spec.TREE, u32 0, .localGet outPtr,
       .call FN_CLIMB] }

/-! ## FORS (`FN 30..32`) -/

def fnForsNode : Func :=
  let paramId := 0; let skSeedPtr := 1; let pkSeedPtr := 2; let layer := 3
  let tree := 4; let keypair := 5; let idx := 6; let height := 7; let outPtr := 8
  let pBase := 9; let n := 10; let slot := 11
  { name := "fors_node",
    params := [.i32, .i32, .i32, .i32, .i64, .i32, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      [.localGet height, .i32Eqz,
       .ifElse [
         .localGet paramId, u32 0, .localGet pkSeedPtr, .localGet layer, .localGet tree,
         u32 Spec.FORS_PRF, .localGet keypair, u32 0, .localGet idx,
         .localGet skSeedPtr, .localGet n, u32 ADDR_FORS_SK,
         .call FN_SLH_HASH,
         .localGet paramId, u32 0, .localGet pkSeedPtr, .localGet layer, .localGet tree,
         u32 Spec.FORS_TREE, .localGet keypair, u32 0, .localGet idx,
         u32 ADDR_FORS_SK, .localGet n, .localGet outPtr,
         .call FN_SLH_HASH
       ] [
         u32 ADDR_NODE_STACK, .localGet height, u32 1, .i32Sub, u32 64, .i32Mul, .i32Add, .localSet slot,
         .localGet paramId, .localGet skSeedPtr, .localGet pkSeedPtr,
         .localGet layer, .localGet tree, .localGet keypair,
         .localGet idx, u32 1, .i32Shl,
         .localGet height, u32 1, .i32Sub,
         .localGet slot,
         .call FN_FORS_NODE,
         .localGet paramId, .localGet skSeedPtr, .localGet pkSeedPtr,
         .localGet layer, .localGet tree, .localGet keypair,
         .localGet idx, u32 1, .i32Shl, u32 1, .i32Add,
         .localGet height, u32 1, .i32Sub,
         .localGet slot, .localGet n, .i32Add,
         .call FN_FORS_NODE,
         .localGet paramId, u32 1, .localGet pkSeedPtr,
         .localGet layer, .localGet tree, u32 Spec.FORS_TREE, .localGet keypair,
         .localGet height, .localGet idx,
         .localGet slot, .localGet n, u32 1, .i32Shl, .localGet outPtr,
         .call FN_SLH_HASH
       ]] }

def fnForsSign : Func :=
  let paramId := 0; let mdPtr := 1; let skSeedPtr := 2; let pkSeedPtr := 3
  let layer := 4; let tree := 5; let keypair := 6; let sigOutPtr := 7
  let pBase := 8; let n := 9; let a := 10; let k := 11; let i := 12; let j := 13
  let idx := 14; let treeBase := 15
  { name := "fors_sign",
    params := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_A ++ [.localSet a] ++
      loadParam32 pBase P_OFF_K ++ [.localSet k] ++
      [.localGet mdPtr, .localGet a, .localGet k, u32 ADDR_FORS_IDX, .call FN_BASE2B] ++
      wasmFor i [.localGet k] (
        [u32 ADDR_FORS_IDX, .localGet i, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet idx,
         .localGet sigOutPtr,
         .localGet i, .localGet a, u32 1, .i32Add, .i32Mul, .localGet n, .i32Mul, .i32Add,
         .localSet treeBase,
         .localGet paramId, u32 0, .localGet pkSeedPtr, .localGet layer, .localGet tree,
         u32 Spec.FORS_PRF, .localGet keypair, u32 0,
         .localGet i, .localGet a, .i32Shl, .localGet idx, .i32Add,
         .localGet skSeedPtr, .localGet n, .localGet treeBase,
         .call FN_SLH_HASH] ++
        wasmFor j [.localGet a] [
          .localGet paramId, .localGet skSeedPtr, .localGet pkSeedPtr,
          .localGet layer, .localGet tree, .localGet keypair,
          .localGet i, .localGet a, .localGet j, .i32Sub, .i32Shl,
          .localGet idx, .localGet j, .i32ShrU, u32 1, .i32Xor, .i32Add,
          .localGet j,
          .localGet treeBase, .localGet j, u32 1, .i32Add, .localGet n, .i32Mul, .i32Add,
          .call FN_FORS_NODE
        ]
      ) }

def fnForsPkFromSig : Func :=
  let paramId := 0; let sigPtr := 1; let mdPtr := 2; let pkSeedPtr := 3
  let layer := 4; let tree := 5; let keypair := 6; let outPtr := 7
  let pBase := 8; let n := 9; let a := 10; let k := 11; let i := 12
  let idx := 13; let leaf := 14; let treeBase := 15
  { name := "fors_pk_from_sig",
    params := [.i32, .i32, .i32, .i32, .i32, .i64, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_A ++ [.localSet a] ++
      loadParam32 pBase P_OFF_K ++ [.localSet k] ++
      [.localGet mdPtr, .localGet a, .localGet k, u32 ADDR_FORS_IDX, .call FN_BASE2B] ++
      wasmFor i [.localGet k] [
        u32 ADDR_FORS_IDX, .localGet i, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet idx,
        .localGet i, .localGet a, .i32Shl, .localGet idx, .i32Add, .localSet leaf,
        .localGet sigPtr,
        .localGet i, .localGet a, u32 1, .i32Add, .i32Mul, .localGet n, .i32Mul, .i32Add,
        .localSet treeBase,
        .localGet paramId, u32 0, .localGet pkSeedPtr, .localGet layer, .localGet tree,
        u32 Spec.FORS_TREE, .localGet keypair, u32 0, .localGet leaf,
        .localGet treeBase, .localGet n, u32 ADDR_CLIMB_NODE,
        .call FN_SLH_HASH,
        .localGet paramId, u32 ADDR_CLIMB_NODE, .localGet idx, .localGet leaf,
        .localGet treeBase, .localGet n, .i32Add, .localGet a, .localGet pkSeedPtr,
        .localGet layer, .localGet tree, u32 Spec.FORS_TREE, .localGet keypair,
        u32 ADDR_FORS_ROOTS, .localGet i, .localGet n, .i32Mul, .i32Add,
        .call FN_CLIMB
      ] ++
      [.localGet paramId, u32 1, .localGet pkSeedPtr, .localGet layer, .localGet tree,
       u32 Spec.FORS_ROOTS, .localGet keypair, u32 0, u32 0,
       u32 ADDR_FORS_ROOTS, .localGet k, .localGet n, .i32Mul, .localGet outPtr,
       .call FN_SLH_HASH] }

/-! ## Top-Level SLH-DSA Exports (`FN 33..41`) -/

def fnSlhKeygenInternal : Func :=
  let paramId := 0; let skSeedPtr := 1; let skPrfPtr := 2; let pkSeedPtr := 3
  let skOutPtr := 4; let pkOutPtr := 5
  let pBase := 6; let n := 7; let d := 8; let hp := 9
  { name := "slh_keygen_internal",
    params := [.i32, .i32, .i32, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_D ++ [.localSet d] ++
      loadParam32 pBase P_OFF_HP ++ [.localSet hp] ++
      [.localGet paramId, .localGet skSeedPtr, .localGet pkSeedPtr,
       .localGet d, u32 1, .i32Sub, u64 0, u32 0, .localGet hp, u32 ADDR_HT_ROOT,
       .call FN_XMSS_NODE,
       .localGet skOutPtr, .localGet skSeedPtr, .localGet n, .memoryCopy,
       .localGet skOutPtr, .localGet n, .i32Add, .localGet skPrfPtr, .localGet n, .memoryCopy,
       .localGet skOutPtr, .localGet n, u32 2, .i32Mul, .i32Add, .localGet pkSeedPtr, .localGet n, .memoryCopy,
       .localGet skOutPtr, .localGet n, u32 3, .i32Mul, .i32Add, u32 ADDR_HT_ROOT, .localGet n, .memoryCopy,
       .localGet pkOutPtr, .localGet pkSeedPtr, .localGet n, .memoryCopy,
       .localGet pkOutPtr, .localGet n, .i32Add, u32 ADDR_HT_ROOT, .localGet n, .memoryCopy] ++
      zeroScratchFull }

def fnSlhPrfmsgInit : Func :=
  let paramId := 0; let skPtr := 1; let addrndPtr := 2; let ctxPtr := 3; let ctxLen := 4; let useCtx := 5
  let pBase := 6; let n := 7; let fam := 8; let i := 9; let kb := 10; let bsize := 11
  { name := "slh_prfmsg_init",
    params := [.i32, .i32, .i32, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_FAMILY ++ [.localSet fam] ++
      [.localGet fam,
       .ifElse [
         .call FN_SHAKE256_STREAM_INIT,
         .localGet skPtr, .localGet n, .i32Add, .localGet n, .call FN_SHAKE256_STREAM_UPDATE,
         .localGet addrndPtr, .localGet n, .call FN_SHAKE256_STREAM_UPDATE,
         .localGet useCtx,
         .ifElse [
           u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
           u32 (ADDR_STR_TMP + 1), .localGet ctxLen, .i32Store8 0,
           u32 ADDR_STR_TMP, u32 2, .call FN_SHAKE256_STREAM_UPDATE,
           .localGet ctxPtr, .localGet ctxLen, .call FN_SHAKE256_STREAM_UPDATE
         ] []
       ] (
         [.localGet n, u32 16, .i32Eq,
          .ifElse [u32 64, .localSet bsize] [u32 128, .localSet bsize],
          u32 ADDR_STR_TMP, u32 0x36, .localGet bsize, .memoryFill,
          u32 ADDR_STR_HMAC_OPAD, u32 0x5C, .localGet bsize, .memoryFill] ++
         wasmFor i [.localGet n] [
           .localGet skPtr, .localGet n, .i32Add, .localGet i, .i32Add, .i32Load8U 0, .localSet kb,
           u32 ADDR_STR_TMP, .localGet i, .i32Add, .localGet kb, u32 0x36, .i32Xor, .i32Store8 0,
           u32 ADDR_STR_HMAC_OPAD, .localGet i, .i32Add, .localGet kb, u32 0x5C, .i32Xor, .i32Store8 0
         ] ++
         [.localGet n, u32 16, .i32Eq,
          .ifElse [
            .call FN_SHA256_STREAM_INIT,
            u32 ADDR_STR_TMP, u32 64, .call FN_SHA256_STREAM_UPDATE,
            .localGet addrndPtr, .localGet n, .call FN_SHA256_STREAM_UPDATE,
            .localGet useCtx,
            .ifElse [
              u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
              u32 (ADDR_STR_TMP + 1), .localGet ctxLen, .i32Store8 0,
              u32 ADDR_STR_TMP, u32 2, .call FN_SHA256_STREAM_UPDATE,
              .localGet ctxPtr, .localGet ctxLen, .call FN_SHA256_STREAM_UPDATE
            ] []
          ] [
            .call FN_SHA512_STREAM_INIT,
            u32 ADDR_STR_TMP, u32 128, .call FN_SHA512_STREAM_UPDATE,
            .localGet addrndPtr, .localGet n, .call FN_SHA512_STREAM_UPDATE,
            .localGet useCtx,
            .ifElse [
              u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
              u32 (ADDR_STR_TMP + 1), .localGet ctxLen, .i32Store8 0,
              u32 ADDR_STR_TMP, u32 2, .call FN_SHA512_STREAM_UPDATE,
              .localGet ctxPtr, .localGet ctxLen, .call FN_SHA512_STREAM_UPDATE
            ] []
          ]]
       )] }

def fnSlhStreamUpdate : Func :=
  let paramId := 0; let chunkPtr := 1; let chunkLen := 2
  let pBase := 3; let n := 4; let fam := 5
  { name := "slh_stream_update",
    params := [.i32, .i32, .i32], results := [], locals := [.i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_FAMILY ++ [.localSet fam] ++
      [.localGet fam,
       .ifElse [
         .localGet chunkPtr, .localGet chunkLen, .call FN_SHAKE256_STREAM_UPDATE
       ] [
         .localGet n, u32 16, .i32Eq,
         .ifElse [
           .localGet chunkPtr, .localGet chunkLen, .call FN_SHA256_STREAM_UPDATE
         ] [
           .localGet chunkPtr, .localGet chunkLen, .call FN_SHA512_STREAM_UPDATE
         ]
       ]] }

def fnSlhPrfmsgFinal : Func :=
  let paramId := 0
  let pBase := 1; let n := 2; let fam := 3
  { name := "slh_prfmsg_final",
    params := [.i32], results := [], locals := [.i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_FAMILY ++ [.localSet fam] ++
      [.localGet fam,
       .ifElse [
         u32 ADDR_SLH_R, .localGet n, .call FN_SHAKE256_STREAM_FINAL
       ] [
         .localGet n, u32 16, .i32Eq,
         .ifElse [
           u32 ADDR_STR_TMP, .call FN_SHA256_STREAM_FINAL,
           .call FN_SHA256_STREAM_INIT,
           u32 ADDR_STR_HMAC_OPAD, u32 64, .call FN_SHA256_STREAM_UPDATE,
           u32 ADDR_STR_TMP, u32 32, .call FN_SHA256_STREAM_UPDATE,
           u32 ADDR_HASH_OUT, .call FN_SHA256_STREAM_FINAL,
           u32 ADDR_SLH_R, u32 ADDR_HASH_OUT, u32 16, .memoryCopy
         ] [
           u32 ADDR_STR_TMP, .call FN_SHA512_STREAM_FINAL,
           .call FN_SHA512_STREAM_INIT,
           u32 ADDR_STR_HMAC_OPAD, u32 128, .call FN_SHA512_STREAM_UPDATE,
           u32 ADDR_STR_TMP, u32 64, .call FN_SHA512_STREAM_UPDATE,
           u32 ADDR_HASH_OUT, .call FN_SHA512_STREAM_FINAL,
           u32 ADDR_SLH_R, u32 ADDR_HASH_OUT, .localGet n, .memoryCopy
         ]
       ]] }

def fnSlhHmsgInit : Func :=
  let paramId := 0; let rPtr := 1; let pkPtr := 2; let ctxPtr := 3
  let ctxLen := 4; let useCtx := 5; let useSavedR := 6
  let pBase := 7; let n := 8; let fam := 9; let pkSeedPtr := 10; let pkRootPtr := 11
  { name := "slh_hmsg_init",
    params := [.i32, .i32, .i32, .i32, .i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_FAMILY ++ [.localSet fam] ++
      [.localGet useSavedR,
       .ifElse [
         .localGet pkPtr, .localGet n, u32 2, .i32Mul, .i32Add, .localSet pkSeedPtr,
         .localGet pkPtr, .localGet n, u32 3, .i32Mul, .i32Add, .localSet pkRootPtr
       ] [
         u32 ADDR_SLH_R, .localGet rPtr, .localGet n, .memoryCopy,
         .localGet pkPtr, .localSet pkSeedPtr,
         .localGet pkPtr, .localGet n, .i32Add, .localSet pkRootPtr
       ],
       u32 ADDR_STR_MGF_SEED, u32 ADDR_SLH_R, .localGet n, .memoryCopy,
       u32 ADDR_STR_MGF_SEED, .localGet n, .i32Add, .localGet pkSeedPtr, .localGet n, .memoryCopy,
       .localGet fam,
       .ifElse [
         .call FN_SHAKE256_STREAM_INIT,
         u32 ADDR_SLH_R, .localGet n, .call FN_SHAKE256_STREAM_UPDATE,
         .localGet pkSeedPtr, .localGet n, .call FN_SHAKE256_STREAM_UPDATE,
         .localGet pkRootPtr, .localGet n, .call FN_SHAKE256_STREAM_UPDATE,
         .localGet useCtx,
         .ifElse [
           u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
           u32 (ADDR_STR_TMP + 1), .localGet ctxLen, .i32Store8 0,
           u32 ADDR_STR_TMP, u32 2, .call FN_SHAKE256_STREAM_UPDATE,
           .localGet ctxPtr, .localGet ctxLen, .call FN_SHAKE256_STREAM_UPDATE
         ] []
       ] [
         .localGet n, u32 16, .i32Eq,
         .ifElse [
           .call FN_SHA256_STREAM_INIT,
           u32 ADDR_SLH_R, .localGet n, .call FN_SHA256_STREAM_UPDATE,
           .localGet pkSeedPtr, .localGet n, .call FN_SHA256_STREAM_UPDATE,
           .localGet pkRootPtr, .localGet n, .call FN_SHA256_STREAM_UPDATE,
           .localGet useCtx,
           .ifElse [
             u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
             u32 (ADDR_STR_TMP + 1), .localGet ctxLen, .i32Store8 0,
             u32 ADDR_STR_TMP, u32 2, .call FN_SHA256_STREAM_UPDATE,
             .localGet ctxPtr, .localGet ctxLen, .call FN_SHA256_STREAM_UPDATE
           ] []
         ] [
           .call FN_SHA512_STREAM_INIT,
           u32 ADDR_SLH_R, .localGet n, .call FN_SHA512_STREAM_UPDATE,
           .localGet pkSeedPtr, .localGet n, .call FN_SHA512_STREAM_UPDATE,
           .localGet pkRootPtr, .localGet n, .call FN_SHA512_STREAM_UPDATE,
           .localGet useCtx,
           .ifElse [
             u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
             u32 (ADDR_STR_TMP + 1), .localGet ctxLen, .i32Store8 0,
             u32 ADDR_STR_TMP, u32 2, .call FN_SHA512_STREAM_UPDATE,
             .localGet ctxPtr, .localGet ctxLen, .call FN_SHA512_STREAM_UPDATE
           ] []
         ]
       ]] }

def fnSlhHmsgFinal : Func :=
  let paramId := 0
  let pBase := 1; let n := 2; let fam := 3; let m := 4
  let c := 5; let blocks := 6; let ptr := 7; let rem := 8; let take := 9
  { name := "slh_hmsg_final",
    params := [.i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_FAMILY ++ [.localSet fam] ++
      loadParam32 pBase P_OFF_M ++ [.localSet m] ++
      [.localGet fam,
       .ifElse [
         u32 ADDR_SLH_DIGEST, .localGet m, .call FN_SHAKE256_STREAM_FINAL
       ] [
         .localGet n, u32 16, .i32Eq,
         .ifElse (
           [u32 (ADDR_STR_MGF_SEED + 32), .call FN_SHA256_STREAM_FINAL,
            .localGet m, u32 31, .i32Add, u32 32, .i32DivU, .localSet blocks,
            u32 (ADDR_STR_MGF_SEED + 64), .localSet ptr] ++
           wasmFor c [.localGet blocks] (
             storeBE32 ptr c ++
             [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, u32 68, u32 ADDR_HASH_OUT, .call FN_SHA256_CORE_INNER,
              .localGet m, .localGet c, u32 32, .i32Mul, .i32Sub, .localSet rem,
              .localGet rem, u32 32, .i32LtU,
              .ifElse [.localGet rem, .localSet take] [u32 32, .localSet take],
              u32 ADDR_SLH_DIGEST, .localGet c, u32 32, .i32Mul, .i32Add,
              u32 ADDR_HASH_OUT, .localGet take, .memoryCopy]
           )
         ) (
           [u32 ADDR_STR_MGF_SEED, .localGet n, u32 1, .i32Shl, .i32Add, .call FN_SHA512_STREAM_FINAL,
            .localGet m, u32 63, .i32Add, u32 64, .i32DivU, .localSet blocks,
            u32 ADDR_STR_MGF_SEED, .localGet n, u32 1, .i32Shl, .i32Add, u32 64, .i32Add, .localSet ptr] ++
           wasmFor c [.localGet blocks] (
             storeBE32 ptr c ++
             [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, .localGet n, u32 1, .i32Shl, u32 68, .i32Add,
              u32 ADDR_HASH_OUT, .call FN_SHA512_CORE_INNER,
              .localGet m, .localGet c, u32 64, .i32Mul, .i32Sub, .localSet rem,
              .localGet rem, u32 64, .i32LtU,
              .ifElse [.localGet rem, .localSet take] [u32 64, .localSet take],
              u32 ADDR_SLH_DIGEST, .localGet c, u32 64, .i32Mul, .i32Add,
              u32 ADDR_HASH_OUT, .localGet take, .memoryCopy]
           )
         )
       ]] }

def parseDigestIndices (pBase mdB treeB leafB i idxLeaf idxTree : Nat) : List Instr :=
  loadParam32 pBase P_OFF_MD_BYTES ++ [.localSet mdB] ++
  loadParam32 pBase P_OFF_TREE_BYTES ++ [.localSet treeB] ++
  loadParam32 pBase P_OFF_LEAF_BYTES ++ [.localSet leafB] ++
  [u64 0, .localSet idxTree] ++
  wasmFor i [.localGet treeB] [
    .localGet idxTree, u64 8, .i64Shl,
    u32 ADDR_SLH_DIGEST, .localGet mdB, .i32Add, .localGet i, .i32Add,
    .i32Load8U 0, .i64ExtendI32U, .i64Or, .localSet idxTree
  ] ++
  [.localGet idxTree] ++ loadParam64 pBase P_OFF_TREE_MASK ++ [.i64And, .localSet idxTree,
   u32 0, .localSet idxLeaf] ++
  wasmFor i [.localGet leafB] [
    .localGet idxLeaf, u32 8, .i32Shl,
    u32 ADDR_SLH_DIGEST, .localGet mdB, .i32Add, .localGet treeB, .i32Add, .localGet i, .i32Add,
    .i32Load8U 0, .i32Or, .localSet idxLeaf
  ] ++
  [.localGet idxLeaf] ++ loadParam32 pBase P_OFF_LEAF_MASK ++ [.i32And, .localSet idxLeaf]

def fnSlhSignFinish : Func :=
  let paramId := 0; let skPtr := 1; let sigOutPtr := 2
  let pBase := 3; let n := 4; let d := 5; let hp := 6; let mdB := 7
  let treeB := 8; let leafB := 9; let i := 10; let idxLeaf := 11
  let pkSeedPtr := 12; let forsSigB := 13; let xmssSigB := 14; let leafMask := 15
  let idxTree := 16
  { name := "slh_sign_finish",
    params := [.i32, .i32, .i32], results := [],
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_D ++ [.localSet d] ++
      loadParam32 pBase P_OFF_HP ++ [.localSet hp] ++
      loadParam32 pBase P_OFF_FORS_SIG_BYTES ++ [.localSet forsSigB] ++
      loadParam32 pBase P_OFF_XMSS_SIG_BYTES ++ [.localSet xmssSigB] ++
      loadParam32 pBase P_OFF_LEAF_MASK ++ [.localSet leafMask] ++
      [.localGet skPtr, .localGet n, u32 2, .i32Mul, .i32Add, .localSet pkSeedPtr] ++
      parseDigestIndices pBase mdB treeB leafB i idxLeaf idxTree ++
      [.localGet sigOutPtr, u32 ADDR_SLH_R, .localGet n, .memoryCopy,
       .localGet paramId, u32 ADDR_SLH_DIGEST, .localGet skPtr, .localGet pkSeedPtr,
       u32 0, .localGet idxTree, .localGet idxLeaf,
       .localGet sigOutPtr, .localGet n, .i32Add,
       .call FN_FORS_SIGN,
       .localGet paramId, .localGet sigOutPtr, .localGet n, .i32Add,
       u32 ADDR_SLH_DIGEST, .localGet pkSeedPtr,
       u32 0, .localGet idxTree, .localGet idxLeaf, u32 ADDR_HT_ROOT,
       .call FN_FORS_PK_FROM_SIG] ++
      wasmFor i [.localGet d] [
        .localGet paramId, u32 ADDR_HT_ROOT, .localGet skPtr, .localGet pkSeedPtr,
        .localGet i, .localGet idxTree, .localGet idxLeaf,
        .localGet sigOutPtr, .localGet n, .i32Add, .localGet forsSigB, .i32Add,
        .localGet i, .localGet xmssSigB, .i32Mul, .i32Add,
        u32 ADDR_HT_ROOT,
        .call FN_XMSS_SIGN_AND_ROOT,
        .localGet idxTree, .i32WrapI64, .localGet leafMask, .i32And, .localSet idxLeaf,
        .localGet idxTree, .localGet hp, .i64ExtendI32U, .i64ShrU, .localSet idxTree
      ] ++
      zeroScratchFull }

def fnSlhVerifyFinish : Func :=
  let paramId := 0; let sigPtr := 1; let pkPtr := 2
  let pBase := 3; let n := 4; let d := 5; let hp := 6; let mdB := 7
  let treeB := 8; let leafB := 9; let i := 10; let idxLeaf := 11
  let forsSigB := 12; let xmssSigB := 13; let leafMask := 14; let eq := 15
  let idxTree := 16
  { name := "slh_verify_finish",
    params := [.i32, .i32, .i32], results := [.i32],
    locals := [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i64],
    body :=
      setParamBase paramId pBase ++
      loadParam32 pBase P_OFF_N ++ [.localSet n] ++
      loadParam32 pBase P_OFF_D ++ [.localSet d] ++
      loadParam32 pBase P_OFF_HP ++ [.localSet hp] ++
      loadParam32 pBase P_OFF_FORS_SIG_BYTES ++ [.localSet forsSigB] ++
      loadParam32 pBase P_OFF_XMSS_SIG_BYTES ++ [.localSet xmssSigB] ++
      loadParam32 pBase P_OFF_LEAF_MASK ++ [.localSet leafMask] ++
      parseDigestIndices pBase mdB treeB leafB i idxLeaf idxTree ++
      [.localGet paramId, .localGet sigPtr, .localGet n, .i32Add,
       u32 ADDR_SLH_DIGEST, .localGet pkPtr,
       u32 0, .localGet idxTree, .localGet idxLeaf, u32 ADDR_HT_ROOT,
       .call FN_FORS_PK_FROM_SIG] ++
      wasmFor i [.localGet d] [
        .localGet paramId, .localGet idxLeaf,
        .localGet sigPtr, .localGet n, .i32Add, .localGet forsSigB, .i32Add,
        .localGet i, .localGet xmssSigB, .i32Mul, .i32Add,
        u32 ADDR_HT_ROOT, .localGet pkPtr,
        .localGet i, .localGet idxTree, u32 ADDR_HT_ROOT,
        .call FN_XMSS_PK_FROM_SIG,
        .localGet idxTree, .i32WrapI64, .localGet leafMask, .i32And, .localSet idxLeaf,
        .localGet idxTree, .localGet hp, .i64ExtendI32U, .i64ShrU, .localSet idxTree
      ] ++
      [u32 ADDR_HT_ROOT, .localGet n,
       .localGet pkPtr, .localGet n, .i32Add, .localGet n,
       .call FN_BYTES_EQUAL_CORE, .localSet eq] ++
      zeroScratchFull ++
      [.localGet eq] }

def fnSlhZeroScratch : Func :=
  { name := "slh_zero_scratch", params := [], results := [], locals := [],
    body := zeroScratchFull }

/-! ## Complete Module Definition -/

def slhDsaModule : Module := {
  minPages := 4,
  funcs := primitivesModule.funcs ++ [
    fnSha256StreamInit,
    fnSha256StreamUpdate,
    fnSha256StreamFinal,
    fnSha512StreamInit,
    fnSha512StreamUpdate,
    fnSha512StreamFinal,
    fnShake256StreamInit,
    fnShake256StreamUpdate,
    fnShake256StreamFinal,
    fnSlhHash,
    fnBase2b,
    fnWotsDigits,
    fnWotsPkGen,
    fnWotsSignAndPk,
    fnWotsPkFromSig,
    fnXmssNode,
    fnClimb,
    fnXmssSignAndRoot,
    fnXmssPkFromSig,
    fnForsNode,
    fnForsSign,
    fnForsPkFromSig,
    fnSlhKeygenInternal,
    fnSlhPrfmsgInit,
    fnSlhStreamUpdate,
    fnSlhPrfmsgFinal,
    fnSlhHmsgInit,
    fnSlhHmsgFinal,
    fnSlhSignFinish,
    fnSlhVerifyFinish,
    fnSlhZeroScratch
  ],
  exports := primitivesModule.exports ++ [
    { name := "slh_keygen_internal", funcIdx := FN_SLH_KEYGEN_INTERNAL },
    { name := "slh_prfmsg_init",     funcIdx := FN_SLH_PRFMSG_INIT },
    { name := "slh_stream_update",   funcIdx := FN_SLH_STREAM_UPDATE },
    { name := "slh_prfmsg_final",    funcIdx := FN_SLH_PRFMSG_FINAL },
    { name := "slh_hmsg_init",       funcIdx := FN_SLH_HMSG_INIT },
    { name := "slh_hmsg_final",      funcIdx := FN_SLH_HMSG_FINAL },
    { name := "slh_sign_finish",     funcIdx := FN_SLH_SIGN_FINISH },
    { name := "slh_verify_finish",   funcIdx := FN_SLH_VERIFY_FINISH },
    { name := "slh_zero_scratch",    funcIdx := FN_SLH_ZERO_SCRATCH }
  ],
  data := slhDataSegments
}

theorem slhDsaModule_extends_primitives :
    ∀ (idx : Nat) fn, primitivesModule.funcs[idx]? = some fn →
      slhDsaModule.funcs[idx]? = some fn := by
  intro idx fn h
  have hlt : idx < primitivesModule.funcs.length := by
    match Nat.lt_or_ge idx primitivesModule.funcs.length with
    | .inl hlt => exact hlt
    | .inr hge => rw [List.getElem?_eq_none hge] at h; cases h
  simp only [slhDsaModule]
  rw [List.getElem?_append_left hlt]
  exact h

theorem slhDsaModule_extends_exports :
    ∀ name idx, lookupExport primitivesModule name = some idx →
      lookupExport slhDsaModule name = some idx := by
  intro name idx h
  unfold lookupExport at h ⊢
  simp only [slhDsaModule, List.find?_append]
  cases hf : primitivesModule.exports.find? (fun e => e.name == name) with
  | none => rw [hf] at h; cases h
  | some e => rw [hf] at h; simpa using h

end Wasm.SlhDsaModule
