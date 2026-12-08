import Wasm.SlhRules

/-!
# Streaming SHA-512 Verification on `slhDsaModule` (`Wasm.ProofStreamSha512`)

Proves functional correctness, memory framing, and public constant-time leakage traces
for the three streaming SHA-512 functions in `Wasm.SlhDsaModule`:
- `FN_SHA512_STREAM_INIT` (`fnSha512StreamInit_verified`)
- `FN_SHA512_STREAM_UPDATE` (`fnSha512StreamUpdate_verified`)
- `FN_SHA512_STREAM_FINAL` (`fnSha512StreamFinal_verified`)
-/

namespace Wasm.ProofStreamSha512

open Wasm
open Wasm.Rules
open Wasm.ProofHelpers
open Wasm.PrimitivesModule
open Wasm.SlhDsaModule
open Wasm.SlhRules

/-! ## 1. Function Lookups & Pure Spec Helpers -/

private theorem fnSha512StreamInit_lookup :
    slhDsaModule.funcs[FN_SHA512_STREAM_INIT]? = some fnSha512StreamInit := rfl

private theorem fnSha512StreamUpdate_lookup :
    slhDsaModule.funcs[FN_SHA512_STREAM_UPDATE]? = some fnSha512StreamUpdate := rfl

private theorem fnSha512StreamFinal_lookup :
    slhDsaModule.funcs[FN_SHA512_STREAM_FINAL]? = some fnSha512StreamFinal := rfl

/-- Fold `SHA512.compress` over all complete 128-byte blocks of `acc`. -/
def sha512FoldBlocks (acc : Spec.Bytes) : List Spec.SHA512.Word :=
  (List.range (acc.length / 128)).foldl
    (fun st k => Spec.SHA512.compress st ((acc.drop (128 * k)).take 128))
    Spec.SHA512.H0

private theorem foldl_compress_len (f : Nat → Spec.Bytes) :
    ∀ (n : Nat) (st : List Spec.SHA512.Word), st.length = 8 →
      ((List.range n).foldl (fun s k => Spec.SHA512.compress s (f k)) st).length = 8
  | 0, _, h => h
  | n + 1, st, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [Spec.SHA512.compress]

theorem sha512FoldBlocks_len (acc : Spec.Bytes) :
    (sha512FoldBlocks acc).length = 8 :=
  foldl_compress_len _ _ _ (by decide)

theorem sha512FoldBlocks_nil : sha512FoldBlocks [] = Spec.SHA512.H0 := rfl

private theorem foldl_range_congr {α : Type} (f g : α → Nat → α) (n : Nat) (init : α)
    (h : ∀ s k, k < n → f s k = g s k) :
    (List.range n).foldl f init = (List.range n).foldl g init := by
  induction n generalizing init with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih init (fun s k hk => h s k (by omega)), h _ n (by omega)]

private theorem drop_take_append_left {α : Type} (a b : List α) (off len : Nat)
    (h : off + len ≤ a.length) :
    ((a ++ b).drop off).take len = (a.drop off).take len := by
  rw [List.drop_append, List.take_append_of_le_length]
  rw [List.length_drop]; omega

private theorem sha512FoldBlocks_snoc_lt (acc : Spec.Bytes) (b : BitVec 8)
    (hrem : acc.length % 128 + 1 < 128) :
    sha512FoldBlocks (acc ++ [b]) = sha512FoldBlocks acc := by
  unfold sha512FoldBlocks
  have hdiv : (acc ++ [b]).length / 128 = acc.length / 128 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hdiv]
  apply foldl_range_congr
  intro s k hk
  congr 1
  exact drop_take_append_left acc [b] (128 * k) 128 (by omega)

private theorem sha512FoldBlocks_snoc_eq (acc : Spec.Bytes) (b : BitVec 8)
    (hrem : acc.length % 128 + 1 = 128) :
    sha512FoldBlocks (acc ++ [b]) =
      Spec.SHA512.compress (sha512FoldBlocks acc) (acc.drop (acc.length / 128 * 128) ++ [b]) := by
  unfold sha512FoldBlocks
  have hdiv : (acc ++ [b]).length / 128 = acc.length / 128 + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hdiv, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hpref : (List.range (acc.length / 128)).foldl
      (fun st k => Spec.SHA512.compress st (((acc ++ [b]).drop (128 * k)).take 128)) Spec.SHA512.H0 =
      (List.range (acc.length / 128)).foldl
        (fun st k => Spec.SHA512.compress st ((acc.drop (128 * k)).take 128)) Spec.SHA512.H0 := by
    apply foldl_range_congr
    intro s k hk
    congr 1
    exact drop_take_append_left acc [b] (128 * k) 128 (by omega)
  rw [hpref]
  congr 1
  have hle : 128 * (acc.length / 128) ≤ acc.length := Nat.mul_div_le acc.length 128
  rw [List.drop_append_of_le_length hle]
  have hlen : (acc.drop (128 * (acc.length / 128)) ++ [b]).length = 128 := by
    simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil]; omega
  rw [List.take_of_length_le (by omega), Nat.mul_comm]

private theorem toByte16_eq_zeros_append_toByte8 {n : Nat} (hn : n < 2 ^ 64) :
    Spec.toByte n 16 = List.replicate 8 0#8 ++ Spec.toByte n 8 := by
  apply List.ext_getElem
  · simp [Spec.toByte]
  · intro i h1 _
    simp only [Spec.toByte, List.length_map, List.length_range] at h1
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (by simp [h8])]
      simp only [Spec.toByte, List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hpow : 2 ^ 64 ≤ 2 ^ (8 * (16 - 1 - i)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [Spec.toByte, List.getElem_map, List.getElem_range, List.length_replicate]
      congr 1; congr 1; congr 1; omega

private theorem replicate_append_replicate {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, Nat.succ_add, ih]

private theorem sha512_stream_final_lt (acc : Spec.Bytes)
    (hlen : acc.length < 2 ^ 58) (hrem : acc.length % 128 < 112) :
    let rem := acc.length % 128
    let blk := acc.drop (acc.length / 128 * 128) ++ [0x80#8] ++
      List.replicate (119 - rem) 0#8 ++ Spec.toByte (8 * acc.length) 8
    Spec.sha512 acc =
      (Spec.SHA512.compress (sha512FoldBlocks acc) blk).flatMap (fun w => Spec.toByte w.toNat 8) := by
  intro rem blk
  let q := acc.length / 128
  have hle : 128 * q ≤ acc.length := Nat.mul_div_le acc.length 128
  have htot : 8 * acc.length < 2 ^ 64 := by omega
  have hpad : Spec.SHA512.pad acc = acc.take (128 * q) ++ blk := by
    unfold Spec.SHA512.pad
    rw [toByte16_eq_zeros_append_toByte8 htot]
    have hz : (239 - acc.length % 128) % 128 + 8 = 119 - rem := by simp only [rem]; omega
    have hrep : List.replicate ((239 - acc.length % 128) % 128) 0#8 ++ List.replicate 8 0#8 =
        List.replicate (119 - rem) 0#8 := by rw [replicate_append_replicate, hz]
    simp only [blk, q, Nat.mul_comm 128 (acc.length / 128), List.append_assoc]
    rw [← List.append_assoc (List.replicate ((239 - acc.length % 128) % 128) 0#8), hrep,
        ← List.append_assoc (acc.take (acc.length / 128 * 128)), List.take_append_drop]
  have hblkLen : blk.length = 128 := by
    simp only [blk, List.length_append, List.length_drop, List.length_cons, List.length_nil,
      List.length_replicate, Spec.toByte, List.length_map, List.length_range, rem]; omega
  have htakeLen : (acc.take (128 * q)).length = 128 * q := by
    rw [List.length_take, Nat.min_eq_left hle]
  have hdiv : (Spec.SHA512.pad acc).length / 128 = q + 1 := by
    rw [hpad, List.length_append, htakeLen, hblkLen]; omega
  unfold Spec.SHA512.sha512
  dsimp only
  rw [hdiv, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hpref : (List.range q).foldl
      (fun st k => Spec.SHA512.compress st (Spec.SHA512.blockAt (Spec.SHA512.pad acc) k))
      Spec.SHA512.H0 = sha512FoldBlocks acc := by
    unfold sha512FoldBlocks
    apply foldl_range_congr
    intro s k hk
    congr 1
    unfold Spec.SHA512.blockAt
    rw [hpad, drop_take_append_left _ _ _ _ (by rw [htakeLen]; omega)]
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hlast : Spec.SHA512.blockAt (Spec.SHA512.pad acc) q = blk := by
    unfold Spec.SHA512.blockAt
    rw [hpad, List.drop_append, htakeLen, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by omega)]
  rw [hpref, hlast]

private theorem sha512_stream_final_ge (acc : Spec.Bytes)
    (hlen : acc.length < 2 ^ 58) (hrem : 112 ≤ acc.length % 128) :
    let rem := acc.length % 128
    let blk1 := acc.drop (acc.length / 128 * 128) ++ [0x80#8] ++ List.replicate (127 - rem) 0#8
    let blk2 := List.replicate 120 0#8 ++ Spec.toByte (8 * acc.length) 8
    Spec.sha512 acc =
      (Spec.SHA512.compress (Spec.SHA512.compress (sha512FoldBlocks acc) blk1) blk2).flatMap
        (fun w => Spec.toByte w.toNat 8) := by
  intro rem blk1 blk2
  let q := acc.length / 128
  have hlt128 : rem < 128 := Nat.mod_lt _ (by decide)
  have hle : 128 * q ≤ acc.length := Nat.mul_div_le acc.length 128
  have htot : 8 * acc.length < 2 ^ 64 := by omega
  have hpad : Spec.SHA512.pad acc = acc.take (128 * q) ++ blk1 ++ blk2 := by
    unfold Spec.SHA512.pad
    rw [toByte16_eq_zeros_append_toByte8 htot]
    have hz : (239 - acc.length % 128) % 128 + 8 = (127 - rem) + 120 := by
      simp only [rem]; omega
    have hrep : List.replicate ((239 - acc.length % 128) % 128) 0#8 ++ List.replicate 8 0#8 =
        List.replicate (127 - rem) 0#8 ++ List.replicate 120 0#8 := by
      rw [replicate_append_replicate, hz, ← replicate_append_replicate]
    simp only [blk1, blk2, q, Nat.mul_comm 128 (acc.length / 128), List.append_assoc]
    rw [← List.append_assoc (List.replicate ((239 - acc.length % 128) % 128) 0#8), hrep,
        ← List.append_assoc (acc.take (acc.length / 128 * 128)), List.take_append_drop,
        List.append_assoc]
  have hblk1Len : blk1.length = 128 := by
    simp only [blk1, List.length_append, List.length_drop, List.length_cons, List.length_nil,
      List.length_replicate, rem]; omega
  have hblk2Len : blk2.length = 128 := by
    simp only [blk2, List.length_append, List.length_replicate, Spec.toByte, List.length_map,
      List.length_range]
  have htakeLen : (acc.take (128 * q)).length = 128 * q := by
    rw [List.length_take, Nat.min_eq_left hle]
  have hdiv : (Spec.SHA512.pad acc).length / 128 = q + 2 := by
    rw [hpad, List.length_append, List.length_append, htakeLen, hblk1Len, hblk2Len]; omega
  unfold Spec.SHA512.sha512
  dsimp only
  rw [hdiv, List.range_succ, List.range_succ, List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have hpref : (List.range q).foldl
      (fun st k => Spec.SHA512.compress st (Spec.SHA512.blockAt (Spec.SHA512.pad acc) k))
      Spec.SHA512.H0 = sha512FoldBlocks acc := by
    unfold sha512FoldBlocks
    apply foldl_range_congr
    intro s k hk
    congr 1
    unfold Spec.SHA512.blockAt
    rw [hpad, List.append_assoc, drop_take_append_left _ _ _ _ (by rw [htakeLen]; omega)]
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hb1 : Spec.SHA512.blockAt (Spec.SHA512.pad acc) q = blk1 := by
    unfold Spec.SHA512.blockAt
    rw [hpad, List.append_assoc, List.drop_append, htakeLen, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hb2 : Spec.SHA512.blockAt (Spec.SHA512.pad acc) (q + 1) = blk2 := by
    unfold Spec.SHA512.blockAt
    have hlen12 : (acc.take (128 * q) ++ blk1).length = 128 * (q + 1) := by
      rw [List.length_append, htakeLen, hblk1Len]; omega
    rw [hpad, ← hlen12, List.drop_left, List.take_of_length_le (by omega)]
  rw [hpref, hb1, hb2]

/-! ## 2. Memory & BitVec Helpers -/

private theorem memLoad64LE_of_readBytes_eq {m1 m2 : Mem} {dst src off : Nat}
    (h1 : src + 64 ≤ m1.size) (h2 : dst + 64 ≤ m2.size)
    (heq : readBytes m2 dst 64 = readBytes m1 src 64)
    (hoff : off + 8 ≤ 64) :
    memLoad64LE m2 (dst + off) = memLoad64LE m1 (src + off) := by
  have hbyte : ∀ k (hk : k < 8), m2[dst + off + k]'(by omega) = m1[src + off + k]'(by omega) := by
    intro k hk
    have hget := congrArg (fun l => l[off + k]?) heq
    have hlt64 : off + k < 64 := by omega
    have hd : dst + (off + k) < m2.size := by omega
    have hs : src + (off + k) < m1.size := by omega
    simp only [readBytes, List.getElem?_map, List.getElem?_range hlt64, Option.map_some, hd, hs,
      ↓reduceDIte, Option.some.injEq] at hget
    simpa [Nat.add_assoc] using hget
  unfold memLoad64LE
  have hsz2 : dst + off + 8 ≤ m2.size := by omega
  have hsz1 : src + off + 8 ≤ m1.size := by omega
  simp only [hsz2, hsz1, ↓reduceDIte]
  have e0 := hbyte 0 (by omega)
  have e1 := hbyte 1 (by omega)
  have e2 := hbyte 2 (by omega)
  have e3 := hbyte 3 (by omega)
  have e4 := hbyte 4 (by omega)
  have e5 := hbyte 5 (by omega)
  have e6 := hbyte 6 (by omega)
  have e7 := hbyte 7 (by omega)
  simp only [Nat.add_zero] at e0
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem readBytes_concat {m : Mem} {ptr n1 n2 : Nat} :
    readBytes m ptr (n1 + n2) = readBytes m ptr n1 ++ readBytes m (ptr + n1) n2 := by
  apply List.ext_getElem
  · simp [readBytes]
  · intro i h1 _
    simp only [readBytes, List.length_map, List.length_range] at h1
    by_cases hi : i < n1
    · rw [List.getElem_append_left (by simp [readBytes, hi])]
      simp [readBytes]
    · rw [List.getElem_append_right (by simp [readBytes]; omega)]
      simp only [readBytes, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      have hidx : ptr + n1 + (i - n1) = ptr + i := by omega
      simp [hidx]

private theorem readBytes_one_of_memLoad8 {m : Mem} {addr : Nat} {b : BitVec 8}
    (h : memLoad8 m addr = .ok b) :
    readBytes m addr 1 = [b] := by
  have h1 := readBytes_eq_of_memLoad8 (m := m) (src := addr) (bs := [b])
    (fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using h)
  simpa using h1

private theorem flatMap_take_succ {α β : Type} (f : α → List β) (l : List α) (k : Nat)
    (hk : k < l.length) :
    (l.take (k + 1)).flatMap f = (l.take k).flatMap f ++ f l[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]

private theorem bv32_zext64_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

private theorem bv64_shl3_ofNat (n : Nat) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

private theorem bv8_zext32_trunc8 (b : BitVec 8) :
    (b.zeroExtend 32).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem memEqOutside2_of_left_right {m1 m2 m3 : Mem} {lo1 hi1 lo2 hi2 : Nat}
    (h1 : MemEqOutside m1 m2 lo1 hi1) (h2 : MemEqOutside m2 m3 lo2 hi2) :
    MemEqOutside2 m1 m3 lo1 hi1 lo2 hi2 :=
  memEqOutside2_trans (memEqOutside_to_2_left h1) (memEqOutside_to_2_right h2)

/-! ## 3. Streaming SHA-512 State Predicate -/

/-- Invariant of the streaming SHA-512 state in `slhDsaModule` linear memory after absorbing `acc`. -/
def Sha512StreamState (m : Mem) (acc : Spec.Bytes) : Prop :=
  262144 ≤ m.size ∧
  SlhConstantsOK m ∧
  acc.length < 2 ^ 58 ∧
  (∀ i < 8, memLoad64LE m (ADDR_STR_SHA512_H + 8 * i) = .ok (sha512FoldBlocks acc)[i]!) ∧
  readBytes m ADDR_STR_SHA512_BUF (acc.length % 128) = acc.drop (acc.length / 128 * 128) ∧
  memLoad32LE m ADDR_STR_SHA512_BLEN = .ok (BitVec.ofNat 32 (acc.length % 128)) ∧
  memLoad64LE m ADDR_STR_SHA512_TLEN = .ok (BitVec.ofNat 64 acc.length)

theorem Sha512StreamState.frame {m m' : Mem} {acc : Spec.Bytes} {lo hi : Nat}
    (hst : Sha512StreamState m acc) (hfr : MemEqOutside m m' lo hi)
    (hlo : FULL_SCRATCH_BASE ≤ lo)
    (hdisj : hi ≤ 16512 ∨ 16720 ≤ lo) :
    Sha512StreamState m' acc := by
  rcases hst with ⟨hsz, hc, hlen, hH, hbuf, hblen, htlen⟩
  have hszeq := hfr.size_eq
  refine ⟨by omega, hc.preserve hfr hlo, hlen, ?_, ?_, ?_, ?_⟩
  · intro i hi8
    rw [memLoad64LE_frame hfr (by simp [ADDR_STR_SHA512_H]; rcases hdisj with h | h <;> omega)]
    exact hH i hi8
  · rw [readBytes_frame hfr (by
      have hmod : acc.length % 128 < 128 := Nat.mod_lt _ (by decide)
      simp [ADDR_STR_SHA512_BUF]; rcases hdisj with h | h <;> omega)]
    exact hbuf
  · rw [memLoad32LE_frame hfr (by simp [ADDR_STR_SHA512_BLEN]; rcases hdisj with h | h <;> omega)]
    exact hblen
  · rw [memLoad64LE_frame hfr (by simp [ADDR_STR_SHA512_TLEN]; rcases hdisj with h | h <;> omega)]
    exact htlen

/-! ## 4. Public Leakage Traces -/

def sha512StreamInitTrace : List WasmLeak :=
  [.copy ADDR_STR_SHA512_H ADDR_H512 64,
   .store ADDR_STR_SHA512_BLEN 4,
   .store ADDR_STR_SHA512_TLEN 8]

def sha512StreamUpdateIterTrace (blen0 ptr k : Nat) : List WasmLeak :=
  let cur := (blen0 + k) % 128
  [.load (ptr + k) 1, .store (ADDR_STR_SHA512_BUF + cur) 1] ++
  if cur + 1 = 128 then
    [.br true, .copy ADDR_ST512 ADDR_STR_SHA512_H 64] ++
    ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF ++
    [.copy ADDR_STR_SHA512_H ADDR_ST512 64]
  else
    [.br false]

def sha512StreamUpdateTrace (blen0 ptr len : Nat) : List WasmLeak :=
  [.load ADDR_STR_SHA512_TLEN 8, .store ADDR_STR_SHA512_TLEN 8, .load ADDR_STR_SHA512_BLEN 4] ++
  wasmForTrace len (sha512StreamUpdateIterTrace blen0 ptr) ++
  [.store ADDR_STR_SHA512_BLEN 4]

def sha512StreamFinalTrace (rem outPtr : Nat) : List WasmLeak :=
  [.load ADDR_STR_SHA512_BLEN 4,
   .load ADDR_STR_SHA512_TLEN 8,
   .copy ADDR_ST512 ADDR_STR_SHA512_H 64,
   .store (ADDR_STR_SHA512_BUF + rem) 1] ++
  (if rem + 1 > 112 then
    [.br true, .fill (ADDR_STR_SHA512_BUF + (rem + 1)) (128 - (rem + 1))] ++
    ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF ++
    [.fill ADDR_STR_SHA512_BUF 120]
  else
    [.br false, .fill (ADDR_STR_SHA512_BUF + (rem + 1)) (120 - (rem + 1))]) ++
  ProofSha512.storeBE64Trace (ADDR_STR_SHA512_BUF + 120) ++
  ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF ++
  wasmForTrace 8 (fun k =>
    .load (ADDR_ST512 + 8 * k) 8 :: ProofSha512.storeBE64Trace (outPtr + 8 * k))

/-! ## 5. Verification of `fnSha512StreamInit` -/

theorem fnSha512StreamInit_verified (mem : Mem)
    (hsz : 262144 ≤ mem.size)
    (hconst : SlhConstantsOK mem) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := stk, locals := locs, mem := mem }
        [.call FN_SHA512_STREAM_INIT] .normal { stack := stk, locals := locs, mem := mem' }
        sha512StreamInitTrace) ∧
      Sha512StreamState mem' [] ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' 16512 16720 := by
  obtain ⟨m1, hcp1, hsz1, hfr1, hrb1⟩ := memCopy_ok (m := mem)
    (dst := ADDR_STR_SHA512_H) (src := ADDR_H512) (len := 64)
    (by simp [ADDR_H512]; omega) (by simp [ADDR_STR_SHA512_H]; omega)
  obtain ⟨m2, hst2, hsz2, hfr2, hld2⟩ := memStore32LE_ok (m := m1)
    (addr := ADDR_STR_SHA512_BLEN) (v := 0#32) (by simp [ADDR_STR_SHA512_BLEN]; omega)
  obtain ⟨m3, hst3, hsz3, hfr3, hld3⟩ := memStore64LE_ok (m := m2)
    (addr := ADDR_STR_SHA512_TLEN) (v := 0#64) (by simp [ADDR_STR_SHA512_TLEN]; omega)
  have hfrAll : MemEqOutside mem m3 16512 16720 :=
    memEqOutside_trans (memEqOutside_mono (by simp [ADDR_STR_SHA512_H]) (by simp [ADDR_STR_SHA512_H]) hfr1) <|
    memEqOutside_trans (memEqOutside_mono (by simp [ADDR_STR_SHA512_BLEN]) (by simp [ADDR_STR_SHA512_BLEN]) hfr2)
      (memEqOutside_mono (by simp [ADDR_STR_SHA512_TLEN]) (by simp [ADDR_STR_SHA512_TLEN]) hfr3)
  have hbody : Steps slhDsaModule { stack := [], locals := #[], mem := mem }
      fnSha512StreamInit.body .normal { stack := [], locals := #[], mem := m3 }
      sha512StreamInitTrace := by
    unfold fnSha512StreamInit sha512StreamInitTrace
    dsimp only
    apply step_u32; apply step_u32; apply step_u32
    have hcp1' : memCopy mem (BitVec.ofNat 32 ADDR_STR_SHA512_H).toNat
        (BitVec.ofNat 32 ADDR_H512).toNat (BitVec.ofNat 32 64).toNat = .ok m1 := by
      simpa [ADDR_STR_SHA512_H, ADDR_H512] using hcp1
    apply step_memoryCopy hcp1'
    apply step_u32; apply step_u32
    apply step_i32Store0 (by simp [ADDR_STR_SHA512_BLEN]) hst2
    apply step_u32; apply step_u64
    apply step_i64Store0 (by simp [ADDR_STR_SHA512_TLEN]) hst3
    exact steps_nil _ _
  have hH3 : ∀ i < 8, memLoad64LE m3 (ADDR_STR_SHA512_H + 8 * i) = .ok (sha512FoldBlocks [])[i]! := by
    intro i hi
    rw [memLoad64LE_frame hfr3 (Or.inl (by simp [ADDR_STR_SHA512_H, ADDR_STR_SHA512_TLEN]; omega)),
        memLoad64LE_frame hfr2 (Or.inl (by simp [ADDR_STR_SHA512_H, ADDR_STR_SHA512_BLEN]; omega)),
        memLoad64LE_of_readBytes_eq (by simp [ADDR_H512]; omega) (by simp [ADDR_STR_SHA512_H]; omega) hrb1 (by omega)]
    exact hconst.1.2.2.2.1 i hi
  have hblen3 : memLoad32LE m3 ADDR_STR_SHA512_BLEN = .ok (BitVec.ofNat 32 0) := by
    rw [memLoad32LE_frame hfr3 (Or.inl (by simp [ADDR_STR_SHA512_BLEN, ADDR_STR_SHA512_TLEN]))]
    exact hld2
  have hstate : Sha512StreamState m3 [] :=
    ⟨by omega, hconst.preserve hfrAll (by simp [FULL_SCRATCH_BASE]), by decide,
     hH3, by simp [readBytes], hblen3, hld3⟩
  refine ⟨m3, fun stk locs => ?_, hstate, by omega, hfrAll⟩
  have hcall := steps_call_void (mod := slhDsaModule) (fIdx := FN_SHA512_STREAM_INIT)
    (fn := fnSha512StreamInit) (args := []) (stk := stk) (locs := locs) (mem := mem)
    (calleeSt := { stack := [], locals := #[], mem := m3 })
    fnSha512StreamInit_lookup rfl rfl rfl (Or.inl rfl) hbody
  simpa using hcall

/-! ## 6. Verification of `fnSha512StreamUpdate` -/

theorem fnSha512StreamUpdate_verified (ptr len : Nat)
    (hptr32 : ptr + len < 2 ^ 32)
    (hdisj : ptr + len ≤ 4096 ∨ 16720 ≤ ptr)
    (mem : Mem) (acc chunk : Spec.Bytes)
    (hptrSz : ptr + len ≤ mem.size)
    (htot : acc.length + len < 2 ^ 58)
    (hchunk : readBytes mem ptr len = chunk)
    (hst : Sha512StreamState mem acc) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 len) :: .i32 (BitVec.ofNat 32 ptr) :: stk,
          locals := locs, mem := mem }
        [.call FN_SHA512_STREAM_UPDATE] .normal { stack := stk, locals := locs, mem := mem' }
        (sha512StreamUpdateTrace (acc.length % 128) ptr len)) ∧
      Sha512StreamState mem' (acc ++ chunk) ∧
      mem'.size = mem.size ∧
      MemEqOutside2 mem mem' 4096 16384 16512 16720 := by
  rcases hst with ⟨hsz, hconst, _, hH0, hbuf0, hblen0, htlen0⟩
  have hchunkLen : chunk.length = len := by
    rw [← hchunk]; simp [readBytes]
  let blen0 := acc.length % 128
  let initLocs : Array Val := #[.i32 (BitVec.ofNat 32 ptr), .i32 (BitVec.ofNat 32 len), .i32 0#32, .i32 0#32]
  -- Step 1: Update TLEN and load BLEN into local 3
  obtain ⟨m1, hstTlen, hsz1, hfr1, hldTlen1⟩ := memStore64LE_ok (m := mem)
    (addr := ADDR_STR_SHA512_TLEN) (v := BitVec.ofNat 64 (acc.length + len))
    (by simp [ADDR_STR_SHA512_TLEN]; omega)
  have hblen1 : memLoad32LE m1 ADDR_STR_SHA512_BLEN = .ok (BitVec.ofNat 32 blen0) := by
    rw [memLoad32LE_frame hfr1 (Or.inl (by simp [ADDR_STR_SHA512_BLEN, ADDR_STR_SHA512_TLEN]))]
    exact hblen0
  let locs1 : Array Val := initLocs.set! 3 (.i32 (BitVec.ofNat 32 blen0))
  have hstep1 : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem }
      [u32 ADDR_STR_SHA512_TLEN,
       u32 ADDR_STR_SHA512_TLEN, .i64Load 0,
       .localGet 1, .i64ExtendI32U, .i64Add, .i64Store 0,
       u32 ADDR_STR_SHA512_BLEN, .i32Load 0, .localSet 3]
      .normal { stack := [], locals := locs1, mem := m1 }
      [.load ADDR_STR_SHA512_TLEN 8, .store ADDR_STR_SHA512_TLEN 8, .load ADDR_STR_SHA512_BLEN 4] := by
    apply step_u32; apply step_u32
    apply step_i64Load0 (by simp [ADDR_STR_SHA512_TLEN]) htlen0
    apply step_localGet (by rfl)
    apply step_i64ExtendI32U
    rw [bv32_zext64_ofNat (by omega)]
    apply step_i64Add
    rw [bv64_add_ofNat]
    apply step_i64Store0 (by simp [ADDR_STR_SHA512_TLEN]) hstTlen
    apply step_u32
    apply step_i32Load0 (by simp [ADDR_STR_SHA512_BLEN]) hblen1
    apply step_localSet (by simp [initLocs])
    exact steps_nil _ _
  -- Step 2: Byte-by-byte absorption loop
  let Inv : Nat → Array Val → Mem → Prop := fun k locs m =>
    let accK := acc ++ chunk.take k
    locs.size = 4 ∧
    locs[0]? = some (.i32 (BitVec.ofNat 32 ptr)) ∧
    locs[1]? = some (.i32 (BitVec.ofNat 32 len)) ∧
    locs[3]? = some (.i32 (BitVec.ofNat 32 (accK.length % 128))) ∧
    m.size = mem.size ∧
    MemEqOutside2 m1 m 4096 16384 16512 16704 ∧
    (∀ i < 8, memLoad64LE m (ADDR_STR_SHA512_H + 8 * i) = .ok (sha512FoldBlocks accK)[i]!) ∧
    readBytes m ADDR_STR_SHA512_BUF (accK.length % 128) = accK.drop (accK.length / 128 * 128)
  have hinv0 : Inv 0 (locs1.set! 2 (.i32 0#32)) m1 := by
    refine ⟨by simp [locs1, initLocs],
      by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; rfl,
      by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; rfl,
      by rw [getElem?_set!_ne (by decide)]; simp [locs1, initLocs, blen0],
      hsz1, memEqOutside2_refl _ _ _ _ _, ?_, ?_⟩
    · intro i hi
      simp only [List.take_zero, List.append_nil]
      rw [memLoad64LE_frame hfr1 (Or.inl (by simp [ADDR_STR_SHA512_H, ADDR_STR_SHA512_TLEN]; omega))]
      exact hH0 i hi
    · simp only [List.take_zero, List.append_nil]
      rw [readBytes_frame hfr1 (Or.inl (by
        have hmod : acc.length % 128 < 128 := Nat.mod_lt _ (by decide)
        simp [ADDR_STR_SHA512_BUF, ADDR_STR_SHA512_TLEN]; omega))]
      exact hbuf0
  obtain ⟨locs2, m2, hloop, hlsz2, _, hinv2⟩ := steps_wasmFor_explicit
    (mod := slhDsaModule) (idx := 2) (bound := [.localGet 1])
    (body := [
      u32 ADDR_STR_SHA512_BUF, .localGet 3, .i32Add,
      .localGet 0, .localGet 2, .i32Add, .i32Load8U 0, .i32Store8 0,
      .localGet 3, u32 1, .i32Add, .localTee 3,
      u32 128, .i32Eq,
      .ifElse [
        u32 ADDR_ST512, u32 ADDR_STR_SHA512_H, u32 64, .memoryCopy,
        u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS,
        u32 ADDR_STR_SHA512_H, u32 ADDR_ST512, u32 64, .memoryCopy,
        u32 0, .localSet 3
      ] []])
    (n := len) (nLocals := 4) (stk := []) (locs := locs1) (mem := m1)
    (by omega) (by decide)
    (sha512StreamUpdateIterTrace blen0 ptr) Inv
    (fun k _ locs m hP _ => by
      exact step_localGet hP.2.2.1 (steps_nil _ _))
    (fun k hk locs m hP hlsz hli => by
      rcases hP with ⟨_, hg0, hg1, hg3, hmsz, hfrM, hHm, hbufM⟩
      let accK := acc ++ chunk.take k
      let b : BitVec 8 := chunk[k]'(by omega)
      have haccK_len : accK.length = acc.length + k := by
        simp [accK, List.length_take, hchunkLen, Nat.min_eq_left (by omega : k ≤ len)]
      have hcur_eq : accK.length % 128 = (blen0 + k) % 128 := by
        rw [haccK_len]; simp only [blen0]; omega
      let cur := (blen0 + k) % 128
      have hcur_lt : cur < 128 := Nat.mod_lt _ (by decide)
      have hg3' : locs[3]? = some (.i32 (BitVec.ofNat 32 cur)) := by
        dsimp only [cur]; rw [← hcur_eq]; exact hg3
      have haccK1 : acc ++ chunk.take (k + 1) = accK ++ [b] := by
        simp only [accK, List.take_succ_eq_append_getElem (by omega : k < chunk.length), b, List.append_assoc]
      have haccK1_len : (accK ++ [b]).length = accK.length + 1 := by simp
      -- Load chunk[k] from ptr + k
      have hchunk_m : readBytes m ptr len = chunk := by
        have h1 : readBytes m ptr len = readBytes m1 ptr len :=
          readBytes_frame2 hfrM
            (by rcases hdisj with h | h <;> omega)
            (by rcases hdisj with h | h <;> omega)
        have h2 : readBytes m1 ptr len = readBytes mem ptr len :=
          readBytes_frame hfr1 (by simp [ADDR_STR_SHA512_TLEN]; rcases hdisj with h | h <;> omega)
        rw [h1, h2, hchunk]
      have hld_b : memLoad8 m (ptr + k) = .ok b := by
        have := memLoad8_of_readBytes (m := m) (src := ptr) (bs := chunk)
          (by omega) (by simpa [hchunkLen] using hchunk_m) (i := k) (by omega)
        exact this
      -- Store b at ADDR_STR_SHA512_BUF + cur
      obtain ⟨mA, hstA, hszA, hfrA, hldA⟩ := memStore8_ok (m := m)
        (addr := ADDR_STR_SHA512_BUF + cur) (b := b)
        (by simp [ADDR_STR_SHA512_BUF]; omega)
      have hfrM_A : MemEqOutside2 m1 mA 4096 16384 16512 16704 :=
        memEqOutside2_trans hfrM
          (memEqOutside_to_2_right (memEqOutside_mono (by simp [ADDR_STR_SHA512_BUF]; omega)
            (by simp [ADDR_STR_SHA512_BUF]; omega) hfrA))
      have hrbA : readBytes mA ADDR_STR_SHA512_BUF (cur + 1) =
          accK.drop (accK.length / 128 * 128) ++ [b] := by
        rw [readBytes_concat,
            readBytes_frame hfrA (Or.inl (Nat.le_refl _)),
            show readBytes m ADDR_STR_SHA512_BUF cur = accK.drop (accK.length / 128 * 128) by
              dsimp only [cur]; rw [← hcur_eq]; exact hbufM,
            readBytes_one_of_memLoad8 hldA]
      have hHA : ∀ i < 8, memLoad64LE mA (ADDR_STR_SHA512_H + 8 * i) = .ok (sha512FoldBlocks accK)[i]! := by
        intro i hi
        rw [memLoad64LE_frame hfrA (Or.inl (by simp [ADDR_STR_SHA512_H, ADDR_STR_SHA512_BUF]; omega))]
        exact hHm i hi
      let locsA := locs.set! 3 (.i32 (BitVec.ofNat 32 (cur + 1)))
      have hpre : Steps slhDsaModule { stack := [], locals := locs, mem := m }
          [u32 ADDR_STR_SHA512_BUF, .localGet 3, .i32Add,
           .localGet 0, .localGet 2, .i32Add, .i32Load8U 0, .i32Store8 0,
           .localGet 3, u32 1, .i32Add, .localTee 3,
           u32 128, .i32Eq]
          .normal
          { stack := .i32 (if BitVec.ofNat 32 (cur + 1) == BitVec.ofNat 32 128 then 1#32 else 0#32) :: [],
            locals := locsA, mem := mA }
          [.load (ptr + k) 1, .store (ADDR_STR_SHA512_BUF + cur) 1] := by
        apply steps_addrAddConst hg3'
        apply steps_addrAddLoc hg0 hli
        apply step_i32Load8U0 (by omega) hld_b
        apply step_i32Store80 (by simp [ADDR_STR_SHA512_BUF]; omega)
          (by rw [bv8_zext32_trunc8]; exact hstA)
        apply step_localGet hg3'
        apply step_u32
        apply step_i32Add
        rw [bv32_add]
        apply step_localTee (by omega)
        apply step_u32
        apply step_i32Eq
        exact steps_nil _ _
      by_cases hfull : cur + 1 = 128
      · -- True branch: compress full 128-byte block
        have hbeq : (BitVec.ofNat 32 (cur + 1) == BitVec.ofNat 32 128) = true := by
          simp [hfull]
        -- Copy H -> ST512
        obtain ⟨mB, hcpB, hszB, hfrB, hrbB⟩ := memCopy_ok (m := mA)
          (dst := ADDR_ST512) (src := ADDR_STR_SHA512_H) (len := 64)
          (by simp [ADDR_STR_SHA512_H]; omega) (by simp [ADDR_ST512]; omega)
        have hfrM_B : MemEqOutside2 m1 mB 4096 16384 16512 16704 :=
          memEqOutside2_trans hfrM_A
            (memEqOutside_to_2_left (memEqOutside_mono (by simp [ADDR_ST512]) (by simp [ADDR_ST512]) hfrB))
        have hconstB : ConstantsOK mB := by
          have hfr0B : MemEqOutside2 mem mB 4096 16384 16512 16720 :=
            memEqOutside2_trans (memEqOutside_to_2_right (memEqOutside_mono
              (by simp [ADDR_STR_SHA512_TLEN]) (by simp [ADDR_STR_SHA512_TLEN]) hfr1))
              (memEqOutside2_mono hfrM_B (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by decide))
          exact hconst.1.preserve2 hfr0B (by simp [SCRATCH_BASE]) (by simp [SCRATCH_BASE])
        have hStB : ProofSha512.StAt mB (sha512FoldBlocks accK) := by
          refine ⟨sha512FoldBlocks_len accK, by simp [ADDR_ST512]; omega, fun i hi => ?_⟩
          rw [memLoad64LE_of_readBytes_eq (by simp [ADDR_STR_SHA512_H]; omega)
                (by simp [ADDR_ST512]; omega) hrbB (by omega)]
          exact hHA i hi
        let blk := accK.drop (accK.length / 128 * 128) ++ [b]
        have hblkLen : blk.length = 128 := by
          simp only [blk, List.length_append, List.length_drop, List.length_cons, List.length_nil]
          omega
        have hrbBufB : readBytes mB ADDR_STR_SHA512_BUF 128 = blk := by
          rw [readBytes_frame hfrB (Or.inr (by simp [ADDR_ST512, ADDR_STR_SHA512_BUF]))]
          simpa [hfull, blk] using hrbA
        -- Compress
        obtain ⟨mC, hcompC, hStC, hszC, hfrC⟩ := slh_sha512_compress ADDR_STR_SHA512_BUF
          (by simp [ADDR_TAIL512, ADDR_STR_SHA512_BUF])
          (by simp [ADDR_STR_SHA512_BUF])
          mB (sha512FoldBlocks accK) blk hconstB hStB hblkLen hrbBufB
          (by simp [ADDR_STR_SHA512_BUF]; omega)
        -- Copy ST512 -> H
        obtain ⟨mD, hcpD, hszD, hfrD, hrbD⟩ := memCopy_ok (m := mC)
          (dst := ADDR_STR_SHA512_H) (src := ADDR_ST512) (len := 64)
          (by simp [ADDR_ST512]; omega) (by simp [ADDR_STR_SHA512_H]; omega)
        have hfrM_D : MemEqOutside2 m1 mD 4096 16384 16512 16704 :=
          memEqOutside2_trans hfrM_B <|
          memEqOutside2_trans
            (memEqOutside_to_2_left (memEqOutside_mono (by simp [ADDR_ST512]) (by simp [ADDR_TAIL512]) hfrC))
            (memEqOutside_to_2_right (memEqOutside_mono (by simp [ADDR_STR_SHA512_H]) (by simp [ADDR_STR_SHA512_H]) hfrD))
        let locsD := locsA.set! 3 (.i32 0#32)
        have hbr : Steps slhDsaModule
            { stack := .i32 (if BitVec.ofNat 32 (cur + 1) == BitVec.ofNat 32 128 then 1#32 else 0#32) :: [],
              locals := locsA, mem := mA }
            [.ifElse [
              u32 ADDR_ST512, u32 ADDR_STR_SHA512_H, u32 64, .memoryCopy,
              u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS,
              u32 ADDR_STR_SHA512_H, u32 ADDR_ST512, u32 64, .memoryCopy,
              u32 0, .localSet 3] []]
            .normal { stack := [], locals := locsD, mem := mD }
            ([.br true, .copy ADDR_ST512 ADDR_STR_SHA512_H 64] ++
             ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF ++
             [.copy ADDR_STR_SHA512_H ADDR_ST512 64]) := by
          simp only [hbeq, ↓reduceIte]
          have htb : Steps slhDsaModule { stack := [], locals := locsA, mem := mA }
              [u32 ADDR_ST512, u32 ADDR_STR_SHA512_H, u32 64, .memoryCopy,
               u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS,
               u32 ADDR_STR_SHA512_H, u32 ADDR_ST512, u32 64, .memoryCopy,
               u32 0, .localSet 3]
              .normal { stack := [], locals := locsD, mem := mD }
              ([.copy ADDR_ST512 ADDR_STR_SHA512_H 64] ++
               ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF ++
               [.copy ADDR_STR_SHA512_H ADDR_ST512 64]) := by
            have s1 : Steps slhDsaModule { stack := [], locals := locsA, mem := mA }
                [u32 ADDR_ST512, u32 ADDR_STR_SHA512_H, u32 64, .memoryCopy]
                .normal { stack := [], locals := locsA, mem := mB }
                [.copy ADDR_ST512 ADDR_STR_SHA512_H 64] := by
              apply step_u32; apply step_u32; apply step_u32
              have hcpB' : memCopy mA (BitVec.ofNat 32 ADDR_ST512).toNat
                  (BitVec.ofNat 32 ADDR_STR_SHA512_H).toNat (BitVec.ofNat 32 64).toNat = .ok mB := by
                simpa [ADDR_ST512, ADDR_STR_SHA512_H] using hcpB
              exact step_memoryCopy hcpB' (steps_nil _ _)
            have s2 : Steps slhDsaModule { stack := [], locals := locsA, mem := mB }
                [u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS]
                .normal { stack := [], locals := locsA, mem := mC }
                (ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF) := by
              apply step_u32; exact hcompC [] locsA
            have s3 : Steps slhDsaModule { stack := [], locals := locsA, mem := mC }
                [u32 ADDR_STR_SHA512_H, u32 ADDR_ST512, u32 64, .memoryCopy, u32 0, .localSet 3]
                .normal { stack := [], locals := locsD, mem := mD }
                [.copy ADDR_STR_SHA512_H ADDR_ST512 64] := by
              apply step_u32; apply step_u32; apply step_u32
              have hcpD' : memCopy mC (BitVec.ofNat 32 ADDR_STR_SHA512_H).toNat
                  (BitVec.ofNat 32 ADDR_ST512).toNat (BitVec.ofNat 32 64).toNat = .ok mD := by
                simpa [ADDR_STR_SHA512_H, ADDR_ST512] using hcpD
              apply step_memoryCopy hcpD'
              apply step_u32; apply step_localSet (by simp [locsA, hlsz])
              exact steps_nil _ _
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using
              steps_append (steps_append s1 s2) s3
          simpa only [List.cons_append, List.nil_append] using
            steps_if_true_normal (by decide) htb
        have hstep_all := steps_append hpre hbr
        have hmod0 : (accK ++ [b]).length % 128 = 0 := by omega
        have hfold_eq : sha512FoldBlocks (accK ++ [b]) = Spec.SHA512.compress (sha512FoldBlocks accK) blk :=
          sha512FoldBlocks_snoc_eq accK b (by omega)
        have hdrop0 : (accK ++ [b]).drop ((accK ++ [b]).length / 128 * 128) = [] := by
          apply List.drop_eq_nil_of_le; omega
        refine ⟨locsD, mD, ?_, by simp [locsD, locsA, hlsz],
          by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hli,
          by simp [locsD, locsA, hlsz],
          by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg0,
          by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg1,
          by rw [getElem?_set!_ne (by decide), haccK1, hmod0]; exact getElem?_set!_eq (by simp [locsA, hlsz]),
          by omega, hfrM_D, ?_, ?_⟩
        · simpa only [sha512StreamUpdateIterTrace, cur, hfull, ↓reduceIte,
            List.append_assoc, List.cons_append, List.nil_append] using hstep_all
        · intro i hi
          rw [haccK1, hfold_eq,
              memLoad64LE_of_readBytes_eq (by simp [ADDR_ST512]; omega)
                (by simp [ADDR_STR_SHA512_H]; omega) hrbD (by omega)]
          exact hStC.2.2 i hi
        · rw [haccK1, hmod0, hdrop0]; simp [readBytes]
      · -- False branch: no compression
        have hlt128' : cur + 1 < 128 := by omega
        have hbeq : (BitVec.ofNat 32 (cur + 1) == BitVec.ofNat 32 128) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h
          have := congrArg BitVec.toNat h
          rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)] at this
          omega
        have hbr : Steps slhDsaModule
            { stack := .i32 (if BitVec.ofNat 32 (cur + 1) == BitVec.ofNat 32 128 then 1#32 else 0#32) :: [],
              locals := locsA, mem := mA }
            [.ifElse [
              u32 ADDR_ST512, u32 ADDR_STR_SHA512_H, u32 64, .memoryCopy,
              u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS,
              u32 ADDR_STR_SHA512_H, u32 ADDR_ST512, u32 64, .memoryCopy,
              u32 0, .localSet 3] []]
            .normal { stack := [], locals := locsA, mem := mA } [.br false] := by
          simp only [hbeq]
          exact steps_if_false_normal (steps_nil _ _)
        have hstep_all := steps_append hpre hbr
        have hmod1 : (accK ++ [b]).length % 128 = cur + 1 := by omega
        have hdiv1 : (accK ++ [b]).length / 128 = accK.length / 128 := by omega
        have hfold_eq : sha512FoldBlocks (accK ++ [b]) = sha512FoldBlocks accK :=
          sha512FoldBlocks_snoc_lt accK b (by omega)
        have hdrop1 : (accK ++ [b]).drop ((accK ++ [b]).length / 128 * 128) =
            accK.drop (accK.length / 128 * 128) ++ [b] := by
          rw [hdiv1, List.drop_append_of_le_length (by omega)]
        refine ⟨locsA, mA, ?_, by simp [locsA, hlsz],
          by rw [getElem?_set!_ne (by decide)]; exact hli,
          by simp [locsA, hlsz],
          by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg0,
          by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg1,
          by rw [getElem?_set!_ne (by decide), haccK1, hmod1]; exact getElem?_set!_eq (by omega),
          by omega, hfrM_A, ?_, ?_⟩
        · simpa only [sha512StreamUpdateIterTrace, cur, hfull, ↓reduceIte,
            List.append_assoc, List.cons_append, List.nil_append] using hstep_all
        · intro i hi; rw [haccK1, hfold_eq]; exact hHA i hi
        · rw [haccK1, hmod1, hdrop1]; exact hrbA)
    (by simp [locs1, initLocs]) hinv0
  rcases hinv2 with ⟨_, _, _, hg3_2, hsz2, hfr2, hH2, hbuf2⟩
  have htakeAll : chunk.take len = chunk := List.take_of_length_le (by omega)
  rw [htakeAll] at hg3_2 hH2 hbuf2
  -- Step 3: Store updated BLEN back to memory
  obtain ⟨m3, hstBlen, hsz3, hfr3, hldBlen3⟩ := memStore32LE_ok (m := m2)
    (addr := ADDR_STR_SHA512_BLEN) (v := BitVec.ofNat 32 ((acc ++ chunk).length % 128))
    (by simp [ADDR_STR_SHA512_BLEN]; omega)
  have hstep3 : Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
      [u32 ADDR_STR_SHA512_BLEN, .localGet 3, .i32Store 0]
      .normal { stack := [], locals := locs2, mem := m3 }
      [.store ADDR_STR_SHA512_BLEN 4] := by
    apply step_u32; apply step_localGet hg3_2
    apply step_i32Store0 (by simp [ADDR_STR_SHA512_BLEN]) hstBlen
    exact steps_nil _ _
  have hfrAll : MemEqOutside2 mem m3 4096 16384 16512 16720 :=
    memEqOutside2_trans
      (memEqOutside_to_2_right (memEqOutside_mono
        (by simp [ADDR_STR_SHA512_TLEN]) (by simp [ADDR_STR_SHA512_TLEN]) hfr1)) <|
    memEqOutside2_trans
      (memEqOutside2_mono hfr2 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by decide))
      (memEqOutside_to_2_right (memEqOutside_mono
        (by simp [ADDR_STR_SHA512_BLEN]) (by simp [ADDR_STR_SHA512_BLEN]) hfr3))
  have hstate3 : Sha512StreamState m3 (acc ++ chunk) := by
    refine ⟨by omega,
      hconst.preserve2 hfrAll (by simp [FULL_SCRATCH_BASE]) (by simp [FULL_SCRATCH_BASE]),
      by simp [hchunkLen]; omega, ?_, ?_, hldBlen3, ?_⟩
    · intro i hi
      rw [memLoad64LE_frame hfr3 (Or.inl (by simp [ADDR_STR_SHA512_H, ADDR_STR_SHA512_BLEN]; omega))]
      exact hH2 i hi
    · rw [readBytes_frame hfr3 (Or.inl (by
        have hmod : (acc ++ chunk).length % 128 < 128 := Nat.mod_lt _ (by decide)
        simp [ADDR_STR_SHA512_BUF, ADDR_STR_SHA512_BLEN]; omega))]
      exact hbuf2
    · rw [memLoad64LE_frame hfr3 (Or.inr (by simp [ADDR_STR_SHA512_BLEN, ADDR_STR_SHA512_TLEN])),
          memLoad64LE_frame2 hfr2 (Or.inr (by simp [ADDR_STR_SHA512_TLEN]))
            (Or.inr (by simp [ADDR_STR_SHA512_TLEN]))]
      simpa [List.length_append, hchunkLen] using hldTlen1
  have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem }
      fnSha512StreamUpdate.body .normal { stack := [], locals := locs2, mem := m3 }
      (sha512StreamUpdateTrace blen0 ptr len) := by
    have h12 := steps_append hstep1 hloop
    have h123 := steps_append h12 hstep3
    simpa only [fnSha512StreamUpdate, sha512StreamUpdateTrace, List.append_assoc,
      List.cons_append, List.nil_append] using h123
  refine ⟨m3, fun stk locs => ?_, hstate3, by omega, hfrAll⟩
  have hcall := steps_call_void (mod := slhDsaModule) (fIdx := FN_SHA512_STREAM_UPDATE)
    (fn := fnSha512StreamUpdate)
    (args := [.i32 (BitVec.ofNat 32 ptr), .i32 (BitVec.ofNat 32 len)])
    (stk := stk) (locs := locs) (mem := mem)
    (calleeSt := { stack := [], locals := locs2, mem := m3 })
    fnSha512StreamUpdate_lookup rfl rfl rfl (Or.inl rfl) (by simpa [initLocs, fnSha512StreamUpdate, defaultVal] using hbody)
  simpa using hcall

/-! ## 7. Verification of `fnSha512StreamFinal` -/

theorem fnSha512StreamFinal_verified (outPtr : Nat)
    (hout32 : outPtr + 64 < 2 ^ 32)
    (houtBase : 16960 ≤ outPtr)
    (mem : Mem) (acc : Spec.Bytes)
    (houtSz : outPtr + 64 ≤ mem.size)
    (hst : Sha512StreamState mem acc) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: stk, locals := locs, mem := mem }
        [.call FN_SHA512_STREAM_FINAL] .normal { stack := stk, locals := locs, mem := mem' }
        (sha512StreamFinalTrace (acc.length % 128) outPtr)) ∧
      readBytes mem' outPtr 64 = Spec.sha512 acc ∧
      SlhConstantsOK mem' ∧
      mem'.size = mem.size ∧
      MemEqOutside2 mem mem' 4096 16720 outPtr (outPtr + 64) := by
  rcases hst with ⟨hsz, hconst, haccLen, hH0, hbuf0, hblen0, htlen0⟩
  let rem := acc.length % 128
  have hrem_lt : rem < 128 := Nat.mod_lt _ (by decide)
  let initLocs : Array Val :=
    #[.i32 (BitVec.ofNat 32 outPtr), .i32 0#32, .i32 0#32, .i32 0#32, .i64 0#64, .i64 0#64]
  let bitsVal : BitVec 64 := BitVec.ofNat 64 (8 * acc.length)
  have hbitsToNat : bitsVal.toNat = 8 * acc.length := by
    simp [bitsVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * acc.length < 2 ^ 64)]
  -- Step 1: Load blen, compute bits, copy H -> ST512, write 0x80, increment blen
  obtain ⟨m1, hcp1, hsz1, hfr1, hrb1⟩ := memCopy_ok (m := mem)
    (dst := ADDR_ST512) (src := ADDR_STR_SHA512_H) (len := 64)
    (by simp [ADDR_STR_SHA512_H]; omega) (by simp [ADDR_ST512]; omega)
  obtain ⟨m2, hst80, hsz2, hfr2, hld80⟩ := memStore8_ok (m := m1)
    (addr := ADDR_STR_SHA512_BUF + rem) (b := 0x80#8)
    (by simp [ADDR_STR_SHA512_BUF]; omega)
  have hfr02 : MemEqOutside mem m2 4096 16720 :=
    memEqOutside_trans (memEqOutside_mono (by simp [ADDR_ST512]) (by simp [ADDR_ST512]) hfr1)
      (memEqOutside_mono (by simp [ADDR_STR_SHA512_BUF]; omega) (by simp [ADDR_STR_SHA512_BUF]; omega) hfr2)
  have hSt2 : ProofSha512.StAt m2 (sha512FoldBlocks acc) := by
    refine ⟨sha512FoldBlocks_len acc, by simp [ADDR_ST512]; omega, fun i hi => ?_⟩
    rw [memLoad64LE_frame hfr2 (Or.inl (by simp [ADDR_ST512, ADDR_STR_SHA512_BUF]; omega)),
        memLoad64LE_of_readBytes_eq (by simp [ADDR_STR_SHA512_H]; omega)
          (by simp [ADDR_ST512]; omega) hrb1 (by omega)]
    exact hH0 i hi
  have hrb2 : readBytes m2 ADDR_STR_SHA512_BUF (rem + 1) =
      acc.drop (acc.length / 128 * 128) ++ [0x80#8] := by
    rw [readBytes_concat,
        readBytes_frame hfr2 (Or.inl (Nat.le_refl _)),
        readBytes_frame hfr1 (Or.inr (by simp [ADDR_ST512, ADDR_STR_SHA512_BUF])),
        hbuf0, readBytes_one_of_memLoad8 hld80]
  let locs1 := (initLocs.set! 1 (.i32 (BitVec.ofNat 32 rem))).set! 5 (.i64 bitsVal)
  let locs2 := locs1.set! 1 (.i32 (BitVec.ofNat 32 (rem + 1)))
  have hstep1 : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem }
      [u32 ADDR_STR_SHA512_BLEN, .i32Load 0, .localSet 1,
       u32 ADDR_STR_SHA512_TLEN, .i64Load 0, u64 3, .i64Shl, .localSet 5,
       u32 ADDR_ST512, u32 ADDR_STR_SHA512_H, u32 64, .memoryCopy,
       u32 ADDR_STR_SHA512_BUF, .localGet 1, .i32Add, u32 0x80, .i32Store8 0,
       .localGet 1, u32 1, .i32Add, .localSet 1]
      .normal { stack := [], locals := locs2, mem := m2 }
      [.load ADDR_STR_SHA512_BLEN 4,
       .load ADDR_STR_SHA512_TLEN 8,
       .copy ADDR_ST512 ADDR_STR_SHA512_H 64,
       .store (ADDR_STR_SHA512_BUF + rem) 1] := by
    apply step_u32
    apply step_i32Load0 (by simp [ADDR_STR_SHA512_BLEN]) hblen0
    apply step_localSet (by simp [initLocs])
    apply step_u32
    apply step_i64Load0 (by simp [ADDR_STR_SHA512_TLEN]) htlen0
    apply step_u64
    apply step_i64Shl
    rw [show (BitVec.ofNat 64 3).toNat % 64 = 3 by decide, bv64_shl3_ofNat]
    apply step_localSet (by simp [initLocs])
    apply step_u32; apply step_u32; apply step_u32
    have hcp1' : memCopy mem (BitVec.ofNat 32 ADDR_ST512).toNat
        (BitVec.ofNat 32 ADDR_STR_SHA512_H).toNat (BitVec.ofNat 32 64).toNat = .ok m1 := by
      simpa [ADDR_ST512, ADDR_STR_SHA512_H] using hcp1
    apply step_memoryCopy hcp1'
    have hg1_1 : locs1[1]? = some (.i32 (BitVec.ofNat 32 rem)) := by
      rw [getElem?_set!_ne (by decide)]; exact getElem?_set!_eq (by simp [initLocs])
    apply steps_addrAddConst hg1_1
    apply step_u32
    apply step_i32Store80 (by simp [ADDR_STR_SHA512_BUF]; omega)
      (by simpa using hst80)
    apply step_localGet hg1_1
    apply step_u32
    apply step_i32Add
    rw [bv32_add]
    apply step_localSet (by simp [locs1, initLocs])
    exact steps_nil _ _
  -- Step 2: Padding, length encoding, and final compression(s)
  have hconst2 : ConstantsOK m2 := hconst.1.preserve hfr02 (by simp [SCRATCH_BASE])
  have hstep2 : ∃ locs5 m5 stFinal,
      Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
        ([.localGet 1, u32 112, .i32GtU,
          .ifElse [
            u32 ADDR_STR_SHA512_BUF, .localGet 1, .i32Add,
            u32 0, u32 128, .localGet 1, .i32Sub, .memoryFill,
            u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS,
            u32 0, .localSet 1
          ] [],
          u32 ADDR_STR_SHA512_BUF, .localGet 1, .i32Add,
          u32 0, u32 120, .localGet 1, .i32Sub, .memoryFill,
          u32 (ADDR_STR_SHA512_BUF + 120), .localSet 3] ++
         storeBE64 3 5 ++
         [u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS])
        .normal { stack := [], locals := locs5, mem := m5 }
        ((if rem + 1 > 112 then
            [.br true, .fill (ADDR_STR_SHA512_BUF + (rem + 1)) (128 - (rem + 1))] ++
            ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF ++
            [.fill ADDR_STR_SHA512_BUF 120]
          else
            [.br false, .fill (ADDR_STR_SHA512_BUF + (rem + 1)) (120 - (rem + 1))]) ++
         ProofSha512.storeBE64Trace (ADDR_STR_SHA512_BUF + 120) ++
         ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF) ∧
      locs5.size = 6 ∧
      locs5[0]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
      m5.size = mem.size ∧
      MemEqOutside m2 m5 4096 16720 ∧
      ProofSha512.StAt m5 stFinal ∧
      stFinal.flatMap (fun w => Spec.toByte w.toNat 8) = Spec.sha512 acc := by
    have hg1_2 : locs2[1]? = some (.i32 (BitVec.ofNat 32 (rem + 1))) :=
      getElem?_set!_eq (by simp [locs1, initLocs])
    have hg0_2 : locs2[0]? = some (.i32 (BitVec.ofNat 32 outPtr)) := by
      rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; rfl
    have hg5_2 : locs2[5]? = some (.i64 bitsVal) := by
      rw [getElem?_set!_ne (by decide)]; exact getElem?_set!_eq (by simp [initLocs])
    by_cases hgt : rem + 1 > 112
    · -- Two-block padding (rem >= 112)
      -- First fill [rem+1 .. 128) with 0
      obtain ⟨m2a, hfl2a, hsz2a, hfr2a, hz2a⟩ := memFill_ok (m := m2)
        (dst := ADDR_STR_SHA512_BUF + (rem + 1)) (b := 0#8) (len := 128 - (rem + 1))
        (by simp [ADDR_STR_SHA512_BUF]; omega)
      let blk1 := acc.drop (acc.length / 128 * 128) ++ [0x80#8] ++ List.replicate (127 - rem) 0#8
      have hblk1Len : blk1.length = 128 := by
        simp only [blk1, List.length_append, List.length_drop, List.length_cons, List.length_nil,
          List.length_replicate, rem]; omega
      have hrbBlk1 : readBytes m2a ADDR_STR_SHA512_BUF 128 = blk1 := by
        rw [show (128 : Nat) = (rem + 1) + (127 - rem) by omega, readBytes_concat,
            readBytes_frame hfr2a (Or.inl (Nat.le_refl _)), hrb2]
        have hz : readBytes m2a (ADDR_STR_SHA512_BUF + (rem + 1)) (127 - rem) =
            List.replicate (127 - rem) 0#8 := by
          have h := readBytes_eq_of_memLoad8 (m := m2a) (src := ADDR_STR_SHA512_BUF + (rem + 1))
            (bs := List.replicate (127 - rem) 0#8) (fun j hj => by
              simp only [List.length_replicate] at hj
              rw [List.getElem_replicate]
              exact hz2a (ADDR_STR_SHA512_BUF + (rem + 1) + j) (by omega) (by omega))
          simpa only [List.length_replicate] using h
        rw [hz]
      have hconst2a : ConstantsOK m2a := hconst2.preserve hfr2a (by simp [ADDR_STR_SHA512_BUF, SCRATCH_BASE]; omega)
      have hSt2a : ProofSha512.StAt m2a (sha512FoldBlocks acc) := by
        refine ⟨hSt2.1, by simp [ADDR_ST512]; omega, fun i hi => ?_⟩
        rw [memLoad64LE_frame hfr2a (Or.inl (by simp [ADDR_ST512, ADDR_STR_SHA512_BUF]; omega))]
        exact hSt2.2.2 i hi
      -- First compress
      obtain ⟨m3, hcomp1, hSt3, hsz3, hfr3⟩ := slh_sha512_compress ADDR_STR_SHA512_BUF
        (by simp [ADDR_TAIL512, ADDR_STR_SHA512_BUF]) (by simp [ADDR_STR_SHA512_BUF])
        m2a (sha512FoldBlocks acc) blk1 hconst2a hSt2a hblk1Len hrbBlk1
        (by simp [ADDR_STR_SHA512_BUF]; omega)
      let locs3 := locs2.set! 1 (.i32 0#32)
      -- Second fill [0 .. 120) with 0
      obtain ⟨m4a, hfl4a, hsz4a, hfr4a, hz4a⟩ := memFill_ok (m := m3)
        (dst := ADDR_STR_SHA512_BUF) (b := 0#8) (len := 120)
        (by simp [ADDR_STR_SHA512_BUF]; omega)
      let locs4 := locs3.set! 3 (.i32 (BitVec.ofNat 32 (ADDR_STR_SHA512_BUF + 120)))
      have hg3_4 : locs4[3]? = some (.i32 (BitVec.ofNat 32 (ADDR_STR_SHA512_BUF + 120))) :=
        getElem?_set!_eq (by simp [locs3, locs2, locs1, initLocs])
      have hg5_4 : locs4[5]? = some (.i64 bitsVal) := by
        rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg5_2
      -- Store 64-bit length BE at BUF + 120
      obtain ⟨m4b, hbe4b, hsz4b, hfr4b, hrbLen4b⟩ := steps_storeBE64
        (mod := slhDsaModule) (ptrLoc := 3) (valLoc := 5) (ptr := ADDR_STR_SHA512_BUF + 120)
        (stk := []) (locs := locs4) (mem := m4a) (w := bitsVal)
        (by simp [ADDR_STR_SHA512_BUF]) (by simp [ADDR_STR_SHA512_BUF]; omega) hg3_4 hg5_4
      let blk2 := List.replicate 120 0#8 ++ Spec.toByte (8 * acc.length) 8
      have hblk2Len : blk2.length = 128 := by
        simp [blk2, Spec.toByte]
      have hrbBlk2 : readBytes m4b ADDR_STR_SHA512_BUF 128 = blk2 := by
        rw [show (128 : Nat) = 120 + 8 by decide, readBytes_concat,
            readBytes_frame hfr4b (Or.inl (Nat.le_refl _)), hrbLen4b, hbitsToNat]
        have hz : readBytes m4a ADDR_STR_SHA512_BUF 120 = List.replicate 120 0#8 := by
          rw [show (120 : Nat) = (List.replicate 120 0#8).length by simp]
          apply readBytes_eq_of_memLoad8
          intro j hj; simp only [List.length_replicate] at hj
          rw [List.getElem_replicate]
          exact hz4a (ADDR_STR_SHA512_BUF + j) (by omega) (by omega)
        rw [hz]
      have hfr2_4b : MemEqOutside m2 m4b 4096 16720 :=
        memEqOutside_trans (memEqOutside_mono (by simp [ADDR_STR_SHA512_BUF]; omega) (by simp [ADDR_STR_SHA512_BUF]; omega) hfr2a) <|
        memEqOutside_trans (memEqOutside_mono (by simp [ADDR_ST512]) (by simp [ADDR_TAIL512]) hfr3) <|
        memEqOutside_trans (memEqOutside_mono (by simp [ADDR_STR_SHA512_BUF]) (by simp [ADDR_STR_SHA512_BUF]) hfr4a)
          (memEqOutside_mono (by simp [ADDR_STR_SHA512_BUF]) (by simp [ADDR_STR_SHA512_BUF]) hfr4b)
      have hconst4b : ConstantsOK m4b := hconst2.preserve hfr2_4b (by simp [SCRATCH_BASE])
      have hSt4b : ProofSha512.StAt m4b (Spec.SHA512.compress (sha512FoldBlocks acc) blk1) := by
        refine ⟨hSt3.1, by simp [ADDR_ST512]; omega, fun i hi => ?_⟩
        rw [memLoad64LE_frame hfr4b (Or.inl (by simp [ADDR_ST512, ADDR_STR_SHA512_BUF]; omega)),
            memLoad64LE_frame hfr4a (Or.inl (by simp [ADDR_ST512, ADDR_STR_SHA512_BUF]; omega))]
        exact hSt3.2.2 i hi
      -- Second compress
      obtain ⟨m5, hcomp2, hSt5, hsz5, hfr5⟩ := slh_sha512_compress ADDR_STR_SHA512_BUF
        (by simp [ADDR_TAIL512, ADDR_STR_SHA512_BUF]) (by simp [ADDR_STR_SHA512_BUF])
        m4b (Spec.SHA512.compress (sha512FoldBlocks acc) blk1) blk2 hconst4b hSt4b hblk2Len hrbBlk2
        (by simp [ADDR_STR_SHA512_BUF]; omega)
      -- Assemble steps
      have sIf : Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
          [.localGet 1, u32 112, .i32GtU,
           .ifElse [
             u32 ADDR_STR_SHA512_BUF, .localGet 1, .i32Add,
             u32 0, u32 128, .localGet 1, .i32Sub, .memoryFill,
             u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS,
             u32 0, .localSet 1
           ] []]
          .normal { stack := [], locals := locs3, mem := m3 }
          ([.br true, .fill (ADDR_STR_SHA512_BUF + (rem + 1)) (128 - (rem + 1))] ++
           ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF) := by
        apply step_localGet hg1_2; apply step_u32; apply step_i32GtU
        rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)]
        simp only [hgt, ↓reduceIte]
        have htb : Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
            [u32 ADDR_STR_SHA512_BUF, .localGet 1, .i32Add,
             u32 0, u32 128, .localGet 1, .i32Sub, .memoryFill,
             u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS,
             u32 0, .localSet 1]
            .normal { stack := [], locals := locs3, mem := m3 }
            ([.fill (ADDR_STR_SHA512_BUF + (rem + 1)) (128 - (rem + 1))] ++
             ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF) := by
          have sA : Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
              [u32 ADDR_STR_SHA512_BUF, .localGet 1, .i32Add,
               u32 0, u32 128, .localGet 1, .i32Sub, .memoryFill]
              .normal { stack := [], locals := locs2, mem := m2a }
              [.fill (ADDR_STR_SHA512_BUF + (rem + 1)) (128 - (rem + 1))] := by
            apply steps_addrAddConst hg1_2
            apply step_u32; apply step_u32; apply step_localGet hg1_2; apply step_i32Sub
            rw [bv32_sub (by decide) (by omega)]
            have hfl2a' : memFill m2 (BitVec.ofNat 32 (ADDR_STR_SHA512_BUF + (rem + 1))).toNat
                ((BitVec.ofNat 32 0).truncate 8) (BitVec.ofNat 32 (128 - (rem + 1))).toNat = .ok m2a := by
              rw [bv32_toNat_lt (by simp [ADDR_STR_SHA512_BUF]; omega),
                  bv32_toNat_lt (by omega)]
              simpa using hfl2a
            have hst := step_memFill hfl2a' (steps_nil slhDsaModule { stack := [], locals := locs2, mem := m2a })
            rw [bv32_toNat_lt (by simp [ADDR_STR_SHA512_BUF]; omega),
                bv32_toNat_lt (by omega)] at hst
            exact hst
          have sB : Steps slhDsaModule { stack := [], locals := locs2, mem := m2a }
              [u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS]
              .normal { stack := [], locals := locs2, mem := m3 }
              (ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF) := by
            apply step_u32; exact hcomp1 [] locs2
          have sC : Steps slhDsaModule { stack := [], locals := locs2, mem := m3 }
              [u32 0, .localSet 1]
              .normal { stack := [], locals := locs3, mem := m3 } [] := by
            apply step_u32; apply step_localSet (by simp [locs2, locs1, initLocs]); exact steps_nil _ _
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            steps_append_right0 (steps_append sA sB) sC
        simpa only [List.cons_append, List.nil_append] using
          steps_if_true_normal (by decide) htb
      have sFill2 : Steps slhDsaModule { stack := [], locals := locs3, mem := m3 }
          [u32 ADDR_STR_SHA512_BUF, .localGet 1, .i32Add,
           u32 0, u32 120, .localGet 1, .i32Sub, .memoryFill,
           u32 (ADDR_STR_SHA512_BUF + 120), .localSet 3]
          .normal { stack := [], locals := locs4, mem := m4a }
          [.fill ADDR_STR_SHA512_BUF 120] := by
        have hg1_3 : locs3[1]? = some (.i32 (BitVec.ofNat 32 0)) :=
          getElem?_set!_eq (by simp [locs2, locs1, initLocs])
        apply steps_addrAddConst hg1_3
        rw [Nat.add_zero]
        apply step_u32; apply step_u32; apply step_localGet hg1_3; apply step_i32Sub
        rw [bv32_sub (by decide) (by decide), Nat.sub_zero]
        have hfl4a' : memFill m3 (BitVec.ofNat 32 ADDR_STR_SHA512_BUF).toNat
            ((BitVec.ofNat 32 0).truncate 8) (BitVec.ofNat 32 120).toNat = .ok m4a := by
          simpa [ADDR_STR_SHA512_BUF] using hfl4a
        have hfill_step : Steps slhDsaModule
            { stack := .i32 (BitVec.ofNat 32 120) :: .i32 (BitVec.ofNat 32 0) ::
                       .i32 (BitVec.ofNat 32 ADDR_STR_SHA512_BUF) :: [],
              locals := locs3, mem := m3 }
            [.memoryFill, u32 (ADDR_STR_SHA512_BUF + 120), .localSet 3]
            .normal { stack := [], locals := locs4, mem := m4a }
            [.fill (BitVec.ofNat 32 ADDR_STR_SHA512_BUF).toNat (BitVec.ofNat 32 120).toNat] := by
          apply step_memFill hfl4a'
          apply step_u32; apply step_localSet (by simp [locs3, locs2, locs1, initLocs])
          exact steps_nil _ _
        simpa [ADDR_STR_SHA512_BUF] using hfill_step
      have sComp2 : Steps slhDsaModule { stack := [], locals := locs4, mem := m4b }
          [u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS]
          .normal { stack := [], locals := locs4, mem := m5 }
          (ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF) := by
        apply step_u32; exact hcomp2 [] locs4
      have hfr25 : MemEqOutside m2 m5 4096 16720 :=
        memEqOutside_trans hfr2_4b (memEqOutside_mono (by simp [ADDR_ST512]) (by simp [ADDR_TAIL512]) hfr5)
      refine ⟨locs4, m5, Spec.SHA512.compress (Spec.SHA512.compress (sha512FoldBlocks acc) blk1) blk2,
        ?_, by simp [locs4, locs3, locs2, locs1, initLocs],
        by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg0_2,
        by omega, hfr25, hSt5, (sha512_stream_final_ge acc haccLen (by omega)).symm⟩
      have sAll := steps_append (steps_append (steps_append sIf sFill2) hbe4b) sComp2
      simpa only [hgt, ↓reduceIte, ProofSha512.storeBE64Trace,
        List.append_assoc, List.cons_append, List.nil_append] using sAll
    · -- Single-block padding (rem < 112)
      obtain ⟨m4a, hfl4a, hsz4a, hfr4a, hz4a⟩ := memFill_ok (m := m2)
        (dst := ADDR_STR_SHA512_BUF + (rem + 1)) (b := 0#8) (len := 120 - (rem + 1))
        (by simp [ADDR_STR_SHA512_BUF]; omega)
      let locs4 := locs2.set! 3 (.i32 (BitVec.ofNat 32 (ADDR_STR_SHA512_BUF + 120)))
      have hg3_4 : locs4[3]? = some (.i32 (BitVec.ofNat 32 (ADDR_STR_SHA512_BUF + 120))) :=
        getElem?_set!_eq (by simp [locs2, locs1, initLocs])
      have hg5_4 : locs4[5]? = some (.i64 bitsVal) := by
        rw [getElem?_set!_ne (by decide)]; exact hg5_2
      obtain ⟨m4b, hbe4b, hsz4b, hfr4b, hrbLen4b⟩ := steps_storeBE64
        (mod := slhDsaModule) (ptrLoc := 3) (valLoc := 5) (ptr := ADDR_STR_SHA512_BUF + 120)
        (stk := []) (locs := locs4) (mem := m4a) (w := bitsVal)
        (by simp [ADDR_STR_SHA512_BUF]) (by simp [ADDR_STR_SHA512_BUF]; omega) hg3_4 hg5_4
      let blk := acc.drop (acc.length / 128 * 128) ++ [0x80#8] ++
        List.replicate (119 - rem) 0#8 ++ Spec.toByte (8 * acc.length) 8
      have hblkLen : blk.length = 128 := by
        simp only [blk, List.length_append, List.length_drop, List.length_cons, List.length_nil,
          List.length_replicate, Spec.toByte, List.length_map, List.length_range, rem]; omega
      have hrbBlk : readBytes m4b ADDR_STR_SHA512_BUF 128 = blk := by
        rw [show (128 : Nat) = 120 + 8 by decide, readBytes_concat,
            readBytes_frame hfr4b (Or.inl (Nat.le_refl _)), hrbLen4b, hbitsToNat,
            show (120 : Nat) = (rem + 1) + (119 - rem) by omega, readBytes_concat,
            readBytes_frame hfr4a (Or.inl (Nat.le_refl _)), hrb2]
        have hz : readBytes m4a (ADDR_STR_SHA512_BUF + (rem + 1)) (119 - rem) =
            List.replicate (119 - rem) 0#8 := by
          have h := readBytes_eq_of_memLoad8 (m := m4a) (src := ADDR_STR_SHA512_BUF + (rem + 1))
            (bs := List.replicate (119 - rem) 0#8) (fun j hj => by
              simp only [List.length_replicate] at hj
              rw [List.getElem_replicate]
              exact hz4a (ADDR_STR_SHA512_BUF + (rem + 1) + j) (by omega) (by omega))
          simpa only [List.length_replicate] using h
        rw [hz]
      have hfr2_4b : MemEqOutside m2 m4b 4096 16720 :=
        memEqOutside_trans (memEqOutside_mono (by simp [ADDR_STR_SHA512_BUF]; omega) (by simp [ADDR_STR_SHA512_BUF]; omega) hfr4a)
          (memEqOutside_mono (by simp [ADDR_STR_SHA512_BUF]) (by simp [ADDR_STR_SHA512_BUF]) hfr4b)
      have hconst4b : ConstantsOK m4b := hconst2.preserve hfr2_4b (by simp [SCRATCH_BASE])
      have hSt4b : ProofSha512.StAt m4b (sha512FoldBlocks acc) := by
        refine ⟨hSt2.1, by simp [ADDR_ST512]; omega, fun i hi => ?_⟩
        rw [memLoad64LE_frame hfr4b (Or.inl (by simp [ADDR_ST512, ADDR_STR_SHA512_BUF]; omega)),
            memLoad64LE_frame hfr4a (Or.inl (by simp [ADDR_ST512, ADDR_STR_SHA512_BUF]; omega))]
        exact hSt2.2.2 i hi
      obtain ⟨m5, hcomp, hSt5, hsz5, hfr5⟩ := slh_sha512_compress ADDR_STR_SHA512_BUF
        (by simp [ADDR_TAIL512, ADDR_STR_SHA512_BUF]) (by simp [ADDR_STR_SHA512_BUF])
        m4b (sha512FoldBlocks acc) blk hconst4b hSt4b hblkLen hrbBlk
        (by simp [ADDR_STR_SHA512_BUF]; omega)
      have sIf : Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
          [.localGet 1, u32 112, .i32GtU,
           .ifElse [
             u32 ADDR_STR_SHA512_BUF, .localGet 1, .i32Add,
             u32 0, u32 128, .localGet 1, .i32Sub, .memoryFill,
             u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS,
             u32 0, .localSet 1
           ] []]
          .normal { stack := [], locals := locs2, mem := m2 } [.br false] := by
        apply step_localGet hg1_2; apply step_u32; apply step_i32GtU
        rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)]
        simp only [hgt, ↓reduceIte]
        exact steps_if_false_normal (steps_nil _ _)
      have sFill : Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
          [u32 ADDR_STR_SHA512_BUF, .localGet 1, .i32Add,
           u32 0, u32 120, .localGet 1, .i32Sub, .memoryFill,
           u32 (ADDR_STR_SHA512_BUF + 120), .localSet 3]
          .normal { stack := [], locals := locs4, mem := m4a }
          [.fill (ADDR_STR_SHA512_BUF + (rem + 1)) (120 - (rem + 1))] := by
        apply steps_addrAddConst hg1_2
        apply step_u32; apply step_u32; apply step_localGet hg1_2; apply step_i32Sub
        rw [bv32_sub (by decide) (by omega)]
        have hfl4a' : memFill m2 (BitVec.ofNat 32 (ADDR_STR_SHA512_BUF + (rem + 1))).toNat
            ((BitVec.ofNat 32 0).truncate 8) (BitVec.ofNat 32 (120 - (rem + 1))).toNat = .ok m4a := by
          rw [bv32_toNat_lt (by simp [ADDR_STR_SHA512_BUF]; omega),
              bv32_toNat_lt (by omega)]
          simpa using hfl4a
        have hfill_step : Steps slhDsaModule
            { stack := .i32 (BitVec.ofNat 32 (120 - (rem + 1))) :: .i32 (BitVec.ofNat 32 0) ::
                       .i32 (BitVec.ofNat 32 (ADDR_STR_SHA512_BUF + (rem + 1))) :: [],
              locals := locs2, mem := m2 }
            [.memoryFill, u32 (ADDR_STR_SHA512_BUF + 120), .localSet 3]
            .normal { stack := [], locals := locs4, mem := m4a }
            [.fill (BitVec.ofNat 32 (ADDR_STR_SHA512_BUF + (rem + 1))).toNat
                   (BitVec.ofNat 32 (120 - (rem + 1))).toNat] := by
          apply step_memFill hfl4a'
          apply step_u32; apply step_localSet (by simp [locs2, locs1, initLocs])
          exact steps_nil _ _
        rw [bv32_toNat_lt (by simp [ADDR_STR_SHA512_BUF]; omega),
            bv32_toNat_lt (by omega)] at hfill_step
        exact hfill_step
      have sComp : Steps slhDsaModule { stack := [], locals := locs4, mem := m4b }
          [u32 ADDR_STR_SHA512_BUF, .call FN_SHA512_COMPRESS]
          .normal { stack := [], locals := locs4, mem := m5 }
          (ProofSha512.sha512CompressTrace ADDR_STR_SHA512_BUF) := by
        apply step_u32; exact hcomp [] locs4
      have hfr25 : MemEqOutside m2 m5 4096 16720 :=
        memEqOutside_trans hfr2_4b (memEqOutside_mono (by simp [ADDR_ST512]) (by simp [ADDR_TAIL512]) hfr5)
      refine ⟨locs4, m5, Spec.SHA512.compress (sha512FoldBlocks acc) blk,
        ?_, by simp [locs4, locs2, locs1, initLocs],
        by rw [getElem?_set!_ne (by decide)]; exact hg0_2,
        by omega, hfr25, hSt5, (sha512_stream_final_lt acc haccLen (by omega)).symm⟩
      have sAll := steps_append (steps_append (steps_append sIf sFill) hbe4b) sComp
      simpa only [hgt, ↓reduceIte, ProofSha512.storeBE64Trace,
        List.append_assoc, List.cons_append, List.nil_append] using sAll
  rcases hstep2 with ⟨locs5, m5, stFinal, hsteps2, hlsz5, hg0_5, hsz5, hfr25, hSt5, hshaEq⟩
  -- Step 3: Serialize 8 64-bit state words to outPtr in big-endian
  let P3 : Nat → Array Val → Mem → Prop := fun k locs m =>
    locs.size = 6 ∧
    locs[0]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
    m.size = mem.size ∧
    MemEqOutside m5 m outPtr (outPtr + 64) ∧
    readBytes m outPtr (8 * k) = (stFinal.take k).flatMap (fun w => Spec.toByte w.toNat 8)
  obtain ⟨locs6, m6, hstep3, _, _, hP3⟩ := steps_wasmFor_explicit
    (mod := slhDsaModule) (idx := 2) (bound := [u32 8])
    (body := [.localGet 0, .localGet 2, u32 8, .i32Mul, .i32Add, .localSet 3,
              u32 ADDR_ST512, .localGet 2, u32 8, .i32Mul, .i32Add, .i64Load 0, .localSet 4] ++
             storeBE64 3 4)
    (n := 8) (nLocals := 6) (stk := []) (locs := locs5) (mem := m5)
    (by decide) (by decide)
    (fun k => .load (ADDR_ST512 + 8 * k) 8 :: ProofSha512.storeBE64Trace (outPtr + 8 * k)) P3
    (fun _ _ _ _ _ _ => step_u32 (steps_nil _ _))
    (fun k hk locs m hP hlsz hli => by
      rcases hP with ⟨_, hg0, hmsz, hfrM, hrbM⟩
      have hld_w : memLoad64LE m (ADDR_ST512 + 8 * k) = .ok stFinal[k]! := by
        rw [memLoad64LE_frame hfrM (Or.inl (by simp [ADDR_ST512]; omega))]
        exact hSt5.2.2 k hk
      let locsA := (locs.set! 3 (.i32 (BitVec.ofNat 32 (outPtr + 8 * k)))).set! 4 (.i64 stFinal[k]!)
      have sA : Steps slhDsaModule { stack := [], locals := locs, mem := m }
          [.localGet 0, .localGet 2, u32 8, .i32Mul, .i32Add, .localSet 3,
           u32 ADDR_ST512, .localGet 2, u32 8, .i32Mul, .i32Add, .i64Load 0, .localSet 4]
          .normal { stack := [], locals := locsA, mem := m } [.load (ADDR_ST512 + 8 * k) 8] := by
        apply steps_addrMulLoc hg0 hli
        apply step_localSet (by omega)
        have hg2' : (locs.set! 3 (.i32 (BitVec.ofNat 32 (outPtr + 8 * k))))[2]? =
            some (.i32 (BitVec.ofNat 32 k)) := by
          rw [getElem?_set!_ne (by decide)]; exact hli
        apply steps_addrMul hg2'
        apply step_i64Load0 (by simp [ADDR_ST512]; omega) hld_w
        apply step_localSet (by simp [hlsz])
        exact steps_nil _ _
      have hg3A : locsA[3]? = some (.i32 (BitVec.ofNat 32 (outPtr + 8 * k))) := by
        rw [getElem?_set!_ne (by decide)]; exact getElem?_set!_eq (by omega)
      have hg4A : locsA[4]? = some (.i64 stFinal[k]!) := getElem?_set!_eq (by simp [hlsz])
      obtain ⟨m', sB, hsz', hfr', hrb'⟩ := steps_storeBE64 (mod := slhDsaModule)
        (ptrLoc := 3) (valLoc := 4) (ptr := outPtr + 8 * k) (stk := []) (locs := locsA) (mem := m)
        (w := stFinal[k]!) (by omega) (by omega) hg3A hg4A
      refine ⟨locsA, m', ?_, by simp [locsA, hlsz],
        by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hli,
        by simp [locsA, hlsz],
        by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg0,
        by omega, memEqOutside_trans hfrM (memEqOutside_mono (by omega) (by omega) hfr'), ?_⟩
      · simpa only [ProofSha512.storeBE64Trace, List.cons_append, List.nil_append] using steps_append sA sB
      · have hlenSt : stFinal.length = 8 := hSt5.1
        rw [show 8 * (k + 1) = 8 * k + 8 by omega, readBytes_concat,
            readBytes_frame hfr' (Or.inl (by omega)), hrbM, hrb',
            flatMap_take_succ _ _ k (by omega), getElem!_pos _ _ (by omega)])
    hlsz5
    ⟨by simp [hlsz5], by rw [getElem?_set!_ne (by decide)]; exact hg0_5,
     hsz5, memEqOutside_refl _ _ _, by simp [readBytes]⟩
  rcases hP3 with ⟨_, _, hsz6, hfr56, hrb6⟩
  have htake8 : stFinal.take 8 = stFinal := List.take_of_length_le (by rw [hSt5.1]; omega)
  have hsha6 : readBytes m6 outPtr 64 = Spec.sha512 acc := by
    rw [← hshaEq, ← htake8]; exact hrb6
  have hfrAll : MemEqOutside2 mem m6 4096 16720 outPtr (outPtr + 64) :=
    memEqOutside2_of_left_right (memEqOutside_trans hfr02 hfr25) hfr56
  have hconst6 : SlhConstantsOK m6 :=
    hconst.preserve2 hfrAll (by simp [FULL_SCRATCH_BASE]) (by simp [FULL_SCRATCH_BASE]; omega)
  have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem }
      fnSha512StreamFinal.body .normal { stack := [], locals := locs6, mem := m6 }
      (sha512StreamFinalTrace rem outPtr) := by
    have h123 := steps_append (steps_append hstep1 hsteps2) hstep3
    simpa only [fnSha512StreamFinal, sha512StreamFinalTrace, List.append_assoc,
      List.cons_append, List.nil_append] using h123
  refine ⟨m6, fun stk locs => ?_, hsha6, hconst6, by omega, hfrAll⟩
  have hcall := steps_call_void (mod := slhDsaModule) (fIdx := FN_SHA512_STREAM_FINAL)
    (fn := fnSha512StreamFinal) (args := [.i32 (BitVec.ofNat 32 outPtr)])
    (stk := stk) (locs := locs) (mem := mem)
    (calleeSt := { stack := [], locals := locs6, mem := m6 })
    fnSha512StreamFinal_lookup rfl rfl rfl (Or.inl rfl) (by simpa [initLocs, fnSha512StreamFinal, defaultVal] using hbody)
  simpa using hcall

end Wasm.ProofStreamSha512
