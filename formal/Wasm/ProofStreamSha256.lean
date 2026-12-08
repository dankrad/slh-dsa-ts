import Wasm.SlhRules

/-!
# Streaming SHA-256 Verification (`FN_SHA256_STREAM_INIT/UPDATE/FINAL`)

Verifies functional correctness, memory framing, and public constant-time leakage traces
for the streaming SHA-256 functions in `slhDsaModule`:
- `fnSha256StreamInit_verified` (`FN_SHA256_STREAM_INIT`)
- `fnSha256StreamUpdate_verified` (`FN_SHA256_STREAM_UPDATE`)
- `fnSha256StreamFinal_verified` (`FN_SHA256_STREAM_FINAL`)
-/

namespace Wasm.ProofStreamSha256

open Wasm
open Wasm.Rules
open Wasm.ProofHelpers
open Wasm.PrimitivesModule
open Wasm.SlhDsaModule
open Wasm.SlhRules

/-! ## 1. Helper Lemmas (Memory, BitVec, Constants, and Pure SHA-256 Spec) -/

private theorem step_memoryCopyNat {mod dst src len stk locs mem mem1 is out st' tr}
    (hdst : dst < 2 ^ 32) (hsrc : src < 2 ^ 32) (hlen : len < 2 ^ 32)
    (hcopy : memCopy mem dst src len = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i32 (BitVec.ofNat 32 len) :: .i32 (BitVec.ofNat 32 src) ::
                .i32 (BitVec.ofNat 32 dst) :: stk, locals := locs, mem := mem }
      (.memoryCopy :: is) out st' (.copy dst src len :: tr) := by
  have hc' : memCopy mem (BitVec.ofNat 32 dst).toNat (BitVec.ofNat 32 src).toNat
      (BitVec.ofNat 32 len).toNat = .ok mem1 := by
    rw [bv32_toNat_lt hdst, bv32_toNat_lt hsrc, bv32_toNat_lt hlen]; exact hcopy
  simpa [bv32_toNat_lt hdst, bv32_toNat_lt hsrc, bv32_toNat_lt hlen] using step_memoryCopy hc' h

private theorem readBytes_len (m : Mem) (src len : Nat) :
    (readBytes m src len).length = len := by
  simp [readBytes]

private theorem readBytes_concat {m : Mem} {ptr n1 n2 : Nat} :
    readBytes m ptr (n1 + n2) = readBytes m ptr n1 ++ readBytes m (ptr + n1) n2 := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.add_assoc]

private theorem readBytes_one {m : Mem} {ptr : Nat} {b : BitVec 8}
    (h : memLoad8 m ptr = .ok b) :
    readBytes m ptr 1 = [b] := by
  unfold memLoad8 at h
  split at h
  · rename_i hlt
    have hb : m[ptr]'hlt = b := Except.ok.inj h
    simp [readBytes, List.range_one, hlt, hb]
  · cases h

private theorem readBytes_replicate {m : Mem} {ptr len : Nat} {b : BitVec 8}
    (h : ∀ k, ptr ≤ k → k < ptr + len → memLoad8 m k = .ok b) :
    readBytes m ptr len = List.replicate len b := by
  have hrb := readBytes_eq_of_memLoad8 (m := m) (src := ptr) (bs := List.replicate len b) (by
    intro i hi
    simp only [List.length_replicate] at hi
    rw [List.getElem_replicate]
    exact h (ptr + i) (by omega) (by omega))
  simpa using hrb

private theorem memLoad8_of_readBytes {m : Mem} {ptr len k : Nat} {bs : Spec.Bytes}
    (hrb : readBytes m ptr len = bs) (hmem : ptr + len ≤ m.size) (hk : k < len) :
    memLoad8 m (ptr + k) = .ok (bs[k]'(by rw [← hrb, readBytes_len]; exact hk)) := by
  have hlt : ptr + k < m.size := by omega
  have hget : bs[k]'(by rw [← hrb, readBytes_len]; exact hk) = m[ptr + k]'hlt := by
    have heq := congrArg (fun l => l[k]?) hrb
    simp only [readBytes, List.getElem?_map, List.getElem?_range hk, Option.map_some, hlt,
      ↓reduceDIte] at heq
    have hpos : bs[k]? = some (bs[k]'(by rw [← hrb, readBytes_len]; exact hk)) :=
      List.getElem?_eq_getElem _
    rw [hpos] at heq
    exact Option.some.inj heq.symm
  simp [memLoad8, hlt, hget]

private theorem memLoad32LE_of_readBytes_eq {m1 m2 : Mem} {dst src n i : Nat}
    (hrb : readBytes m2 dst n = readBytes m1 src n)
    (hsrc : src + n ≤ m1.size) (hdst : dst + n ≤ m2.size)
    (hi : 4 * i + 4 ≤ n) :
    memLoad32LE m2 (dst + 4 * i) = memLoad32LE m1 (src + 4 * i) := by
  have hbyte : ∀ j (hj : j < 4),
      m2[dst + 4 * i + j]'(by omega) = m1[src + 4 * i + j]'(by omega) := by
    intro j hj
    have hk : 4 * i + j < n := by omega
    have heq := congrArg (fun l => l[4 * i + j]?) hrb
    simp only [readBytes, List.getElem?_map, List.getElem?_range hk, Option.map_some] at heq
    have h1 : src + (4 * i + j) < m1.size := by omega
    have h2 : dst + (4 * i + j) < m2.size := by omega
    simp only [h1, h2, ↓reduceDIte] at heq
    have h3 := Option.some.inj heq
    simpa [Nat.add_assoc] using h3
  have hs1 : src + 4 * i + 4 ≤ m1.size := by omega
  have hs2 : dst + 4 * i + 4 ≤ m2.size := by omega
  simp only [memLoad32LE, hs1, hs2, ↓reduceDIte]
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  simp only [Nat.add_zero] at b0
  rw [b0, b1, b2, b3]

private theorem flatMap_take_succ {α β : Type} (f : α → List β) (l : List α) (k : Nat)
    (hk : k < l.length) :
    (l.take (k + 1)).flatMap f = (l.take k).flatMap f ++ f (l[k]'hk) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem slhConstantsOK_preserve_2240 {m m' : Mem}
    (hc : SlhConstantsOK m) (hfr : MemEqOutside m m' 2240 m.size) :
    SlhConstantsOK m' := by
  rcases hc with ⟨⟨hio, h1, h2, h3, h4, h5, h6, h7⟩, hioe, hparams⟩
  have hsz : m.size = m'.size := hfr.size_eq
  have hc0 : ConstantsOK m' := by
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; rw [memLoad32LE_frame hfr (Or.inl (by simp [ADDR_H256]; omega))]; exact h1 i hi
    · intro i hi; rw [memLoad32LE_frame hfr (Or.inl (by simp [ADDR_K256]; omega))]; exact h2 i hi
    · intro i hi; rw [memLoad64LE_frame hfr (Or.inl (by simp [ADDR_H512]; omega))]; exact h3 i hi
    · intro i hi; rw [memLoad64LE_frame hfr (Or.inl (by simp [ADDR_K512]; omega))]; exact h4 i hi
    · intro i hi; rw [memLoad64LE_frame hfr (Or.inl (by simp [ADDR_KECCAK_RC]; omega))]; exact h5 i hi
    · intro i hi; rw [memLoad8_frame hfr (Or.inl (by simp [ADDR_KECCAK_ROT]; omega))]; exact h6 i hi
    · intro i hi; rw [memLoad8_frame hfr (Or.inl (by simp [ADDR_KECCAK_PI_SRC]; omega))]; exact h7 i hi
  refine ⟨hc0, by omega, fun pid hpid => ?_⟩
  have hr := hparams pid hpid
  have hbase : ADDR_PARAMS + pid * PARAM_STRIDE + 80 ≤ 2240 := by
    simp [ADDR_PARAMS, PARAM_STRIDE]; omega
  unfold ParamRowAt at hr ⊢; dsimp only at hr ⊢
  have l32 : ∀ a v, memLoad32LE m a = .ok v → a + 4 ≤ 2240 → memLoad32LE m' a = .ok v := by
    intro a v h ha; rw [memLoad32LE_frame hfr (Or.inl ha)]; exact h
  have l64 : ∀ a v, memLoad64LE m a = .ok v → a + 8 ≤ 2240 → memLoad64LE m' a = .ok v := by
    intro a v h ha; rw [memLoad64LE_frame hfr (Or.inl ha)]; exact h
  exact ⟨
    l32 _ _ hr.1 (by simp [P_OFF_FAMILY]; omega),
    l32 _ _ hr.2.1 (by simp [P_OFF_N]; omega),
    l32 _ _ hr.2.2.1 (by simp [P_OFF_H]; omega),
    l32 _ _ hr.2.2.2.1 (by simp [P_OFF_D]; omega),
    l32 _ _ hr.2.2.2.2.1 (by simp [P_OFF_HP]; omega),
    l32 _ _ hr.2.2.2.2.2.1 (by simp [P_OFF_A]; omega),
    l32 _ _ hr.2.2.2.2.2.2.1 (by simp [P_OFF_K]; omega),
    l32 _ _ hr.2.2.2.2.2.2.2.1 (by simp [P_OFF_M]; omega),
    l32 _ _ hr.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_LEN1]; omega),
    l32 _ _ hr.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_LEN]; omega),
    l32 _ _ hr.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_MD_BYTES]; omega),
    l32 _ _ hr.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_TREE_BYTES]; omega),
    l32 _ _ hr.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_LEAF_BYTES]; omega),
    l32 _ _ hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_SIG_BYTES]; omega),
    l64 _ _ hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_TREE_MASK]; omega),
    l32 _ _ hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_FORS_SIG_BYTES]; omega),
    l32 _ _ hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_XMSS_SIG_BYTES]; omega),
    l32 _ _ hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [P_OFF_LEAF_MASK]; omega)⟩

private theorem bv8_zext32_trunc8 (b : BitVec 8) :
    (b.zeroExtend 32).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem bv64_add_zext32 (a b : Nat) (hb : b < 2 ^ 32) :
    BitVec.ofNat 64 a + (BitVec.ofNat 32 b).zeroExtend 64 = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have hb64 : b < 2 ^ 64 := by omega
  simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb64]

private theorem bv64_shl_3 (n : Nat) (hn : n < 2 ^ 58) :
    (BitVec.ofNat 64 n) <<< ((BitVec.ofNat 64 3).toNat % 64) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  have hn64 : n < 2 ^ 64 := by omega
  have h8n : 8 * n < 2 ^ 64 := by omega
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
    Nat.mod_eq_of_lt h8n]
  rw [show 3 % 2 ^ 64 % 64 = 3 by decide, Nat.shiftLeft_eq]
  omega

private theorem bv32_sub_ofNat {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 32 by omega)]
  omega

private theorem compress_len (st : List (BitVec 32)) (block : Spec.Bytes) :
    (Spec.SHA256.compress st block).length = 8 := by
  simp [Spec.SHA256.compress]

/-- Fold `SHA256.compress` over all complete 64-byte blocks of `acc`. -/
def sha256FoldBlocks (acc : Spec.Bytes) : List (BitVec 32) :=
  (List.range (acc.length / 64)).foldl
    (fun st k => Spec.SHA256.compress st ((acc.drop (64 * k)).take 64))
    Spec.SHA256.H0

theorem sha256FoldBlocks_len (acc : Spec.Bytes) : (sha256FoldBlocks acc).length = 8 := by
  unfold sha256FoldBlocks
  suffices ∀ n (st : List (BitVec 32)), st.length = 8 →
      ((List.range n).foldl (fun s k => Spec.SHA256.compress s ((acc.drop (64 * k)).take 64)) st).length = 8 from
    this (acc.length / 64) Spec.SHA256.H0 (by decide)
  intro n
  induction n with
  | zero => intro st h; simpa using h
  | succ n ih =>
    intro st h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact compress_len _ _

theorem sha256FoldBlocks_nil : sha256FoldBlocks [] = Spec.SHA256.H0 := rfl

private theorem foldl_range_congr {α : Type} (f g : α → Nat → α) (n : Nat) (init : α)
    (h : ∀ st k, k < n → f st k = g st k) :
    (List.range n).foldl f init = (List.range n).foldl g init := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih init (fun st k hk => h st k (by omega)), h _ n (by omega)]

private theorem drop_take_append_left {α : Type} (xs ys : List α) (off len : Nat)
    (h : off + len ≤ xs.length) :
    ((xs ++ ys).drop off).take len = (xs.drop off).take len := by
  rw [List.drop_append, List.take_append_of_le_length]
  rw [List.length_drop]; omega

theorem sha256FoldBlocks_take_full (acc : Spec.Bytes) :
    sha256FoldBlocks (acc.take (acc.length / 64 * 64)) = sha256FoldBlocks acc := by
  unfold sha256FoldBlocks
  have hle : acc.length / 64 * 64 ≤ acc.length := by omega
  have hlen : (acc.take (acc.length / 64 * 64)).length = acc.length / 64 * 64 := by
    rw [List.length_take, Nat.min_eq_left hle]
  have hdiv : (acc.take (acc.length / 64 * 64)).length / 64 = acc.length / 64 := by
    rw [hlen]; omega
  rw [hdiv]
  apply foldl_range_congr
  intro st k hk
  congr 1
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem sha256FoldBlocks_snoc_lt (acc : Spec.Bytes) (b : BitVec 8)
    (h : acc.length % 64 + 1 < 64) :
    sha256FoldBlocks (acc ++ [b]) = sha256FoldBlocks acc ∧
    (acc ++ [b]).drop ((acc ++ [b]).length / 64 * 64) = acc.drop (acc.length / 64 * 64) ++ [b] := by
  have hlen : (acc ++ [b]).length = acc.length + 1 := by simp
  have hdiv : (acc ++ [b]).length / 64 = acc.length / 64 := by rw [hlen]; omega
  constructor
  · unfold sha256FoldBlocks
    rw [hdiv]
    apply foldl_range_congr
    intro st k hk
    congr 1
    exact drop_take_append_left acc [b] (64 * k) 64 (by omega)
  · rw [hdiv, List.drop_append]
    have hsub : acc.length / 64 * 64 - acc.length = 0 := by omega
    rw [hsub, List.drop_zero]

private theorem sha256FoldBlocks_snoc_eq (acc : Spec.Bytes) (b : BitVec 8)
    (h : acc.length % 64 + 1 = 64) :
    sha256FoldBlocks (acc ++ [b]) =
      Spec.SHA256.compress (sha256FoldBlocks acc) (acc.drop (acc.length / 64 * 64) ++ [b]) ∧
    (acc ++ [b]).drop ((acc ++ [b]).length / 64 * 64) = [] := by
  have hlen : (acc ++ [b]).length = acc.length + 1 := by simp
  have hdiv : (acc ++ [b]).length / 64 = acc.length / 64 + 1 := by rw [hlen]; omega
  constructor
  · unfold sha256FoldBlocks
    rw [hdiv, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev :
        (List.range (acc.length / 64)).foldl
          (fun st k => Spec.SHA256.compress st (((acc ++ [b]).drop (64 * k)).take 64))
          Spec.SHA256.H0 =
        (List.range (acc.length / 64)).foldl
          (fun st k => Spec.SHA256.compress st ((acc.drop (64 * k)).take 64))
          Spec.SHA256.H0 := by
      apply foldl_range_congr
      intro st k hk
      congr 1
      exact drop_take_append_left acc [b] (64 * k) 64 (by omega)
    rw [hprev]
    congr 1
    have hmul : 64 * (acc.length / 64) = acc.length / 64 * 64 := Nat.mul_comm _ _
    rw [hmul, List.drop_append]
    have hsub : acc.length / 64 * 64 - acc.length = 0 := by omega
    rw [hsub, List.drop_zero]
    have hblen : (acc.drop (acc.length / 64 * 64) ++ [b]).length = 64 := by
      simp [List.length_drop]; omega
    exact List.take_of_length_le (by omega)
  · rw [List.drop_eq_nil_iff, hlen]
    omega

private theorem sha256_of_foldBlocks_lt (acc : Spec.Bytes) (hrem : acc.length % 64 < 56) :
    Spec.sha256 acc =
      (Spec.SHA256.compress (sha256FoldBlocks acc)
        (acc.drop (acc.length / 64 * 64) ++ [0x80#8] ++
         List.replicate (56 - (acc.length % 64 + 1)) 0#8 ++ Spec.toByte (8 * acc.length) 8)).flatMap
        (fun w => Spec.toByte w.toNat 4) := by
  let q := acc.length / 64
  let rem := acc.length % 64
  let blk := acc.drop (q * 64) ++ [0x80#8] ++ List.replicate (56 - (rem + 1)) 0#8 ++
             Spec.toByte (8 * acc.length) 8
  have hle : q * 64 ≤ acc.length := by omega
  have htakeLen : (acc.take (q * 64)).length = q * 64 := by
    rw [List.length_take, Nat.min_eq_left hle]
  have htoByteLen : (Spec.toByte (8 * acc.length) 8).length = 8 := by simp [Spec.toByte]
  have hzero : (119 - acc.length % 64) % 64 = 56 - (rem + 1) := by omega
  have hpad : Spec.SHA256.pad acc = acc.take (q * 64) ++ blk := by
    unfold Spec.SHA256.pad
    rw [hzero]
    simp only [blk, ← List.append_assoc, List.take_append_drop]
  have hblkLen : blk.length = 64 := by
    simp [blk, List.length_drop, htoByteLen, rem, q]; omega
  have hpadDiv : (Spec.SHA256.pad acc).length / 64 = q + 1 := by
    rw [hpad, List.length_append, htakeLen, hblkLen]; omega
  unfold Spec.SHA256.sha256
  dsimp only
  rw [hpadDiv, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hprev :
      (List.range q).foldl
        (fun st k => Spec.SHA256.compress st (Spec.SHA256.blockAt (Spec.SHA256.pad acc) k))
        Spec.SHA256.H0 = sha256FoldBlocks acc := by
    unfold sha256FoldBlocks
    apply foldl_range_congr
    intro st k hk
    congr 1
    unfold Spec.SHA256.blockAt
    rw [hpad, drop_take_append_left (acc.take (q * 64)) blk (64 * k) 64 (by rw [htakeLen]; omega),
        List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [hprev]
  have hlast : Spec.SHA256.blockAt (Spec.SHA256.pad acc) q = blk := by
    unfold Spec.SHA256.blockAt
    rw [hpad, show 64 * q = (acc.take (q * 64)).length by rw [htakeLen]; omega,
        List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append,
        Nat.sub_self, List.drop_zero, List.take_of_length_le (by omega)]
  rw [hlast]

private theorem sha256_of_foldBlocks_ge (acc : Spec.Bytes) (hrem : ¬(acc.length % 64 < 56)) :
    Spec.sha256 acc =
      (Spec.SHA256.compress
        (Spec.SHA256.compress (sha256FoldBlocks acc)
          (acc.drop (acc.length / 64 * 64) ++ [0x80#8] ++
           List.replicate (64 - (acc.length % 64 + 1)) 0#8))
        (List.replicate 56 0#8 ++ Spec.toByte (8 * acc.length) 8)).flatMap
        (fun w => Spec.toByte w.toNat 4) := by
  let q := acc.length / 64
  let rem := acc.length % 64
  have hrem_lt : rem < 64 := Nat.mod_lt _ (by decide)
  let blk1 := acc.drop (q * 64) ++ [0x80#8] ++ List.replicate (64 - (rem + 1)) 0#8
  let blk2 := List.replicate 56 0#8 ++ Spec.toByte (8 * acc.length) 8
  have hle : q * 64 ≤ acc.length := by omega
  have htakeLen : (acc.take (q * 64)).length = q * 64 := by
    rw [List.length_take, Nat.min_eq_left hle]
  have htoByteLen : (Spec.toByte (8 * acc.length) 8).length = 8 := by simp [Spec.toByte]
  have hzero : (119 - acc.length % 64) % 64 = (64 - (rem + 1)) + 56 := by omega
  have hrep : ∀ a b, List.replicate (a + b) (0#8) = List.replicate a 0#8 ++ List.replicate b 0#8 := by
    intro a b
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]
  have hpad : Spec.SHA256.pad acc = acc.take (q * 64) ++ blk1 ++ blk2 := by
    unfold Spec.SHA256.pad
    rw [hzero, hrep]
    simp only [blk1, blk2, ← List.append_assoc, List.take_append_drop]
  have hblk1Len : blk1.length = 64 := by
    simp [blk1, List.length_drop, rem, q]; omega
  have hblk2Len : blk2.length = 64 := by simp [blk2, htoByteLen]
  have hpadDiv : (Spec.SHA256.pad acc).length / 64 = q + 2 := by
    rw [hpad, List.length_append, List.length_append, htakeLen, hblk1Len, hblk2Len]; omega
  unfold Spec.SHA256.sha256
  dsimp only
  rw [hpadDiv, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hprev :
      (List.range q).foldl
        (fun st k => Spec.SHA256.compress st (Spec.SHA256.blockAt (Spec.SHA256.pad acc) k))
        Spec.SHA256.H0 = sha256FoldBlocks acc := by
    unfold sha256FoldBlocks
    apply foldl_range_congr
    intro st k hk
    congr 1
    unfold Spec.SHA256.blockAt
    rw [hpad, List.append_assoc,
        drop_take_append_left (acc.take (q * 64)) (blk1 ++ blk2) (64 * k) 64 (by rw [htakeLen]; omega),
        List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [hprev]
  have hb1 : Spec.SHA256.blockAt (Spec.SHA256.pad acc) q = blk1 := by
    unfold Spec.SHA256.blockAt
    rw [hpad, List.append_assoc, show 64 * q = (acc.take (q * 64)).length by rw [htakeLen]; omega,
        List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append,
        Nat.sub_self, List.drop_zero, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
  have hb2 : Spec.SHA256.blockAt (Spec.SHA256.pad acc) (q + 1) = blk2 := by
    unfold Spec.SHA256.blockAt
    rw [hpad, show 64 * (q + 1) = (acc.take (q * 64) ++ blk1).length by
          rw [List.length_append, htakeLen, hblk1Len]; omega,
        List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append,
        Nat.sub_self, List.drop_zero, List.take_of_length_le (by omega)]
  rw [hb1, hb2]

/-! ## 2. Streaming SHA-256 State Invariant -/

/-- Memory invariant for an active SHA-256 stream that has absorbed `acc`. -/
def Sha256StreamState (m : Mem) (acc : Spec.Bytes) : Prop :=
  262144 ≤ m.size ∧
  SlhConstantsOK m ∧
  acc.length < 2 ^ 58 ∧
  (∀ i, i < 8 → memLoad32LE m (ADDR_STR_SHA256_H + 4 * i) = .ok (sha256FoldBlocks acc)[i]!) ∧
  readBytes m ADDR_STR_SHA256_BUF (acc.length % 64) = acc.drop (acc.length / 64 * 64) ∧
  memLoad32LE m ADDR_STR_SHA256_BLEN = .ok (BitVec.ofNat 32 (acc.length % 64)) ∧
  memLoad64LE m ADDR_STR_SHA256_TLEN = .ok (BitVec.ofNat 64 acc.length)

theorem Sha256StreamState.frame {m m' : Mem} {acc : Spec.Bytes} {lo hi : Nat}
    (hst : Sha256StreamState m acc) (hfr : MemEqOutside m m' lo hi)
    (hlo : FULL_SCRATCH_BASE ≤ lo)
    (hdisj : hi ≤ 16384 ∨ 16496 ≤ lo) :
    Sha256StreamState m' acc := by
  rcases hst with ⟨hsz, hconst, hlen, hH, hbuf, hblen, htlen⟩
  have hszeq := hfr.size_eq
  have hrem : acc.length % 64 < 64 := Nat.mod_lt _ (by decide)
  refine ⟨by omega, hconst.preserve hfr hlo, hlen, ?_, ?_, ?_, ?_⟩
  · intro i hi8
    rw [memLoad32LE_frame hfr (by simp [ADDR_STR_SHA256_H]; omega)]
    exact hH i hi8
  · rw [readBytes_frame hfr (by simp [ADDR_STR_SHA256_BUF]; omega)]
    exact hbuf
  · rw [memLoad32LE_frame hfr (by simp [ADDR_STR_SHA256_BLEN]; omega)]
    exact hblen
  · rw [memLoad64LE_frame hfr (by simp [ADDR_STR_SHA256_TLEN]; omega)]
    exact htlen

/-! ## 3. Function Lookups in `slhDsaModule` -/

private theorem fn_sha256_stream_init_lookup :
    slhDsaModule.funcs[FN_SHA256_STREAM_INIT]? = some fnSha256StreamInit := rfl

private theorem fn_sha256_stream_update_lookup :
    slhDsaModule.funcs[FN_SHA256_STREAM_UPDATE]? = some fnSha256StreamUpdate := rfl

private theorem fn_sha256_stream_final_lookup :
    slhDsaModule.funcs[FN_SHA256_STREAM_FINAL]? = some fnSha256StreamFinal := rfl

/-! ## 4. `fnSha256StreamInit_verified` (`FN_SHA256_STREAM_INIT`) -/

def sha256StreamInitTrace : List WasmLeak :=
  [.copy ADDR_STR_SHA256_H ADDR_H256 32,
   .store ADDR_STR_SHA256_BLEN 4,
   .store ADDR_STR_SHA256_TLEN 8]

theorem fnSha256StreamInit_verified (m : Mem)
    (hsz : 262144 ≤ m.size)
    (hconst : SlhConstantsOK m) :
    ∃ m',
      (∀ stk locs, Steps slhDsaModule
        { stack := stk, locals := locs, mem := m }
        [.call FN_SHA256_STREAM_INIT] .normal
        { stack := stk, locals := locs, mem := m' }
        sha256StreamInitTrace) ∧
      Sha256StreamState m' [] ∧
      m'.size = m.size ∧
      MemEqOutside m m' 16384 16496 := by
  obtain ⟨m1, hcopy, hsz1, hfr1, hrb1⟩ := memCopy_ok (m := m)
    (dst := ADDR_STR_SHA256_H) (src := ADDR_H256) (len := 32)
    (by simp [ADDR_H256]; omega) (by simp [ADDR_STR_SHA256_H]; omega)
  obtain ⟨m2, hst2, hsz2, hfr2, hld2⟩ := memStore32LE_ok (m := m1)
    (addr := ADDR_STR_SHA256_BLEN) (v := BitVec.ofNat 32 0)
    (by simp [ADDR_STR_SHA256_BLEN]; omega)
  obtain ⟨m3, hst3, hsz3, hfr3, hld3⟩ := memStore64LE_ok (m := m2)
    (addr := ADDR_STR_SHA256_TLEN) (v := BitVec.ofNat 64 0)
    (by simp [ADDR_STR_SHA256_TLEN]; omega)
  have hfr_all : MemEqOutside m m3 16384 16496 :=
    memEqOutside_trans (memEqOutside_mono (by simp [ADDR_STR_SHA256_H]) (by simp [ADDR_STR_SHA256_H]) hfr1) <|
    memEqOutside_trans (memEqOutside_mono (by simp [ADDR_STR_SHA256_BLEN]) (by simp [ADDR_STR_SHA256_BLEN]) hfr2)
      (memEqOutside_mono (by simp [ADDR_STR_SHA256_TLEN]) (by simp [ADDR_STR_SHA256_TLEN]) hfr3)
  have hbody : Steps slhDsaModule { stack := [], locals := #[], mem := m }
      fnSha256StreamInit.body .normal { stack := [], locals := #[], mem := m3 }
      sha256StreamInitTrace := by
    unfold fnSha256StreamInit sha256StreamInitTrace
    dsimp only
    apply step_u32; apply step_u32; apply step_u32
    apply step_memoryCopyNat (by decide) (by decide) (by decide) hcopy
    apply step_u32; apply step_u32
    apply step_i32Store0 (by decide) hst2
    apply step_u32; apply step_u64
    apply step_i64Store0 (by decide) hst3
    exact steps_nil _ _
  have hstate : Sha256StreamState m3 [] := by
    refine ⟨by omega, hconst.preserve hfr_all (by simp [FULL_SCRATCH_BASE]), by decide, ?_, ?_, ?_, ?_⟩
    · intro i hi8
      rw [memLoad32LE_frame hfr3 (Or.inl (by simp [ADDR_STR_SHA256_H, ADDR_STR_SHA256_TLEN]; omega)),
          memLoad32LE_frame hfr2 (Or.inl (by simp [ADDR_STR_SHA256_H, ADDR_STR_SHA256_BLEN]; omega)),
          memLoad32LE_of_readBytes_eq hrb1 (by simp [ADDR_H256]; omega) (by simp [ADDR_STR_SHA256_H]; omega) (by omega)]
      simpa [sha256FoldBlocks_nil] using hconst.1.2.1 i hi8
    · simp [readBytes]
    · rw [memLoad32LE_frame hfr3 (Or.inl (by simp [ADDR_STR_SHA256_BLEN, ADDR_STR_SHA256_TLEN]))]
      simpa using hld2
    · simpa using hld3
  refine ⟨m3, fun stk locs => ?_, hstate, by omega, hfr_all⟩
  have hcall := steps_call_void (mod := slhDsaModule) (fIdx := FN_SHA256_STREAM_INIT)
    (fn := fnSha256StreamInit) (args := []) (stk := stk) (locs := locs) (mem := m)
    (calleeSt := { stack := [], locals := #[], mem := m3 })
    fn_sha256_stream_init_lookup rfl rfl rfl (Or.inl rfl) hbody
  simpa using hcall

/-! ## 5. `fnSha256StreamUpdate_verified` (`FN_SHA256_STREAM_UPDATE`) -/

def sha256StreamUpdateStepTrace (blen0 ptr k : Nat) : List WasmLeak :=
  let blen := (blen0 + k) % 64
  [.load (ptr + k) 1, .store (ADDR_STR_SHA256_BUF + blen) 1] ++
  if blen + 1 = 64 then
    .br true :: .copy ADDR_ST256 ADDR_STR_SHA256_H 32 ::
    ProofSha256.sha256CompressTrace ADDR_STR_SHA256_BUF ++
    [.copy ADDR_STR_SHA256_H ADDR_ST256 32]
  else
    [.br false]

def sha256StreamUpdateTrace (blen0 ptr len : Nat) : List WasmLeak :=
  [.load ADDR_STR_SHA256_TLEN 8, .store ADDR_STR_SHA256_TLEN 8, .load ADDR_STR_SHA256_BLEN 4] ++
  wasmForTrace len (sha256StreamUpdateStepTrace blen0 ptr) ++
  [.store ADDR_STR_SHA256_BLEN 4]

private theorem sha256_stream_update_init_locals (ptr len : Nat) :
    ([Val.i32 (BitVec.ofNat 32 ptr), Val.i32 (BitVec.ofNat 32 len)] ++
      fnSha256StreamUpdate.locals.map defaultVal).toArray =
    #[.i32 (BitVec.ofNat 32 ptr), .i32 (BitVec.ofNat 32 len), .i32 0#32, .i32 0#32] := rfl

theorem fnSha256StreamUpdate_verified (ptr len : Nat)
    (hptrBound : ptr + len < 2 ^ 32)
    (hdisj : ptr + len ≤ 4096 ∨ 16496 ≤ ptr)
    (m : Mem) (acc chunk : Spec.Bytes)
    (hmem : ptr + len ≤ m.size)
    (hlen : acc.length + len < 2 ^ 58)
    (hchunk : readBytes m ptr len = chunk)
    (hst : Sha256StreamState m acc) :
    ∃ m',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 len) :: .i32 (BitVec.ofNat 32 ptr) :: stk,
          locals := locs, mem := m }
        [.call FN_SHA256_STREAM_UPDATE] .normal
        { stack := stk, locals := locs, mem := m' }
        (sha256StreamUpdateTrace (acc.length % 64) ptr len)) ∧
      Sha256StreamState m' (acc ++ chunk) ∧
      m'.size = m.size ∧
      MemEqOutside m m' 4096 16496 := by
  rcases hst with ⟨hsz, hconst, haccLen, hH0, hbuf0, hblen0, htlen0⟩
  have hchunkLen : chunk.length = len := by rw [← hchunk, readBytes_len]
  let initLocs : Array Val :=
    #[.i32 (BitVec.ofNat 32 ptr), .i32 (BitVec.ofNat 32 len), .i32 0#32, .i32 0#32]
  -- Step 1: Update TLEN and load BLEN into local 3
  obtain ⟨m1, hst1, hsz1, hfr1, hld1⟩ := memStore64LE_ok (m := m)
    (addr := ADDR_STR_SHA256_TLEN) (v := BitVec.ofNat 64 (acc.length + len))
    (by simp [ADDR_STR_SHA256_TLEN]; omega)
  have hblen1 : memLoad32LE m1 ADDR_STR_SHA256_BLEN = .ok (BitVec.ofNat 32 (acc.length % 64)) := by
    rw [memLoad32LE_frame hfr1 (Or.inl (by simp [ADDR_STR_SHA256_BLEN, ADDR_STR_SHA256_TLEN]))]
    exact hblen0
  let locs1 : Array Val := initLocs.set! 3 (.i32 (BitVec.ofNat 32 (acc.length % 64)))
  have hpre : Steps slhDsaModule { stack := [], locals := initLocs, mem := m }
      [u32 ADDR_STR_SHA256_TLEN,
       u32 ADDR_STR_SHA256_TLEN, .i64Load 0,
       .localGet 1, .i64ExtendI32U, .i64Add, .i64Store 0,
       u32 ADDR_STR_SHA256_BLEN, .i32Load 0, .localSet 3]
      .normal { stack := [], locals := locs1, mem := m1 }
      [.load ADDR_STR_SHA256_TLEN 8, .store ADDR_STR_SHA256_TLEN 8, .load ADDR_STR_SHA256_BLEN 4] := by
    apply step_u32; apply step_u32
    apply step_i64Load0 (by decide) htlen0
    apply step_localGet (by rfl)
    apply step_i64ExtendI32U
    apply step_i64Add
    rw [bv64_add_zext32 acc.length len (by omega)]
    apply step_i64Store0 (by decide) hst1
    apply step_u32
    apply step_i32Load0 (by decide) hblen1
    apply step_localSet (by simp [initLocs])
    exact steps_nil _ _
  -- Step 2: Main byte loop over k = 0 .. len - 1
  let loopBody : List Instr := [
    u32 ADDR_STR_SHA256_BUF, .localGet 3, .i32Add,
    .localGet 0, .localGet 2, .i32Add, .i32Load8U 0, .i32Store8 0,
    .localGet 3, u32 1, .i32Add, .localTee 3,
    u32 64, .i32Eq,
    .ifElse [
      u32 ADDR_ST256, u32 ADDR_STR_SHA256_H, u32 32, .memoryCopy,
      u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS,
      u32 ADDR_STR_SHA256_H, u32 ADDR_ST256, u32 32, .memoryCopy,
      u32 0, .localSet 3
    ] []
  ]
  let Inv : Nat → Array Val → Mem → Prop := fun k locs mem =>
    let acck := acc ++ chunk.take k
    locs.size = 4 ∧
    locs[0]? = some (.i32 (BitVec.ofNat 32 ptr)) ∧
    locs[1]? = some (.i32 (BitVec.ofNat 32 len)) ∧
    locs[3]? = some (.i32 (BitVec.ofNat 32 ((acc.length % 64 + k) % 64))) ∧
    mem.size = m.size ∧
    MemEqOutside m mem 4096 16496 ∧
    memLoad64LE mem ADDR_STR_SHA256_TLEN = .ok (BitVec.ofNat 64 (acc.length + len)) ∧
    (∀ i, i < 8 → memLoad32LE mem (ADDR_STR_SHA256_H + 4 * i) = .ok (sha256FoldBlocks acck)[i]!) ∧
    readBytes mem ADDR_STR_SHA256_BUF (acck.length % 64) = acck.drop (acck.length / 64 * 64)
  have hfr1_all : MemEqOutside m m1 4096 16496 :=
    memEqOutside_mono (by simp [ADDR_STR_SHA256_TLEN]) (by simp [ADDR_STR_SHA256_TLEN]) hfr1
  have hInv0 : Inv 0 (locs1.set! 2 (.i32 (BitVec.ofNat 32 0))) m1 := by
    refine ⟨by simp [locs1, initLocs], ?_, ?_, ?_, hsz1, hfr1_all, hld1, ?_, ?_⟩
    · rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; rfl
    · rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; rfl
    · rw [getElem?_set!_ne (by decide)]
      have hmod : (acc.length % 64 + 0) % 64 = acc.length % 64 := by omega
      rw [hmod]
      exact getElem?_set!_eq (by simp [initLocs])
    · intro i hi8
      have heq : acc ++ chunk.take 0 = acc := by simp
      rw [heq, memLoad32LE_frame hfr1 (Or.inl (by simp [ADDR_STR_SHA256_H, ADDR_STR_SHA256_TLEN]; omega))]
      exact hH0 i hi8
    · have heq : acc ++ chunk.take 0 = acc := by simp
      have hrem : acc.length % 64 < 64 := Nat.mod_lt _ (by decide)
      rw [heq, readBytes_frame hfr1 (Or.inl (by simp [ADDR_STR_SHA256_BUF, ADDR_STR_SHA256_TLEN]; omega))]
      exact hbuf0
  obtain ⟨locs2, m2, hloop, hlsz2, _, hInvEnd⟩ := steps_wasmFor_explicit
    (mod := slhDsaModule) (idx := 2) (bound := [.localGet 1]) (body := loopBody)
    (n := len) (nLocals := 4) (stk := []) (locs := locs1) (mem := m1)
    (by omega) (by decide) (sha256StreamUpdateStepTrace (acc.length % 64) ptr) Inv
    (fun k hk locs mem hinv hlsz => step_localGet hinv.2.2.1 (steps_nil _ _))
    (fun k hk locs mem hinv hlsz hli => by
      rcases hinv with ⟨_, hg0, hg1, hg3, hmsz, hfrm, htlen_k, hH_k, hbuf_k⟩
      let acck := acc ++ chunk.take k
      have hacckLen : acck.length = acc.length + k := by
        simp [acck, List.length_take, hchunkLen, Nat.min_eq_left (by omega : k ≤ len)]
      let blen := (acc.length % 64 + k) % 64
      have hblen_eq : blen = acck.length % 64 := by rw [hacckLen]; omega
      have hblen_lt : blen < 64 := Nat.mod_lt _ (by decide)
      -- Byte k of chunk is at ptr + k in mem
      have hrb_chunk : readBytes mem ptr len = chunk := by
        rw [readBytes_frame hfrm hdisj]; exact hchunk
      have hld_byte := memLoad8_of_readBytes hrb_chunk (by omega) hk
      let b : BitVec 8 := chunk[k]'(by omega)
      have hacck1 : acc ++ chunk.take (k + 1) = acck ++ [b] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k < chunk.length),
            Option.toList_some, ← List.append_assoc]
      -- Store b at ADDR_STR_SHA256_BUF + blen
      obtain ⟨mA, hstA, hszA, hfrA, hldA⟩ := memStore8_ok (m := mem)
        (addr := ADDR_STR_SHA256_BUF + blen) (b := b)
        (by simp [ADDR_STR_SHA256_BUF]; omega)
      have hbufA : readBytes mA ADDR_STR_SHA256_BUF (blen + 1) =
          acck.drop (acck.length / 64 * 64) ++ [b] := by
        rw [readBytes_concat,
            readBytes_frame hfrA (Or.inl (by omega)),
            hblen_eq, hbuf_k, ← hblen_eq, readBytes_one hldA]
      let locsA := locs.set! 3 (.i32 (BitVec.ofNat 32 (blen + 1)))
      have hg0A : locsA[0]? = some (.i32 (BitVec.ofNat 32 ptr)) := by
        rw [getElem?_set!_ne (by decide)]; exact hg0
      have hg1A : locsA[1]? = some (.i32 (BitVec.ofNat 32 len)) := by
        rw [getElem?_set!_ne (by decide)]; exact hg1
      have hg2A : locsA[2]? = some (.i32 (BitVec.ofNat 32 k)) := by
        rw [getElem?_set!_ne (by decide)]; exact hli
      have hfrA_all : MemEqOutside m mA 4096 16496 :=
        memEqOutside_trans hfrm (memEqOutside_mono (by simp [ADDR_STR_SHA256_BUF]; omega)
          (by simp [ADDR_STR_SHA256_BUF]; omega) hfrA)
      have htlenA : memLoad64LE mA ADDR_STR_SHA256_TLEN = .ok (BitVec.ofNat 64 (acc.length + len)) := by
        rw [memLoad64LE_frame hfrA (Or.inr (by simp [ADDR_STR_SHA256_BUF, ADDR_STR_SHA256_TLEN]; omega))]
        exact htlen_k
      have hHA : ∀ i, i < 8 → memLoad32LE mA (ADDR_STR_SHA256_H + 4 * i) = .ok (sha256FoldBlocks acck)[i]! := by
        intro i hi8
        rw [memLoad32LE_frame hfrA (Or.inl (by simp [ADDR_STR_SHA256_H, ADDR_STR_SHA256_BUF]; omega))]
        exact hH_k i hi8
      -- Split on whether the 64-byte buffer is now full
      by_cases hfull : blen + 1 = 64
      · -- Full block: copy H -> ST256, compress BUF, copy ST256 -> H, set blen = 0
        obtain ⟨mB, hcpB, hszB, hfrB, hrbB⟩ := memCopy_ok (m := mA)
          (dst := ADDR_ST256) (src := ADDR_STR_SHA256_H) (len := 32)
          (by simp [ADDR_STR_SHA256_H]; omega) (by simp [ADDR_ST256]; omega)
        have hstB : ProofSha256.StAt mB (sha256FoldBlocks acck) := by
          refine ⟨sha256FoldBlocks_len acck, by simp [ADDR_ST256]; omega, fun i hi8 => ?_⟩
          rw [memLoad32LE_of_readBytes_eq hrbB (by simp [ADDR_STR_SHA256_H]; omega)
                (by simp [ADDR_ST256]; omega) (by omega)]
          exact hHA i hi8
        have hconstB : ConstantsOK mB :=
          (hconst.preserve (memEqOutside_trans hfrA_all
            (memEqOutside_mono (by simp [ADDR_ST256]) (by simp [ADDR_ST256]) hfrB))
            (by simp [FULL_SCRATCH_BASE])).1
        have hblkB : readBytes mB ADDR_STR_SHA256_BUF 64 = acck.drop (acck.length / 64 * 64) ++ [b] := by
          rw [readBytes_frame hfrB (Or.inr (by simp [ADDR_ST256, ADDR_STR_SHA256_BUF]))]
          have h64 : readBytes mA ADDR_STR_SHA256_BUF 64 = readBytes mA ADDR_STR_SHA256_BUF (blen + 1) := by
            rw [hfull]
          rw [h64]; exact hbufA
        have hblkLen : (acck.drop (acck.length / 64 * 64) ++ [b]).length = 64 := by
          simp [List.length_drop]; omega
        obtain ⟨mC, hcompC, hstC, hszC, hfrC⟩ := slh_sha256_compress ADDR_STR_SHA256_BUF
          (by decide) (by decide) mB (sha256FoldBlocks acck) (acck.drop (acck.length / 64 * 64) ++ [b])
          hconstB hstB hblkLen hblkB (by simp [ADDR_STR_SHA256_BUF]; omega)
        obtain ⟨mD, hcpD, hszD, hfrD, hrbD⟩ := memCopy_ok (m := mC)
          (dst := ADDR_STR_SHA256_H) (src := ADDR_ST256) (len := 32)
          (by simp [ADDR_ST256]; omega) (by simp [ADDR_STR_SHA256_H]; omega)
        have hfrD_all : MemEqOutside m mD 4096 16496 :=
          memEqOutside_trans hfrA_all <|
          memEqOutside_trans (memEqOutside_mono (by simp [ADDR_ST256]) (by simp [ADDR_ST256]) hfrB) <|
          memEqOutside_trans (memEqOutside_mono (by simp [ADDR_ST256]) (by simp [ADDR_TAIL256]) hfrC)
            (memEqOutside_mono (by simp [ADDR_STR_SHA256_H]) (by simp [ADDR_STR_SHA256_H]) hfrD)
        let locsD := locsA.set! 3 (.i32 (BitVec.ofNat 32 0))
        obtain ⟨hfold_eq, hdrop_eq⟩ := sha256FoldBlocks_snoc_eq acck b (by omega)
        have hmod_next : (acc.length % 64 + (k + 1)) % 64 = 0 := by omega
        have hrem_next : (acck ++ [b]).length % 64 = 0 := by simp; omega
        have hstep_full : Steps slhDsaModule { stack := [], locals := locs, mem := mem } loopBody
            .normal { stack := [], locals := locsD, mem := mD }
            (sha256StreamUpdateStepTrace (acc.length % 64) ptr k) := by
          unfold loopBody sha256StreamUpdateStepTrace
          dsimp only
          rw [ite_eq_left hfull]
          apply step_u32; apply step_localGet hg3; apply step_i32Add
          rw [show BitVec.ofNat 32 ADDR_STR_SHA256_BUF + BitVec.ofNat 32 blen =
              BitVec.ofNat 32 (ADDR_STR_SHA256_BUF + blen) by simp [BitVec.ofNat_add]]
          apply step_localGet hg0; apply step_localGet hli; apply step_i32Add
          rw [show BitVec.ofNat 32 ptr + BitVec.ofNat 32 k =
              BitVec.ofNat 32 (ptr + k) by simp [BitVec.ofNat_add]]
          apply step_i32Load8U0 (by omega) hld_byte
          apply step_i32Store80 (by simp [ADDR_STR_SHA256_BUF]; omega) (by rw [bv8_zext32_trunc8]; exact hstA)
          apply step_localGet hg3; apply step_u32; apply step_i32Add
          rw [show BitVec.ofNat 32 blen + BitVec.ofNat 32 1 =
              BitVec.ofNat 32 (blen + 1) by simp [BitVec.ofNat_add]]
          apply step_localTee (by omega)
          apply step_u32; apply step_i32Eq
          have heq64 : (BitVec.ofNat 32 (blen + 1) == BitVec.ofNat 32 64) = true := by
            rw [hfull]; decide
          rw [heq64]; simp only [↓reduceIte]
          apply steps_if_true_normal (by decide)
          have hp1 : Steps slhDsaModule { stack := [], locals := locsA, mem := mA }
              [u32 ADDR_ST256, u32 ADDR_STR_SHA256_H, u32 32, .memoryCopy,
               u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS]
              .normal { stack := [], locals := locsA, mem := mC }
              (.copy ADDR_ST256 ADDR_STR_SHA256_H 32 :: ProofSha256.sha256CompressTrace ADDR_STR_SHA256_BUF) := by
            apply step_u32; apply step_u32; apply step_u32
            apply step_memoryCopyNat (by decide) (by decide) (by decide) hcpB
            apply step_u32
            exact hcompC [] locsA
          have hp2 : Steps slhDsaModule { stack := [], locals := locsA, mem := mC }
              [u32 ADDR_STR_SHA256_H, u32 ADDR_ST256, u32 32, .memoryCopy,
               u32 0, .localSet 3]
              .normal { stack := [], locals := locsD, mem := mD }
              [.copy ADDR_STR_SHA256_H ADDR_ST256 32] := by
            apply step_u32; apply step_u32; apply step_u32
            apply step_memoryCopyNat (by decide) (by decide) (by decide) hcpD
            apply step_u32
            apply step_localSet (by simp [locsA, hlsz])
            exact steps_nil _ _
          simpa only [List.cons_append, List.nil_append, List.append_eq] using steps_append hp1 hp2
        refine ⟨locsD, mD, hstep_full, by simp [locsD, locsA, hlsz], ?_,
          by simp [locsD, locsA, hlsz], ?_, ?_, ?_, by omega, hfrD_all, ?_, ?_, ?_⟩
        · rw [getElem?_set!_ne (by decide)]; exact hg2A
        · rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg0A
        · rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg1A
        · rw [getElem?_set!_ne (by decide), hmod_next]; exact getElem?_set!_eq (by simp [locsA, hlsz])
        · rw [memLoad64LE_frame hfrD (Or.inr (by simp [ADDR_STR_SHA256_H, ADDR_STR_SHA256_TLEN])),
              memLoad64LE_frame hfrC (Or.inr (by simp [ADDR_TAIL256, ADDR_STR_SHA256_TLEN])),
              memLoad64LE_frame hfrB (Or.inr (by simp [ADDR_ST256, ADDR_STR_SHA256_TLEN]))]
          exact htlenA
        · intro i hi8
          rw [hacck1, hfold_eq,
              memLoad32LE_of_readBytes_eq hrbD (by simp [ADDR_ST256]; omega)
                (by simp [ADDR_STR_SHA256_H]; omega) (by omega)]
          exact hstC.2.2 i hi8
        · rw [hacck1, hrem_next, hdrop_eq]; simp [readBytes]
      · -- Not full: buffer length increments by 1, no compression
        have hlt64 : blen + 1 < 64 := by omega
        obtain ⟨hfold_eq, hdrop_eq⟩ := sha256FoldBlocks_snoc_lt acck b (by omega)
        have hmod_next : (acc.length % 64 + (k + 1)) % 64 = blen + 1 := by omega
        have hrem_next : (acck ++ [b]).length % 64 = blen + 1 := by simp; omega
        have hneq : (BitVec.ofNat 32 (blen + 1) == BitVec.ofNat 32 64) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show blen + 1 < 2 ^ 32 by omega)] at this
          omega
        have hstep_nf : Steps slhDsaModule { stack := [], locals := locs, mem := mem } loopBody
            .normal { stack := [], locals := locsA, mem := mA }
            (sha256StreamUpdateStepTrace (acc.length % 64) ptr k) := by
          unfold loopBody sha256StreamUpdateStepTrace
          dsimp only
          rw [ite_eq_right hfull]
          apply step_u32; apply step_localGet hg3; apply step_i32Add
          rw [show BitVec.ofNat 32 ADDR_STR_SHA256_BUF + BitVec.ofNat 32 blen =
              BitVec.ofNat 32 (ADDR_STR_SHA256_BUF + blen) by simp [BitVec.ofNat_add]]
          apply step_localGet hg0; apply step_localGet hli; apply step_i32Add
          rw [show BitVec.ofNat 32 ptr + BitVec.ofNat 32 k =
              BitVec.ofNat 32 (ptr + k) by simp [BitVec.ofNat_add]]
          apply step_i32Load8U0 (by omega) hld_byte
          apply step_i32Store80 (by simp [ADDR_STR_SHA256_BUF]; omega) (by rw [bv8_zext32_trunc8]; exact hstA)
          apply step_localGet hg3; apply step_u32; apply step_i32Add
          rw [show BitVec.ofNat 32 blen + BitVec.ofNat 32 1 =
              BitVec.ofNat 32 (blen + 1) by simp [BitVec.ofNat_add]]
          apply step_localTee (by omega)
          apply step_u32; apply step_i32Eq
          simp only [hneq, Bool.false_eq_true, ↓reduceIte]
          apply steps_if_false_normal
          exact steps_nil _ _
        refine ⟨locsA, mA, hstep_nf, by simp [locsA, hlsz], hg2A,
          by simp [locsA, hlsz],
          by rw [getElem?_set!_ne (by decide)]; exact hg0A,
          by rw [getElem?_set!_ne (by decide)]; exact hg1A, ?_, by omega, hfrA_all, htlenA, ?_, ?_⟩
        · rw [getElem?_set!_ne (by decide), hmod_next]; exact getElem?_set!_eq (by omega)
        · intro i hi8; rw [hacck1, hfold_eq]; exact hHA i hi8
        · rw [hacck1, hrem_next, hdrop_eq]; exact hbufA)
    (by simp [locs1, initLocs]) hInv0
  -- Step 3: Store updated BLEN back to memory
  rcases hInvEnd with ⟨_, _, _, hg3_2, hsz2, hfr2, htlen2, hH2, hbuf2⟩
  have htake_all : chunk.take len = chunk := List.take_of_length_le (by omega)
  have hmod_end : (acc.length % 64 + len) % 64 = (acc ++ chunk).length % 64 := by
    rw [List.length_append, hchunkLen]; omega
  obtain ⟨m3, hst3, hsz3, hfr3, hld3⟩ := memStore32LE_ok (m := m2)
    (addr := ADDR_STR_SHA256_BLEN) (v := BitVec.ofNat 32 ((acc ++ chunk).length % 64))
    (by simp [ADDR_STR_SHA256_BLEN]; omega)
  have hpost : Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
      [u32 ADDR_STR_SHA256_BLEN, .localGet 3, .i32Store 0]
      .normal { stack := [], locals := locs2, mem := m3 }
      [.store ADDR_STR_SHA256_BLEN 4] := by
    apply step_u32
    apply step_localGet (by rw [hmod_end] at hg3_2; exact hg3_2)
    apply step_i32Store0 (by decide) hst3
    exact steps_nil _ _
  have hfr_all : MemEqOutside m m3 4096 16496 :=
    memEqOutside_trans hfr2 (memEqOutside_mono (by simp [ADDR_STR_SHA256_BLEN])
      (by simp [ADDR_STR_SHA256_BLEN]) hfr3)
  have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := m }
      fnSha256StreamUpdate.body .normal { stack := [], locals := locs2, mem := m3 }
      (sha256StreamUpdateTrace (acc.length % 64) ptr len) := by
    have h12 := steps_append hpre hloop
    have h123 := steps_append h12 hpost
    simpa only [fnSha256StreamUpdate, sha256StreamUpdateTrace, loopBody, List.append_assoc] using h123
  have hstate : Sha256StreamState m3 (acc ++ chunk) := by
    have hrem : (acc ++ chunk).length % 64 < 64 := Nat.mod_lt _ (by decide)
    refine ⟨by omega, hconst.preserve hfr_all (by simp [FULL_SCRATCH_BASE]),
      by simp [hchunkLen]; omega, ?_, ?_, ?_, ?_⟩
    · intro i hi8
      rw [memLoad32LE_frame hfr3 (Or.inl (by simp [ADDR_STR_SHA256_H, ADDR_STR_SHA256_BLEN]; omega))]
      simpa [htake_all] using hH2 i hi8
    · rw [readBytes_frame hfr3 (Or.inl (by simp [ADDR_STR_SHA256_BUF, ADDR_STR_SHA256_BLEN]; omega))]
      simpa [htake_all] using hbuf2
    · exact hld3
    · rw [memLoad64LE_frame hfr3 (Or.inr (by simp [ADDR_STR_SHA256_BLEN, ADDR_STR_SHA256_TLEN]))]
      simpa [List.length_append, hchunkLen] using htlen2
  refine ⟨m3, fun stk locs => ?_, hstate, by omega, hfr_all⟩
  have hinit := sha256_stream_update_init_locals ptr len
  have hcall := steps_call_void (mod := slhDsaModule) (fIdx := FN_SHA256_STREAM_UPDATE)
    (fn := fnSha256StreamUpdate)
    (args := [.i32 (BitVec.ofNat 32 ptr), .i32 (BitVec.ofNat 32 len)])
    (stk := stk) (locs := locs) (mem := m)
    (calleeSt := { stack := [], locals := locs2, mem := m3 })
    fn_sha256_stream_update_lookup rfl rfl rfl (Or.inl rfl) (by rw [hinit]; exact hbody)
  simpa using hcall

/-! ## 6. `fnSha256StreamFinal_verified` (`FN_SHA256_STREAM_FINAL`) -/

def sha256StreamFinalTrace (rem outPtr : Nat) : List WasmLeak :=
  [.load ADDR_STR_SHA256_BLEN 4,
   .load ADDR_STR_SHA256_TLEN 8,
   .copy ADDR_ST256 ADDR_STR_SHA256_H 32,
   .store (ADDR_STR_SHA256_BUF + rem) 1] ++
  (if rem < 56 then
    [.br false,
     .fill (ADDR_STR_SHA256_BUF + (rem + 1)) (56 - (rem + 1))]
   else
    [.br true,
     .fill (ADDR_STR_SHA256_BUF + (rem + 1)) (64 - (rem + 1))] ++
    ProofSha256.sha256CompressTrace ADDR_STR_SHA256_BUF ++
    [.fill ADDR_STR_SHA256_BUF 56]) ++
  ProofSha256.storeBE64Trace (ADDR_STR_SHA256_BUF + 56) ++
  ProofSha256.sha256CompressTrace ADDR_STR_SHA256_BUF ++
  wasmForTrace 8 (fun k => .load (ADDR_ST256 + 4 * k) 4 :: ProofSha256.storeBE32Trace (outPtr + 4 * k))

private theorem sha256_stream_final_init_locals (outPtr : Nat) :
    ([Val.i32 (BitVec.ofNat 32 outPtr)] ++ fnSha256StreamFinal.locals.map defaultVal).toArray =
    #[.i32 (BitVec.ofNat 32 outPtr), .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i64 0#64] := rfl

theorem fnSha256StreamFinal_verified (outPtr : Nat)
    (hOutBound : outPtr + 32 < 2 ^ 32)
    (hOutDisj : (2240 ≤ outPtr ∧ outPtr + 32 ≤ 4096) ∨ 16496 ≤ outPtr)
    (m : Mem) (acc : Spec.Bytes)
    (hOutMem : outPtr + 32 ≤ m.size)
    (hst : Sha256StreamState m acc) :
    ∃ m',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: stk, locals := locs, mem := m }
        [.call FN_SHA256_STREAM_FINAL] .normal
        { stack := stk, locals := locs, mem := m' }
        (sha256StreamFinalTrace (acc.length % 64) outPtr)) ∧
      readBytes m' outPtr 32 = Spec.sha256 acc ∧
      SlhConstantsOK m' ∧
      m'.size = m.size ∧
      MemEqOutside2 m m' 4096 16496 outPtr (outPtr + 32) := by
  rcases hst with ⟨hsz, hconst, haccLen, hH0, hbuf0, hblen0, htlen0⟩
  let rem := acc.length % 64
  have hrem_lt : rem < 64 := Nat.mod_lt _ (by decide)
  let initLocs : Array Val :=
    #[.i32 (BitVec.ofNat 32 outPtr), .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i64 0#64]
  -- Step 1: Load blen, bits = tlen << 3, copy H -> ST256, store 0x80 at BUF + rem, blen := rem + 1
  obtain ⟨m1, hcp1, hsz1, hfr1, hrb1⟩ := memCopy_ok (m := m)
    (dst := ADDR_ST256) (src := ADDR_STR_SHA256_H) (len := 32)
    (by simp [ADDR_STR_SHA256_H]; omega) (by simp [ADDR_ST256]; omega)
  obtain ⟨m2, hst2, hsz2, hfr2, hld2⟩ := memStore8_ok (m := m1)
    (addr := ADDR_STR_SHA256_BUF + rem) (b := 0x80#8)
    (by simp [ADDR_STR_SHA256_BUF]; omega)
  let locs1 : Array Val :=
    ((initLocs.set! 1 (.i32 (BitVec.ofNat 32 rem))).set! 5 (.i64 (BitVec.ofNat 64 (8 * acc.length)))).set!
      1 (.i32 (BitVec.ofNat 32 (rem + 1)))
  have hstep1 : Steps slhDsaModule { stack := [], locals := initLocs, mem := m }
      [u32 ADDR_STR_SHA256_BLEN, .i32Load 0, .localSet 1,
       u32 ADDR_STR_SHA256_TLEN, .i64Load 0, u64 3, .i64Shl, .localSet 5,
       u32 ADDR_ST256, u32 ADDR_STR_SHA256_H, u32 32, .memoryCopy,
       u32 ADDR_STR_SHA256_BUF, .localGet 1, .i32Add, u32 0x80, .i32Store8 0,
       .localGet 1, u32 1, .i32Add, .localSet 1]
      .normal { stack := [], locals := locs1, mem := m2 }
      [.load ADDR_STR_SHA256_BLEN 4, .load ADDR_STR_SHA256_TLEN 8,
       .copy ADDR_ST256 ADDR_STR_SHA256_H 32, .store (ADDR_STR_SHA256_BUF + rem) 1] := by
    apply step_u32
    apply step_i32Load0 (by decide) hblen0
    apply step_localSet (by simp [initLocs])
    apply step_u32
    apply step_i64Load0 (by decide) htlen0
    apply step_u64; apply step_i64Shl
    rw [bv64_shl_3 acc.length haccLen]
    apply step_localSet (by simp [initLocs])
    apply step_u32; apply step_u32; apply step_u32
    apply step_memoryCopyNat (by decide) (by decide) (by decide) hcp1
    apply step_u32
    apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact getElem?_set!_eq (by simp [initLocs]))
    apply step_i32Add
    rw [show BitVec.ofNat 32 ADDR_STR_SHA256_BUF + BitVec.ofNat 32 rem =
        BitVec.ofNat 32 (ADDR_STR_SHA256_BUF + rem) by simp [BitVec.ofNat_add]]
    apply step_u32
    apply step_i32Store80 (by simp [ADDR_STR_SHA256_BUF]; omega) hst2
    apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact getElem?_set!_eq (by simp [initLocs]))
    apply step_u32; apply step_i32Add
    rw [show BitVec.ofNat 32 rem + BitVec.ofNat 32 1 =
        BitVec.ofNat 32 (rem + 1) by simp [BitVec.ofNat_add]]
    apply step_localSet (by simp [initLocs])
    exact steps_nil _ _
  have hst2_at : ProofSha256.StAt m2 (sha256FoldBlocks acc) := by
    refine ⟨sha256FoldBlocks_len acc, by simp [ADDR_ST256]; omega, fun i hi8 => ?_⟩
    rw [memLoad32LE_frame hfr2 (Or.inl (by simp [ADDR_ST256, ADDR_STR_SHA256_BUF]; omega)),
        memLoad32LE_of_readBytes_eq hrb1 (by simp [ADDR_STR_SHA256_H]; omega)
          (by simp [ADDR_ST256]; omega) (by omega)]
    exact hH0 i hi8
  have htail1 : readBytes m2 ADDR_STR_SHA256_BUF (rem + 1) =
      acc.drop (acc.length / 64 * 64) ++ [0x80#8] := by
    rw [readBytes_concat,
        readBytes_frame hfr2 (Or.inl (by omega)),
        readBytes_frame hfr1 (Or.inr (by simp [ADDR_ST256, ADDR_STR_SHA256_BUF])),
        hbuf0, readBytes_one hld2]
  have hfr_to2 : MemEqOutside m m2 4096 16496 :=
    memEqOutside_trans (memEqOutside_mono (by simp [ADDR_ST256]) (by simp [ADDR_ST256]) hfr1)
      (memEqOutside_mono (by simp [ADDR_STR_SHA256_BUF]; omega)
        (by simp [ADDR_STR_SHA256_BUF]; omega) hfr2)
  have hg0_1 : locs1[0]? = some (.i32 (BitVec.ofNat 32 outPtr)) := by
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; rfl
  have hg1_1 : locs1[1]? = some (.i32 (BitVec.ofNat 32 (rem + 1))) :=
    getElem?_set!_eq (by simp [initLocs])
  have hg5_1 : locs1[5]? = some (.i64 (BitVec.ofNat 64 (8 * acc.length))) := by
    rw [getElem?_set!_ne (by decide)]; exact getElem?_set!_eq (by simp [initLocs])
  -- Step 2: Padding zero-fill (1 or 2 blocks), BE64 bit-length store, and final compression(s)
  let tail1 := acc.drop (acc.length / 64 * 64) ++ [0x80#8]
  let stFinal : List (BitVec 32) :=
    if rem < 56 then
      Spec.SHA256.compress (sha256FoldBlocks acc)
        (tail1 ++ List.replicate (56 - (rem + 1)) 0#8 ++ Spec.toByte (8 * acc.length) 8)
    else
      Spec.SHA256.compress
        (Spec.SHA256.compress (sha256FoldBlocks acc) (tail1 ++ List.replicate (64 - (rem + 1)) 0#8))
        (List.replicate 56 0#8 ++ Spec.toByte (8 * acc.length) 8)
  have hstep2 : ∃ locs4 m4,
      Steps slhDsaModule { stack := [], locals := locs1, mem := m2 }
        ([.localGet 1, u32 56, .i32GtU,
          .ifElse [
            u32 ADDR_STR_SHA256_BUF, .localGet 1, .i32Add,
            u32 0, u32 64, .localGet 1, .i32Sub, .memoryFill,
            u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS,
            u32 0, .localSet 1
          ] [],
          u32 ADDR_STR_SHA256_BUF, .localGet 1, .i32Add,
          u32 0, u32 56, .localGet 1, .i32Sub, .memoryFill,
          u32 (ADDR_STR_SHA256_BUF + 56), .localSet 4] ++
         storeBE64 4 5 ++
         [u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS])
        .normal { stack := [], locals := locs4, mem := m4 }
        ((if rem < 56 then
            [.br false, .fill (ADDR_STR_SHA256_BUF + (rem + 1)) (56 - (rem + 1))]
          else
            [.br true, .fill (ADDR_STR_SHA256_BUF + (rem + 1)) (64 - (rem + 1))] ++
            ProofSha256.sha256CompressTrace ADDR_STR_SHA256_BUF ++
            [.fill ADDR_STR_SHA256_BUF 56]) ++
         ProofSha256.storeBE64Trace (ADDR_STR_SHA256_BUF + 56) ++
         ProofSha256.sha256CompressTrace ADDR_STR_SHA256_BUF) ∧
      locs4.size = 6 ∧
      locs4[0]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
      m4.size = m.size ∧
      MemEqOutside m2 m4 4096 16496 ∧
      ProofSha256.StAt m4 stFinal := by
    by_cases hrem : rem < 56
    · -- Single final block
      have hgt : ¬((BitVec.ofNat 32 (rem + 1)).toNat > (BitVec.ofNat 32 56).toNat) := by
        rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)]; omega
      obtain ⟨m3, hfl3, hsz3, hfr3, hz3⟩ := memFill_ok (m := m2)
        (dst := ADDR_STR_SHA256_BUF + (rem + 1)) (b := 0#8) (len := 56 - (rem + 1))
        (by simp [ADDR_STR_SHA256_BUF]; omega)
      let locs3 := locs1.set! 4 (.i32 (BitVec.ofNat 32 (ADDR_STR_SHA256_BUF + 56)))
      have hg4_3 : locs3[4]? = some (.i32 (BitVec.ofNat 32 (ADDR_STR_SHA256_BUF + 56))) :=
        getElem?_set!_eq (by simp [locs1, initLocs])
      have hg5_3 : locs3[5]? = some (.i64 (BitVec.ofNat 64 (8 * acc.length))) := by
        rw [getElem?_set!_ne (by decide)]; exact hg5_1
      obtain ⟨m4a, hbe4, hsz4a, hfr4a, hrb4a⟩ := steps_storeBE64 (mod := slhDsaModule)
        (ptrLoc := 4) (valLoc := 5) (ptr := ADDR_STR_SHA256_BUF + 56) (stk := [])
        (locs := locs3) (mem := m3) (w := BitVec.ofNat 64 (8 * acc.length))
        (by decide) (by simp [ADDR_STR_SHA256_BUF]; omega) hg4_3 hg5_3
      have hw_nat : (BitVec.ofNat 64 (8 * acc.length)).toNat = 8 * acc.length := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * acc.length < 2 ^ 64 by omega)]
      have hfr2_4a : MemEqOutside m2 m4a 4096 16496 :=
        memEqOutside_trans (memEqOutside_mono (by simp [ADDR_STR_SHA256_BUF]; omega)
          (by simp [ADDR_STR_SHA256_BUF]; omega) hfr3)
          (memEqOutside_mono (by simp [ADDR_STR_SHA256_BUF]) (by simp [ADDR_STR_SHA256_BUF]) hfr4a)
      have hconst4a : ConstantsOK m4a :=
        (hconst.preserve (memEqOutside_trans hfr_to2 hfr2_4a) (by simp [FULL_SCRATCH_BASE])).1
      have hst4a : ProofSha256.StAt m4a (sha256FoldBlocks acc) := by
        refine ⟨hst2_at.1, by simp [ADDR_ST256]; omega, fun i hi8 => ?_⟩
        rw [memLoad32LE_frame hfr4a (Or.inl (by simp [ADDR_ST256, ADDR_STR_SHA256_BUF]; omega)),
            memLoad32LE_frame hfr3 (Or.inl (by simp [ADDR_ST256, ADDR_STR_SHA256_BUF]; omega))]
        exact hst2_at.2.2 i hi8
      let blk := tail1 ++ List.replicate (56 - (rem + 1)) 0#8 ++ Spec.toByte (8 * acc.length) 8
      have hblk_rb : readBytes m4a ADDR_STR_SHA256_BUF 64 = blk := by
        rw [show (64 : Nat) = 56 + 8 by decide, readBytes_concat, hrb4a, hw_nat,
            show (56 : Nat) = (rem + 1) + (56 - (rem + 1)) by omega, readBytes_concat,
            readBytes_frame hfr4a (Or.inl (by simp [ADDR_STR_SHA256_BUF]; omega)),
            readBytes_frame hfr4a (Or.inl (by simp [ADDR_STR_SHA256_BUF]; omega)),
            readBytes_frame hfr3 (Or.inl (by omega)),
            htail1, readBytes_replicate hz3]
      have hblk_len : blk.length = 64 := by
        simp [blk, tail1, List.length_drop, Spec.toByte, rem]; omega
      obtain ⟨m4, hcomp4, hst4, hsz4, hfr4⟩ := slh_sha256_compress ADDR_STR_SHA256_BUF
        (by decide) (by decide) m4a (sha256FoldBlocks acc) blk
        hconst4a hst4a hblk_len hblk_rb (by simp [ADDR_STR_SHA256_BUF]; omega)
      have hpA : Steps slhDsaModule { stack := [], locals := locs1, mem := m2 }
          [.localGet 1, u32 56, .i32GtU,
           .ifElse [
             u32 ADDR_STR_SHA256_BUF, .localGet 1, .i32Add,
             u32 0, u32 64, .localGet 1, .i32Sub, .memoryFill,
             u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS,
             u32 0, .localSet 1
           ] [],
           u32 ADDR_STR_SHA256_BUF, .localGet 1, .i32Add,
           u32 0, u32 56, .localGet 1, .i32Sub, .memoryFill,
           u32 (ADDR_STR_SHA256_BUF + 56), .localSet 4]
          .normal { stack := [], locals := locs3, mem := m3 }
          [.br false, .fill (ADDR_STR_SHA256_BUF + (rem + 1)) (56 - (rem + 1))] := by
        apply step_localGet hg1_1; apply step_u32; apply step_i32GtU
        simp only [hgt, ↓reduceIte]
        have hif : Steps slhDsaModule { stack := [.i32 0#32], locals := locs1, mem := m2 }
            [.ifElse [
               u32 ADDR_STR_SHA256_BUF, .localGet 1, .i32Add,
               u32 0, u32 64, .localGet 1, .i32Sub, .memoryFill,
               u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS,
               u32 0, .localSet 1
             ] []]
            .normal { stack := [], locals := locs1, mem := m2 } [.br false] :=
          steps_if_false_normal (steps_nil _ _)
        have hfillStep : Steps slhDsaModule { stack := [], locals := locs1, mem := m2 }
            [u32 ADDR_STR_SHA256_BUF, .localGet 1, .i32Add,
             u32 0, u32 56, .localGet 1, .i32Sub, .memoryFill,
             u32 (ADDR_STR_SHA256_BUF + 56), .localSet 4]
            .normal { stack := [], locals := locs3, mem := m3 }
            [.fill (ADDR_STR_SHA256_BUF + (rem + 1)) (56 - (rem + 1))] := by
          apply step_u32; apply step_localGet hg1_1; apply step_i32Add
          rw [show BitVec.ofNat 32 ADDR_STR_SHA256_BUF + BitVec.ofNat 32 (rem + 1) =
              BitVec.ofNat 32 (ADDR_STR_SHA256_BUF + (rem + 1)) by simp [BitVec.ofNat_add]]
          apply step_u32; apply step_u32; apply step_localGet hg1_1; apply step_i32Sub
          rw [bv32_sub_ofNat (by omega) (by decide)]
          apply step_memFillNat (by simp [ADDR_STR_SHA256_BUF]; omega) (by omega) hfl3
          apply step_u32; apply step_localSet (by simp [locs1, initLocs])
          exact steps_nil _ _
        simpa using steps_append hif hfillStep
      have hpC : Steps slhDsaModule { stack := [], locals := locs3, mem := m4a }
          [u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS]
          .normal { stack := [], locals := locs3, mem := m4 }
          (ProofSha256.sha256CompressTrace ADDR_STR_SHA256_BUF) := by
        apply step_u32
        exact hcomp4 [] locs3
      refine ⟨locs3, m4, ?_, by simp [locs3, locs1, initLocs],
        by rw [getElem?_set!_ne (by decide)]; exact hg0_1,
        by omega,
        memEqOutside_trans hfr2_4a (memEqOutside_mono (by simp [ADDR_ST256]) (by simp [ADDR_TAIL256]) hfr4),
        by simpa [stFinal, hrem, blk] using hst4⟩
      have hall := steps_append (steps_append hpA hbe4) hpC
      simpa only [hrem, ↓reduceIte, ProofSha256.storeBE64Trace, List.append_assoc] using hall
    · -- Two final blocks (rem ≥ 56)
      have hgt : (BitVec.ofNat 32 (rem + 1)).toNat > (BitVec.ofNat 32 56).toNat := by
        rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)]; omega
      obtain ⟨m2a, hfl2a, hsz2a, hfr2a, hz2a⟩ := memFill_ok (m := m2)
        (dst := ADDR_STR_SHA256_BUF + (rem + 1)) (b := 0#8) (len := 64 - (rem + 1))
        (by simp [ADDR_STR_SHA256_BUF]; omega)
      have hconst2a : ConstantsOK m2a :=
        (hconst.preserve (memEqOutside_trans hfr_to2
          (memEqOutside_mono (by simp [ADDR_STR_SHA256_BUF]; omega)
            (by simp [ADDR_STR_SHA256_BUF]; omega) hfr2a))
          (by simp [FULL_SCRATCH_BASE])).1
      have hst2a : ProofSha256.StAt m2a (sha256FoldBlocks acc) := by
        refine ⟨hst2_at.1, by simp [ADDR_ST256]; omega, fun i hi8 => ?_⟩
        rw [memLoad32LE_frame hfr2a (Or.inl (by simp [ADDR_ST256, ADDR_STR_SHA256_BUF]; omega))]
        exact hst2_at.2.2 i hi8
      let blk1 := tail1 ++ List.replicate (64 - (rem + 1)) 0#8
      have hblk1_rb : readBytes m2a ADDR_STR_SHA256_BUF 64 = blk1 := by
        rw [show (64 : Nat) = (rem + 1) + (64 - (rem + 1)) by omega, readBytes_concat,
            readBytes_frame hfr2a (Or.inl (by omega)), htail1, readBytes_replicate hz2a]
      have hblk1_len : blk1.length = 64 := by
        simp [blk1, tail1, List.length_drop, rem]; omega
      obtain ⟨m2b, hcomp2b, hst2b, hsz2b, hfr2b⟩ := slh_sha256_compress ADDR_STR_SHA256_BUF
        (by decide) (by decide) m2a (sha256FoldBlocks acc) blk1
        hconst2a hst2a hblk1_len hblk1_rb (by simp [ADDR_STR_SHA256_BUF]; omega)
      let locs2b := locs1.set! 1 (.i32 (BitVec.ofNat 32 0))
      have hg1_2b : locs2b[1]? = some (.i32 (BitVec.ofNat 32 0)) :=
        getElem?_set!_eq (by simp [locs1, initLocs])
      obtain ⟨m3, hfl3, hsz3, hfr3, hz3⟩ := memFill_ok (m := m2b)
        (dst := ADDR_STR_SHA256_BUF) (b := 0#8) (len := 56)
        (by simp [ADDR_STR_SHA256_BUF]; omega)
      let locs3 := locs2b.set! 4 (.i32 (BitVec.ofNat 32 (ADDR_STR_SHA256_BUF + 56)))
      have hg4_3 : locs3[4]? = some (.i32 (BitVec.ofNat 32 (ADDR_STR_SHA256_BUF + 56))) :=
        getElem?_set!_eq (by simp [locs2b, locs1, initLocs])
      have hg5_3 : locs3[5]? = some (.i64 (BitVec.ofNat 64 (8 * acc.length))) := by
        rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg5_1
      obtain ⟨m4a, hbe4, hsz4a, hfr4a, hrb4a⟩ := steps_storeBE64 (mod := slhDsaModule)
        (ptrLoc := 4) (valLoc := 5) (ptr := ADDR_STR_SHA256_BUF + 56) (stk := [])
        (locs := locs3) (mem := m3) (w := BitVec.ofNat 64 (8 * acc.length))
        (by decide) (by simp [ADDR_STR_SHA256_BUF]; omega) hg4_3 hg5_3
      have hw_nat : (BitVec.ofNat 64 (8 * acc.length)).toNat = 8 * acc.length := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * acc.length < 2 ^ 64 by omega)]
      have hfr2_4a : MemEqOutside m2 m4a 4096 16496 :=
        memEqOutside_trans (memEqOutside_mono (by simp [ADDR_STR_SHA256_BUF]; omega)
          (by simp [ADDR_STR_SHA256_BUF]; omega) hfr2a) <|
        memEqOutside_trans (memEqOutside_mono (by simp [ADDR_ST256]) (by simp [ADDR_TAIL256]) hfr2b) <|
        memEqOutside_trans (memEqOutside_mono (by simp [ADDR_STR_SHA256_BUF]) (by simp [ADDR_STR_SHA256_BUF]) hfr3)
          (memEqOutside_mono (by simp [ADDR_STR_SHA256_BUF]) (by simp [ADDR_STR_SHA256_BUF]) hfr4a)
      have hconst4a : ConstantsOK m4a :=
        (hconst.preserve (memEqOutside_trans hfr_to2 hfr2_4a) (by simp [FULL_SCRATCH_BASE])).1
      have hst4a : ProofSha256.StAt m4a (Spec.SHA256.compress (sha256FoldBlocks acc) blk1) := by
        refine ⟨hst2b.1, by simp [ADDR_ST256]; omega, fun i hi8 => ?_⟩
        rw [memLoad32LE_frame hfr4a (Or.inl (by simp [ADDR_ST256, ADDR_STR_SHA256_BUF]; omega)),
            memLoad32LE_frame hfr3 (Or.inl (by simp [ADDR_ST256, ADDR_STR_SHA256_BUF]; omega))]
        exact hst2b.2.2 i hi8
      let blk2 := List.replicate 56 0#8 ++ Spec.toByte (8 * acc.length) 8
      have hblk2_rb : readBytes m4a ADDR_STR_SHA256_BUF 64 = blk2 := by
        rw [show (64 : Nat) = 56 + 8 by decide, readBytes_concat,
            readBytes_frame hfr4a (Or.inl (by simp [ADDR_STR_SHA256_BUF])),
            readBytes_replicate hz3, hrb4a, hw_nat]
      have hblk2_len : blk2.length = 64 := by simp [blk2, Spec.toByte]
      obtain ⟨m4, hcomp4, hst4, hsz4, hfr4⟩ := slh_sha256_compress ADDR_STR_SHA256_BUF
        (by decide) (by decide) m4a (Spec.SHA256.compress (sha256FoldBlocks acc) blk1) blk2
        hconst4a hst4a hblk2_len hblk2_rb (by simp [ADDR_STR_SHA256_BUF]; omega)
      have hpIf : Steps slhDsaModule { stack := [], locals := locs1, mem := m2 }
          [.localGet 1, u32 56, .i32GtU,
           .ifElse [
             u32 ADDR_STR_SHA256_BUF, .localGet 1, .i32Add,
             u32 0, u32 64, .localGet 1, .i32Sub, .memoryFill,
             u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS,
             u32 0, .localSet 1
           ] []]
          .normal { stack := [], locals := locs2b, mem := m2b }
          ([.br true, .fill (ADDR_STR_SHA256_BUF + (rem + 1)) (64 - (rem + 1))] ++
           ProofSha256.sha256CompressTrace ADDR_STR_SHA256_BUF) := by
        apply step_localGet hg1_1; apply step_u32; apply step_i32GtU
        simp only [hgt, ↓reduceIte]
        apply steps_if_true_normal (by decide)
        have h1 : Steps slhDsaModule { stack := [], locals := locs1, mem := m2 }
            [u32 ADDR_STR_SHA256_BUF, .localGet 1, .i32Add,
             u32 0, u32 64, .localGet 1, .i32Sub, .memoryFill,
             u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS]
            .normal { stack := [], locals := locs1, mem := m2b }
            (.fill (ADDR_STR_SHA256_BUF + (rem + 1)) (64 - (rem + 1)) ::
             ProofSha256.sha256CompressTrace ADDR_STR_SHA256_BUF) := by
          apply step_u32; apply step_localGet hg1_1; apply step_i32Add
          rw [show BitVec.ofNat 32 ADDR_STR_SHA256_BUF + BitVec.ofNat 32 (rem + 1) =
              BitVec.ofNat 32 (ADDR_STR_SHA256_BUF + (rem + 1)) by simp [BitVec.ofNat_add]]
          apply step_u32; apply step_u32; apply step_localGet hg1_1; apply step_i32Sub
          rw [bv32_sub_ofNat (by omega) (by decide)]
          apply step_memFillNat (by simp [ADDR_STR_SHA256_BUF]; omega) (by omega) hfl2a
          apply step_u32
          exact hcomp2b [] locs1
        have h2 : Steps slhDsaModule { stack := [], locals := locs1, mem := m2b }
            [u32 0, .localSet 1] .normal { stack := [], locals := locs2b, mem := m2b } [] := by
          apply step_u32; apply step_localSet (by simp [locs1, initLocs]); exact steps_nil _ _
        have h12 := steps_append h1 h2
        simpa only [List.append_nil, List.cons_append, List.nil_append, List.append_eq] using h12
      have hpFill2 : Steps slhDsaModule { stack := [], locals := locs2b, mem := m2b }
          [u32 ADDR_STR_SHA256_BUF, .localGet 1, .i32Add,
           u32 0, u32 56, .localGet 1, .i32Sub, .memoryFill,
           u32 (ADDR_STR_SHA256_BUF + 56), .localSet 4]
          .normal { stack := [], locals := locs3, mem := m3 }
          [.fill ADDR_STR_SHA256_BUF 56] := by
        apply step_u32; apply step_localGet hg1_2b; apply step_i32Add
        rw [show BitVec.ofNat 32 ADDR_STR_SHA256_BUF + BitVec.ofNat 32 0 =
            BitVec.ofNat 32 ADDR_STR_SHA256_BUF by simp]
        apply step_u32; apply step_u32; apply step_localGet hg1_2b; apply step_i32Sub
        rw [bv32_sub_ofNat (by decide) (by decide)]
        apply step_memFillNat (by decide) (by decide) hfl3
        apply step_u32; apply step_localSet (by simp [locs2b, locs1, initLocs])
        exact steps_nil _ _
      have hpC : Steps slhDsaModule { stack := [], locals := locs3, mem := m4a }
          [u32 ADDR_STR_SHA256_BUF, .call FN_SHA256_COMPRESS]
          .normal { stack := [], locals := locs3, mem := m4 }
          (ProofSha256.sha256CompressTrace ADDR_STR_SHA256_BUF) := by
        apply step_u32
        exact hcomp4 [] locs3
      refine ⟨locs3, m4, ?_, by simp [locs3, locs2b, locs1, initLocs],
        by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg0_1,
        by omega,
        memEqOutside_trans hfr2_4a (memEqOutside_mono (by simp [ADDR_ST256]) (by simp [ADDR_TAIL256]) hfr4),
        by simpa [stFinal, hrem, blk1, blk2] using hst4⟩
      have hall := steps_append (steps_append (steps_append hpIf hpFill2) hbe4) hpC
      simpa only [hrem, ↓reduceIte, ProofSha256.storeBE64Trace, List.cons_append, List.nil_append,
                  List.append_assoc] using hall
  rcases hstep2 with ⟨locs4, m4, hsteps2, hlsz4, hg0_4, hsz4, hfr2_4, hst4⟩
  -- Step 3: Serialize 8 state words from ADDR_ST256 to outPtr in big-endian
  have hstFinal_len : stFinal.length = 8 := hst4.1
  let P7 : Nat → Array Val → Mem → Prop := fun k locs mem =>
    locs.size = 6 ∧
    locs[0]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
    mem.size = m.size ∧
    MemEqOutside m4 mem outPtr (outPtr + 32) ∧
    readBytes mem outPtr (4 * k) = (stFinal.take k).flatMap (fun w => Spec.toByte w.toNat 4)
  obtain ⟨locs5, m5, hsteps3, _, _, hP7⟩ := steps_wasmFor_explicit
    (mod := slhDsaModule) (idx := 2) (bound := [u32 8])
    (body := [.localGet 0, .localGet 2, u32 4, .i32Mul, .i32Add, .localSet 4,
              u32 ADDR_ST256, .localGet 2, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet 3] ++
             storeBE32 4 3)
    (n := 8) (nLocals := 6) (stk := []) (locs := locs4) (mem := m4)
    (by decide) (by decide)
    (fun k => .load (ADDR_ST256 + 4 * k) 4 :: ProofSha256.storeBE32Trace (outPtr + 4 * k)) P7
    (fun _ _ _ _ _ _ => step_u32 (steps_nil _ _))
    (fun k hk locs mem hP hlsz hli => by
      rcases hP with ⟨_, hg0, hmsz, hfrm, hrbm⟩
      have hld_w : memLoad32LE mem (ADDR_ST256 + 4 * k) = .ok stFinal[k]! := by
        rw [memLoad32LE_frame hfrm (by rcases hOutDisj with ⟨_, hle⟩ | hge
                                       · exact Or.inr (by simp [ADDR_ST256]; omega)
                                       · exact Or.inl (by simp [ADDR_ST256]; omega))]
        exact hst4.2.2 k hk
      let locsA := (locs.set! 4 (.i32 (BitVec.ofNat 32 (outPtr + 4 * k)))).set! 3 (.i32 stFinal[k]!)
      have h7a : Steps slhDsaModule { stack := [], locals := locs, mem := mem }
          [.localGet 0, .localGet 2, u32 4, .i32Mul, .i32Add, .localSet 4,
           u32 ADDR_ST256, .localGet 2, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet 3]
          .normal { stack := [], locals := locsA, mem := mem } [.load (ADDR_ST256 + 4 * k) 4] := by
        apply steps_addrMulLoc hg0 hli
        apply step_localSet (by omega)
        have hg2' : (locs.set! 4 (.i32 (BitVec.ofNat 32 (outPtr + 4 * k))))[2]? =
            some (.i32 (BitVec.ofNat 32 k)) := by
          rw [getElem?_set!_ne (by decide)]; exact hli
        apply steps_addrMul hg2'
        apply step_i32Load0 (by simp [ADDR_ST256]; omega) hld_w
        apply step_localSet (by simp [hlsz])
        exact steps_nil _ _
      have hg4A : locsA[4]? = some (.i32 (BitVec.ofNat 32 (outPtr + 4 * k))) := by
        rw [getElem?_set!_ne (by decide)]; exact getElem?_set!_eq (by omega)
      have hg3A : locsA[3]? = some (.i32 stFinal[k]!) := getElem?_set!_eq (by simp [hlsz])
      obtain ⟨m', h7b, hmsz', hfr', hrb'⟩ := steps_storeBE32 (mod := slhDsaModule)
        (ptrLoc := 4) (valLoc := 3) (ptr := outPtr + 4 * k) (stk := []) (locs := locsA) (mem := mem)
        (w := stFinal[k]!) (by omega) (by omega) hg4A hg3A
      refine ⟨locsA, m', ?_, by simp [locsA, hlsz],
        by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hli,
        by simp [locsA, hlsz],
        by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg0,
        by omega, memEqOutside_trans hfrm (memEqOutside_mono (by omega) (by omega) hfr'), ?_⟩
      · simpa only [ProofSha256.storeBE32Trace, List.cons_append, List.nil_append] using steps_append h7a h7b
      · rw [show 4 * (k + 1) = 4 * k + 4 by omega, readBytes_concat,
            readBytes_frame hfr' (Or.inl (by omega)), hrbm, hrb',
            flatMap_take_succ _ _ k (by omega), getElem!_pos _ _ (by omega)])
    hlsz4
    ⟨by simp [hlsz4], by rw [getElem?_set!_ne (by decide)]; exact hg0_4,
     hsz4, memEqOutside_refl _ _ _, by simp [readBytes]⟩
  rcases hP7 with ⟨_, _, hsz5, hfr4_5, hrb5⟩
  have htake8 : stFinal.take 8 = stFinal := List.take_of_length_le (by omega)
  have hfr_to4 : MemEqOutside m m4 4096 16496 := memEqOutside_trans hfr_to2 hfr2_4
  have hfr_all : MemEqOutside2 m m5 4096 16496 outPtr (outPtr + 32) :=
    ⟨by omega, fun i ho1 ho2 hi1 hi2 => by
      have h1 := hfr_to4.eq_out i ho1 hi1 (by omega)
      have h2 := hfr4_5.eq_out i ho2 (by omega) hi2
      exact h1.trans h2⟩
  have hconst5 : SlhConstantsOK m5 := by
    have hfr2240 : MemEqOutside m m5 2240 m.size :=
      ⟨by omega, fun i hi hi1 hi2 => by
        rcases hi with hlt | hge
        · exact hfr_all.eq_out i (Or.inl (by omega)) (Or.inl (by rcases hOutDisj with ⟨h1, _⟩ | h2 <;> omega)) hi1 hi2
        · omega⟩
    exact slhConstantsOK_preserve_2240 hconst hfr2240
  have hsha : readBytes m5 outPtr 32 = Spec.sha256 acc := by
    rw [show (32 : Nat) = 4 * 8 by decide, hrb5, htake8]
    by_cases hrem : rem < 56
    · simp only [stFinal, tail1, hrem, ↓reduceIte]
      exact (sha256_of_foldBlocks_lt acc hrem).symm
    · simp only [stFinal, tail1, hrem, ↓reduceIte]
      exact (sha256_of_foldBlocks_ge acc hrem).symm
  have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := m }
      fnSha256StreamFinal.body .normal { stack := [], locals := locs5, mem := m5 }
      (sha256StreamFinalTrace rem outPtr) := by
    have h12 := steps_append hstep1 hsteps2
    have h123 := steps_append h12 hsteps3
    simpa only [fnSha256StreamFinal, sha256StreamFinalTrace, List.cons_append, List.nil_append,
                List.append_assoc] using h123
  refine ⟨m5, fun stk locs => ?_, hsha, hconst5, hsz5, hfr_all⟩
  have hinit := sha256_stream_final_init_locals outPtr
  have hcall := steps_call_void (mod := slhDsaModule) (fIdx := FN_SHA256_STREAM_FINAL)
    (fn := fnSha256StreamFinal) (args := [.i32 (BitVec.ofNat 32 outPtr)])
    (stk := stk) (locs := locs) (mem := m)
    (calleeSt := { stack := [], locals := locs5, mem := m5 })
    fn_sha256_stream_final_lookup rfl rfl rfl (Or.inl rfl) (by rw [hinit]; exact hbody)
  simpa using hcall

end Wasm.ProofStreamSha256
