import Wasm.Rules
import Wasm.ProofHelpers
import Wasm.ProofSha256
import Wasm.ProofSha512
import Wasm.ProofShake256
import Wasm.SlhDsaModule

/-!
# SLH-DSA WebAssembly Proof Rules & Lifted Primitive Lemmas (`Wasm.SlhRules`)
-/

namespace Wasm.SlhRules

open Wasm
open Wasm.Rules
open Wasm.ProofHelpers
open Wasm.PrimitivesModule
open Wasm.SlhDsaModule

/-! ## 1. Parameter Table & `SlhConstantsOK` -/

def paramOfId (pid : Nat) : Spec.Params :=
  paramTableList.getD pid Spec.sha2_128s

theorem paramOfId_valid {pid : Nat} (h : pid < 12) : (paramOfId pid).Valid := by
  match pid with
  | 0 => exact Spec.sha2_128s_valid
  | 1 => exact Spec.sha2_128f_valid
  | 2 => exact Spec.sha2_192s_valid
  | 3 => exact Spec.sha2_192f_valid
  | 4 => exact Spec.sha2_256s_valid
  | 5 => exact Spec.sha2_256f_valid
  | 6 => exact by constructor <;> decide
  | 7 => exact by constructor <;> decide
  | 8 => exact by constructor <;> decide
  | 9 => exact by constructor <;> decide
  | 10 => exact by constructor <;> decide
  | 11 => exact by constructor <;> decide
  | n + 12 => omega

def familyBit (p : Spec.Params) : Nat :=
  match p.family with | .sha2 => 0 | .shake => 1

def ParamRowAt (m : Mem) (pid : Nat) : Prop :=
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  memLoad32LE m (base + P_OFF_FAMILY)         = .ok (BitVec.ofNat 32 (familyBit p)) ∧
  memLoad32LE m (base + P_OFF_N)              = .ok (BitVec.ofNat 32 p.n) ∧
  memLoad32LE m (base + P_OFF_H)              = .ok (BitVec.ofNat 32 p.h) ∧
  memLoad32LE m (base + P_OFF_D)              = .ok (BitVec.ofNat 32 p.d) ∧
  memLoad32LE m (base + P_OFF_HP)             = .ok (BitVec.ofNat 32 p.hp) ∧
  memLoad32LE m (base + P_OFF_A)              = .ok (BitVec.ofNat 32 p.a) ∧
  memLoad32LE m (base + P_OFF_K)              = .ok (BitVec.ofNat 32 p.k) ∧
  memLoad32LE m (base + P_OFF_M)              = .ok (BitVec.ofNat 32 p.m) ∧
  memLoad32LE m (base + P_OFF_LEN1)           = .ok (BitVec.ofNat 32 p.len1) ∧
  memLoad32LE m (base + P_OFF_LEN)            = .ok (BitVec.ofNat 32 p.len) ∧
  memLoad32LE m (base + P_OFF_MD_BYTES)       = .ok (BitVec.ofNat 32 p.mdBytes) ∧
  memLoad32LE m (base + P_OFF_TREE_BYTES)     = .ok (BitVec.ofNat 32 p.treeBytes) ∧
  memLoad32LE m (base + P_OFF_LEAF_BYTES)     = .ok (BitVec.ofNat 32 p.leafBytes) ∧
  memLoad32LE m (base + P_OFF_SIG_BYTES)      = .ok (BitVec.ofNat 32 p.sigBytes) ∧
  memLoad64LE m (base + P_OFF_TREE_MASK)      = .ok (BitVec.ofNat 64 (2 ^ (p.h - p.hp) - 1)) ∧
  memLoad32LE m (base + P_OFF_FORS_SIG_BYTES) = .ok (BitVec.ofNat 32 p.forsSigBytes) ∧
  memLoad32LE m (base + P_OFF_XMSS_SIG_BYTES) = .ok (BitVec.ofNat 32 p.xmssSigBytes) ∧
  memLoad32LE m (base + P_OFF_LEAF_MASK)      = .ok (BitVec.ofNat 32 (2 ^ p.hp - 1))

def SlhConstantsOK (m : Mem) : Prop :=
  ConstantsOK m ∧
  IO_END ≤ m.size ∧
  (∀ pid, pid < 12 → ParamRowAt m pid)

private theorem l32_fr {m m' : Mem} {lo hi a : Nat} {v : BitVec 32}
    (hfr : MemEqOutside m m' lo hi) (h : memLoad32LE m a = .ok v) (hle : a + 4 ≤ lo) :
    memLoad32LE m' a = .ok v := by
  rw [memLoad32LE_frame hfr (Or.inl hle)]; exact h

private theorem l64_fr {m m' : Mem} {lo hi a : Nat} {v : BitVec 64}
    (hfr : MemEqOutside m m' lo hi) (h : memLoad64LE m a = .ok v) (hle : a + 8 ≤ lo) :
    memLoad64LE m' a = .ok v := by
  rw [memLoad64LE_frame hfr (Or.inl hle)]; exact h

theorem SlhConstantsOK.preserve {m m' : Mem} {lo hi : Nat}
    (hc : SlhConstantsOK m) (hfr : MemEqOutside m m' lo hi) (hlo : FULL_SCRATCH_BASE ≤ lo) :
    SlhConstantsOK m' := by
  have hc0 : ConstantsOK m' := hc.1.preserve hfr (by simp [SCRATCH_BASE, FULL_SCRATCH_BASE] at hlo ⊢; omega)
  refine ⟨hc0, by rw [← hfr.1]; exact hc.2.1, fun pid hpid => ?_⟩
  have hr := hc.2.2 pid hpid
  have hbase : ADDR_PARAMS + pid * PARAM_STRIDE + 80 ≤ lo := by
    simp [ADDR_PARAMS, PARAM_STRIDE, FULL_SCRATCH_BASE] at hlo ⊢; omega
  unfold ParamRowAt at hr ⊢; dsimp only at hr ⊢
  exact ⟨
    l32_fr hfr hr.1 (by simp [P_OFF_FAMILY]; omega),
    l32_fr hfr hr.2.1 (by simp [P_OFF_N]; omega),
    l32_fr hfr hr.2.2.1 (by simp [P_OFF_H]; omega),
    l32_fr hfr hr.2.2.2.1 (by simp [P_OFF_D]; omega),
    l32_fr hfr hr.2.2.2.2.1 (by simp [P_OFF_HP]; omega),
    l32_fr hfr hr.2.2.2.2.2.1 (by simp [P_OFF_A]; omega),
    l32_fr hfr hr.2.2.2.2.2.2.1 (by simp [P_OFF_K]; omega),
    l32_fr hfr hr.2.2.2.2.2.2.2.1 (by simp [P_OFF_M]; omega),
    l32_fr hfr hr.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_LEN1]; omega),
    l32_fr hfr hr.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_LEN]; omega),
    l32_fr hfr hr.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_MD_BYTES]; omega),
    l32_fr hfr hr.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_TREE_BYTES]; omega),
    l32_fr hfr hr.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_LEAF_BYTES]; omega),
    l32_fr hfr hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_SIG_BYTES]; omega),
    l64_fr hfr hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_TREE_MASK]; omega),
    l32_fr hfr hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_FORS_SIG_BYTES]; omega),
    l32_fr hfr hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp [P_OFF_XMSS_SIG_BYTES]; omega),
    l32_fr hfr hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [P_OFF_LEAF_MASK]; omega)⟩

theorem SlhConstantsOK.preserve2 {m m' : Mem} {lo1 hi1 lo2 hi2 : Nat}
    (hc : SlhConstantsOK m) (hfr : MemEqOutside2 m m' lo1 hi1 lo2 hi2)
    (h1 : FULL_SCRATCH_BASE ≤ lo1) (h2 : FULL_SCRATCH_BASE ≤ lo2) :
    SlhConstantsOK m' := by
  have hfr' : MemEqOutside m m' FULL_SCRATCH_BASE m.size := by
    refine ⟨hfr.1, fun k hk => ?_⟩
    rcases hk with hlt | hge
    · exact hfr.2 k (Or.inl (by omega)) (Or.inl (by omega))
    · intro hlt1; omega
  exact hc.preserve hfr' (Nat.le_refl _)

private theorem memLoad8_ok_inv {m : Mem} {addr : Nat} {b : BitVec 8}
    (h : memLoad8 m addr = .ok b) : ∃ (hlt : addr < m.size), m[addr]'hlt = b := by
  unfold memLoad8 at h
  split at h
  · injection h with h; exact ⟨‹_›, h⟩
  · cases h

private theorem memLoad32LE_of_bytes {m : Mem} {addr : Nat} {w : BitVec 32}
    (h0 : memLoad8 m (addr + 0) = .ok (w.truncate 8))
    (h1 : memLoad8 m (addr + 1) = .ok ((w >>> 8).truncate 8))
    (h2 : memLoad8 m (addr + 2) = .ok ((w >>> 16).truncate 8))
    (h3 : memLoad8 m (addr + 3) = .ok ((w >>> 24).truncate 8)) :
    memLoad32LE m addr = .ok w := by
  obtain ⟨p0, e0⟩ := memLoad8_ok_inv h0
  obtain ⟨p1, e1⟩ := memLoad8_ok_inv h1
  obtain ⟨p2, e2⟩ := memLoad8_ok_inv h2
  obtain ⟨p3, e3⟩ := memLoad8_ok_inv h3
  have hsz : addr + 4 ≤ m.size := by omega
  unfold memLoad32LE; simp only [hsz, ↓reduceDIte]
  congr 1
  rw [show m[addr]'(by omega) = w.truncate 8 by simpa using e0,
      show m[addr + 1]'(by omega) = (w >>> 8).truncate 8 from e1,
      show m[addr + 2]'(by omega) = (w >>> 16).truncate 8 from e2,
      show m[addr + 3]'(by omega) = (w >>> 24).truncate 8 from e3]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_zext_shl, getLsbD_zeroExtend', hk, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight]
  by_cases h1 : k < 8
  · simp [h1, show ¬(8 ≤ k) by omega, show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega]
  · by_cases h2 : k < 16
    · simp [h1, show 8 ≤ k by omega, show k - 8 < 8 by omega, show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega, show 8 + (k - 8) = k by omega]
    · by_cases h3 : k < 24
      · simp [h1, show 8 ≤ k by omega, show ¬(k - 8 < 8) by omega, show 16 ≤ k by omega, show k - 16 < 8 by omega, show ¬(24 ≤ k) by omega, show 16 + (k - 16) = k by omega]
      · simp [h1, show 8 ≤ k by omega, show ¬(k - 8 < 8) by omega, show 16 ≤ k by omega, show ¬(k - 16 < 8) by omega, show 24 ≤ k by omega, show k - 24 < 8 by omega, show 24 + (k - 24) = k by omega]

private theorem memLoad64LE_of_bytes {m : Mem} {addr : Nat} {w : BitVec 64}
    (h0 : memLoad8 m (addr + 0) = .ok (w.truncate 8))
    (h1 : memLoad8 m (addr + 1) = .ok ((w >>> 8).truncate 8))
    (h2 : memLoad8 m (addr + 2) = .ok ((w >>> 16).truncate 8))
    (h3 : memLoad8 m (addr + 3) = .ok ((w >>> 24).truncate 8))
    (h4 : memLoad8 m (addr + 4) = .ok ((w >>> 32).truncate 8))
    (h5 : memLoad8 m (addr + 5) = .ok ((w >>> 40).truncate 8))
    (h6 : memLoad8 m (addr + 6) = .ok ((w >>> 48).truncate 8))
    (h7 : memLoad8 m (addr + 7) = .ok ((w >>> 56).truncate 8)) :
    memLoad64LE m addr = .ok w := by
  obtain ⟨p0, e0⟩ := memLoad8_ok_inv h0; obtain ⟨p1, e1⟩ := memLoad8_ok_inv h1
  obtain ⟨p2, e2⟩ := memLoad8_ok_inv h2; obtain ⟨p3, e3⟩ := memLoad8_ok_inv h3
  obtain ⟨p4, e4⟩ := memLoad8_ok_inv h4; obtain ⟨p5, e5⟩ := memLoad8_ok_inv h5
  obtain ⟨p6, e6⟩ := memLoad8_ok_inv h6; obtain ⟨p7, e7⟩ := memLoad8_ok_inv h7
  have hsz : addr + 8 ≤ m.size := by omega
  unfold memLoad64LE; simp only [hsz, ↓reduceDIte]
  congr 1
  rw [show m[addr]'(by omega) = w.truncate 8 by simpa using e0,
      show m[addr + 1]'(by omega) = (w >>> 8).truncate 8 from e1,
      show m[addr + 2]'(by omega) = (w >>> 16).truncate 8 from e2,
      show m[addr + 3]'(by omega) = (w >>> 24).truncate 8 from e3,
      show m[addr + 4]'(by omega) = (w >>> 32).truncate 8 from e4,
      show m[addr + 5]'(by omega) = (w >>> 40).truncate 8 from e5,
      show m[addr + 6]'(by omega) = (w >>> 48).truncate 8 from e6,
      show m[addr + 7]'(by omega) = (w >>> 56).truncate 8 from e7]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_zext_shl, getLsbD_zeroExtend', hk, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight]
  have hcase : ∀ (lo : Nat), lo ≤ k → k < lo + 8 →
      ((decide (lo ≤ k) && decide (k - lo < 8) && (decide (k - lo < 8) && w.getLsbD (lo + (k - lo)))) = w.getLsbD k) := by
    intro lo h1 h2; simp [h1, show k - lo < 8 by omega, show lo + (k - lo) = k by omega]
  have hzero : ∀ (lo : Nat), ¬(lo ≤ k ∧ k < lo + 8) →
      (decide (lo ≤ k) && decide (k - lo < 8) && (decide (k - lo < 8) && w.getLsbD (lo + (k - lo)))) = false := by
    intro lo h; by_cases h1 : lo ≤ k
    · simp [h1, show ¬(k - lo < 8) by omega]
    · simp [h1]
  by_cases c0 : k < 8
  · simp [c0, hzero 8 (by omega), hzero 16 (by omega), hzero 24 (by omega), hzero 32 (by omega), hzero 40 (by omega), hzero 48 (by omega), hzero 56 (by omega)]
  · by_cases c1 : k < 16
    · simp [c0, hcase 8 (by omega) c1, hzero 16 (by omega), hzero 24 (by omega), hzero 32 (by omega), hzero 40 (by omega), hzero 48 (by omega), hzero 56 (by omega)]
    · by_cases c2 : k < 24
      · simp [c0, hzero 8 (by omega), hcase 16 (by omega) c2, hzero 24 (by omega), hzero 32 (by omega), hzero 40 (by omega), hzero 48 (by omega), hzero 56 (by omega)]
      · by_cases c3 : k < 32
        · simp [c0, hzero 8 (by omega), hzero 16 (by omega), hcase 24 (by omega) c3, hzero 32 (by omega), hzero 40 (by omega), hzero 48 (by omega), hzero 56 (by omega)]
        · by_cases c4 : k < 40
          · simp [c0, hzero 8 (by omega), hzero 16 (by omega), hzero 24 (by omega), hcase 32 (by omega) c4, hzero 40 (by omega), hzero 48 (by omega), hzero 56 (by omega)]
          · by_cases c5 : k < 48
            · simp [c0, hzero 8 (by omega), hzero 16 (by omega), hzero 24 (by omega), hzero 32 (by omega), hcase 40 (by omega) c5, hzero 48 (by omega), hzero 56 (by omega)]
            · by_cases c6 : k < 56
              · simp [c0, hzero 8 (by omega), hzero 16 (by omega), hzero 24 (by omega), hzero 32 (by omega), hzero 40 (by omega), hcase 48 (by omega) c6, hzero 56 (by omega)]
              · simp [c0, hzero 8 (by omega), hzero 16 (by omega), hzero 24 (by omega), hzero 32 (by omega), hzero 40 (by omega), hzero 48 (by omega), hcase 56 (by omega) hk]

private theorem encodeParamRow_len (p : Spec.Params) : (encodeParamRow p).length = 80 := by
  simp [encodeParamRow, encodeU32LE, encodeU64LE]

private theorem flatMap_const_len {α β : Type} (f : α → List β) (c : Nat) (hf : ∀ x, (f x).length = c)
    (xs : List α) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, hf x, ih, Nat.succ_mul, Nat.add_comm]

private theorem flatMap_const_getElem {α β : Type} (f : α → List β) (c : Nat) (hf : ∀ x, (f x).length = c)
    (xs : List α) (i j : Nat) (hi : i < xs.length) (hj : j < c) :
    (xs.flatMap f)[i * c + j]'(by rw [flatMap_const_len f c hf xs]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c hi)) =
    (f (xs[i]'hi))[j]'(by rw [hf]; exact hj) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hf]; exact hj)]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hf]; rw [Nat.succ_mul]; omega)]
      have hsub : (i + 1) * c + j - (f x).length = i * c + j := by rw [hf, Nat.succ_mul]; omega
      simp only [hsub]
      exact ih i (by simp at hi; omega)

private def paramTableBytes : List (BitVec 8) :=
  paramTableList.flatMap encodeParamRow

private theorem paramTableBytes_len : paramTableBytes.length = 960 := by
  unfold paramTableBytes
  rw [flatMap_const_len encodeParamRow 80 encodeParamRow_len]
  simp [paramTableList]

private theorem encodeParamRow_sym (p : Spec.Params) :
    let fam := match p.family with | .sha2 => 0 | .shake => 1
    let w0 := BitVec.ofNat 32 fam
    let w1 := BitVec.ofNat 32 p.n
    let w2 := BitVec.ofNat 32 p.h
    let w3 := BitVec.ofNat 32 p.d
    let w4 := BitVec.ofNat 32 p.hp
    let w5 := BitVec.ofNat 32 p.a
    let w6 := BitVec.ofNat 32 p.k
    let w7 := BitVec.ofNat 32 p.m
    let w8 := BitVec.ofNat 32 p.len1
    let w9 := BitVec.ofNat 32 p.len
    let w10 := BitVec.ofNat 32 p.mdBytes
    let w11 := BitVec.ofNat 32 p.treeBytes
    let w12 := BitVec.ofNat 32 p.leafBytes
    let w13 := BitVec.ofNat 32 p.sigBytes
    let w14 := BitVec.ofNat 64 (2 ^ (p.h - p.hp) - 1)
    let w15 := BitVec.ofNat 32 p.forsSigBytes
    let w16 := BitVec.ofNat 32 p.xmssSigBytes
    let w17 := BitVec.ofNat 32 (2 ^ p.hp - 1)
    encodeParamRow p =
      encodeU32LE w0 ++ encodeU32LE w1 ++ encodeU32LE w2 ++ encodeU32LE w3 ++
      encodeU32LE w4 ++ encodeU32LE w5 ++ encodeU32LE w6 ++ encodeU32LE w7 ++
      encodeU32LE w8 ++ encodeU32LE w9 ++ encodeU32LE w10 ++ encodeU32LE w11 ++
      encodeU32LE w12 ++ encodeU32LE w13 ++ encodeU64LE w14 ++
      encodeU32LE w15 ++ encodeU32LE w16 ++ encodeU32LE w17 ++ encodeU32LE 0#32 := rfl

private theorem foldl_data_snoc (segs : List DataSeg) (seg : DataSeg) (base : Mem) :
    (segs ++ [seg]).foldl (fun m s => writeBytes m s.offset s.bytes) base =
      writeBytes (segs.foldl (fun m s => writeBytes m s.offset s.bytes) base) seg.offset seg.bytes := by
  rw [List.foldl_append]; rfl

theorem initMem_slhDsa_eq (pages : Nat) :
    initMem slhDsaModule pages = writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes := by
  unfold initMem
  have h1 : slhDsaModule.data = dataSegments ++ [{ offset := ADDR_PARAMS, bytes := paramTableBytes }] := rfl
  have h2 : primitivesModule.data = dataSegments := rfl
  rw [h1, h2]
  exact foldl_data_snoc dataSegments { offset := ADDR_PARAMS, bytes := paramTableBytes } (Array.replicate (pages * 65536) 0#8)

theorem initMem_slhDsa_size (pages : Nat) (hp : 4 ≤ pages) :
    (initMem slhDsaModule pages).size = pages * 65536 := by
  rw [initMem_slhDsa_eq]
  have hbase := initMem_size pages (by omega)
  have hfit : ADDR_PARAMS + paramTableBytes.length ≤ (initMem primitivesModule pages).size := by
    rw [hbase, paramTableBytes_len]; simp [ADDR_PARAMS]; omega
  rw [(writeBytes_props _ _ _ hfit).1, hbase]

theorem initMem_slhConstantsOK (pages : Nat) (hp : 4 ≤ pages) :
    SlhConstantsOK (initMem slhDsaModule pages) := by
  rw [initMem_slhDsa_eq]
  have hbase := initMem_size pages (by omega)
  have hcBase : ConstantsOK (initMem primitivesModule pages) := initMem_constantsOK pages (by omega)
  have hfit : ADDR_PARAMS + paramTableBytes.length ≤ (initMem primitivesModule pages).size := by
    rw [hbase, paramTableBytes_len]; simp [ADDR_PARAMS]; omega
  have hwp := writeBytes_props (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes hfit
  have hc0 : ConstantsOK (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) := by
    refine ⟨by rw [hwp.1, hbase]; simp [IO_BASE]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; rw [memLoad32LE_frame hwp.2.1 (Or.inl (by simp [ADDR_H256, ADDR_PARAMS]; omega))]; exact hcBase.2.1 i hi
    · intro i hi; rw [memLoad32LE_frame hwp.2.1 (Or.inl (by simp [ADDR_K256, ADDR_PARAMS]; omega))]; exact hcBase.2.2.1 i hi
    · intro i hi; rw [memLoad64LE_frame hwp.2.1 (Or.inl (by simp [ADDR_H512, ADDR_PARAMS]; omega))]; exact hcBase.2.2.2.1 i hi
    · intro i hi; rw [memLoad64LE_frame hwp.2.1 (Or.inl (by simp [ADDR_K512, ADDR_PARAMS]; omega))]; exact hcBase.2.2.2.2.1 i hi
    · intro i hi; rw [memLoad64LE_frame hwp.2.1 (Or.inl (by simp [ADDR_KECCAK_RC, ADDR_PARAMS]; omega))]; exact hcBase.2.2.2.2.2.1 i hi
    · intro i hi; rw [memLoad8_frame hwp.2.1 (Or.inl (by simp [ADDR_KECCAK_ROT, ADDR_PARAMS]; omega))]; exact hcBase.2.2.2.2.2.2.1 i hi
    · intro i hi; rw [memLoad8_frame hwp.2.1 (Or.inl (by simp [ADDR_KECCAK_PI_SRC, ADDR_PARAMS]; omega))]; exact hcBase.2.2.2.2.2.2.2 i hi
  refine ⟨hc0, by rw [hwp.1, hbase]; simp [IO_END]; omega, fun pid hpid => ?_⟩
  have hptLen : paramTableList.length = 12 := rfl
  have hpid' : pid < paramTableList.length := by omega
  have hgetD : paramTableList[pid]'hpid' = paramOfId pid := by
    simp [paramOfId, List.getD_eq_getElem?_getD, hpid']
  have hbyte : ∀ off, (hoff : off < 80) →
      memLoad8 (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes)
        (ADDR_PARAMS + pid * PARAM_STRIDE + off) =
        .ok ((encodeParamRow (paramOfId pid))[off]'(by rw [encodeParamRow_len]; exact hoff)) := by
    intro off hoff
    have hlt : pid * 80 + off < paramTableBytes.length := by rw [paramTableBytes_len]; omega
    have h1 := hwp.2.2 (pid * 80 + off) hlt
    have h2 := flatMap_const_getElem encodeParamRow 80 encodeParamRow_len paramTableList pid off hpid' hoff
    rw [hgetD] at h2
    simpa [PARAM_STRIDE, Nat.add_assoc, paramTableBytes, h2] using h1

  -- Generalize paramOfId pid to an opaque p so Lean never unfolds Nat.log2 or 2^64!
  have hrow_ok : ∀ (p : Spec.Params),
      (∀ off (hoff : off < 80),
        memLoad8 (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes)
          (ADDR_PARAMS + pid * PARAM_STRIDE + off) =
          .ok ((encodeParamRow p)[off]'(by rw [encodeParamRow_len]; exact hoff))) →
      let base := ADDR_PARAMS + pid * PARAM_STRIDE
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_FAMILY) = .ok (BitVec.ofNat 32 (familyBit p)) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_H) = .ok (BitVec.ofNat 32 p.h) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_D) = .ok (BitVec.ofNat 32 p.d) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_HP) = .ok (BitVec.ofNat 32 p.hp) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_A) = .ok (BitVec.ofNat 32 p.a) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_K) = .ok (BitVec.ofNat 32 p.k) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_M) = .ok (BitVec.ofNat 32 p.m) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_LEN1) = .ok (BitVec.ofNat 32 p.len1) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_LEN) = .ok (BitVec.ofNat 32 p.len) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_MD_BYTES) = .ok (BitVec.ofNat 32 p.mdBytes) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_TREE_BYTES) = .ok (BitVec.ofNat 32 p.treeBytes) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_LEAF_BYTES) = .ok (BitVec.ofNat 32 p.leafBytes) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_SIG_BYTES) = .ok (BitVec.ofNat 32 p.sigBytes) ∧
      memLoad64LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_TREE_MASK) = .ok (BitVec.ofNat 64 (2 ^ (p.h - p.hp) - 1)) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_FORS_SIG_BYTES) = .ok (BitVec.ofNat 32 p.forsSigBytes) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_XMSS_SIG_BYTES) = .ok (BitVec.ofNat 32 p.xmssSigBytes) ∧
      memLoad32LE (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes) (base + P_OFF_LEAF_MASK) = .ok (BitVec.ofNat 32 (2 ^ p.hp - 1)) := by
    intro p hb
    -- Abstract M and all 18 words using right-associated list so indexing is O(1) not O(2^19)
    have hgen : ∀ (M : Mem) (base : Nat)
        (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 : BitVec 32) (w14 : BitVec 64)
        (w15 w16 w17 : BitVec 32),
        let row : List (BitVec 8) :=
          encodeU32LE w0 ++ (encodeU32LE w1 ++ (encodeU32LE w2 ++ (encodeU32LE w3 ++
          (encodeU32LE w4 ++ (encodeU32LE w5 ++ (encodeU32LE w6 ++ (encodeU32LE w7 ++
          (encodeU32LE w8 ++ (encodeU32LE w9 ++ (encodeU32LE w10 ++ (encodeU32LE w11 ++
          (encodeU32LE w12 ++ (encodeU32LE w13 ++ (encodeU64LE w14 ++
          (encodeU32LE w15 ++ (encodeU32LE w16 ++ (encodeU32LE w17 ++ encodeU32LE 0#32)))))))))))))))))
        (∀ off (hoff : off < 80), memLoad8 M (base + off) = .ok (row[off]'(by simp [row, encodeU32LE, encodeU64LE]; omega))) →
        memLoad32LE M (base + P_OFF_FAMILY) = .ok w0 ∧
        memLoad32LE M (base + P_OFF_N) = .ok w1 ∧
        memLoad32LE M (base + P_OFF_H) = .ok w2 ∧
        memLoad32LE M (base + P_OFF_D) = .ok w3 ∧
        memLoad32LE M (base + P_OFF_HP) = .ok w4 ∧
        memLoad32LE M (base + P_OFF_A) = .ok w5 ∧
        memLoad32LE M (base + P_OFF_K) = .ok w6 ∧
        memLoad32LE M (base + P_OFF_M) = .ok w7 ∧
        memLoad32LE M (base + P_OFF_LEN1) = .ok w8 ∧
        memLoad32LE M (base + P_OFF_LEN) = .ok w9 ∧
        memLoad32LE M (base + P_OFF_MD_BYTES) = .ok w10 ∧
        memLoad32LE M (base + P_OFF_TREE_BYTES) = .ok w11 ∧
        memLoad32LE M (base + P_OFF_LEAF_BYTES) = .ok w12 ∧
        memLoad32LE M (base + P_OFF_SIG_BYTES) = .ok w13 ∧
        memLoad64LE M (base + P_OFF_TREE_MASK) = .ok w14 ∧
        memLoad32LE M (base + P_OFF_FORS_SIG_BYTES) = .ok w15 ∧
        memLoad32LE M (base + P_OFF_XMSS_SIG_BYTES) = .ok w16 ∧
        memLoad32LE M (base + P_OFF_LEAF_MASK) = .ok w17 := by
      intro M base w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 row hrb
      have g32 : ∀ off (w : BitVec 32) (hoff : off + 4 ≤ 80),
          row[off]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = w.truncate 8 →
          row[off + 1]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = (w >>> 8).truncate 8 →
          row[off + 2]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = (w >>> 16).truncate 8 →
          row[off + 3]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = (w >>> 24).truncate 8 →
          memLoad32LE M (base + off) = .ok w := fun off w hoff e0 e1 e2 e3 =>
        memLoad32LE_of_bytes
          (by simpa [Nat.add_assoc, e0] using hrb off (by omega))
          (by simpa [Nat.add_assoc, e1] using hrb (off + 1) (by omega))
          (by simpa [Nat.add_assoc, e2] using hrb (off + 2) (by omega))
          (by simpa [Nat.add_assoc, e3] using hrb (off + 3) (by omega))
      have g64 : ∀ off (w : BitVec 64) (hoff : off + 8 ≤ 80),
          row[off]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = w.truncate 8 →
          row[off + 1]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = (w >>> 8).truncate 8 →
          row[off + 2]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = (w >>> 16).truncate 8 →
          row[off + 3]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = (w >>> 24).truncate 8 →
          row[off + 4]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = (w >>> 32).truncate 8 →
          row[off + 5]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = (w >>> 40).truncate 8 →
          row[off + 6]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = (w >>> 48).truncate 8 →
          row[off + 7]'(by simp [row, encodeU32LE, encodeU64LE]; omega) = (w >>> 56).truncate 8 →
          memLoad64LE M (base + off) = .ok w := fun off w hoff e0 e1 e2 e3 e4 e5 e6 e7 =>
        memLoad64LE_of_bytes
          (by simpa [Nat.add_assoc, e0] using hrb off (by omega))
          (by simpa [Nat.add_assoc, e1] using hrb (off + 1) (by omega))
          (by simpa [Nat.add_assoc, e2] using hrb (off + 2) (by omega))
          (by simpa [Nat.add_assoc, e3] using hrb (off + 3) (by omega))
          (by simpa [Nat.add_assoc, e4] using hrb (off + 4) (by omega))
          (by simpa [Nat.add_assoc, e5] using hrb (off + 5) (by omega))
          (by simpa [Nat.add_assoc, e6] using hrb (off + 6) (by omega))
          (by simpa [Nat.add_assoc, e7] using hrb (off + 7) (by omega))
      exact ⟨
        g32 P_OFF_FAMILY w0 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_N w1 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_H w2 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_D w3 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_HP w4 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_A w5 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_K w6 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_M w7 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_LEN1 w8 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_LEN w9 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_MD_BYTES w10 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_TREE_BYTES w11 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_LEAF_BYTES w12 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_SIG_BYTES w13 (by decide) rfl rfl rfl rfl,
        g64 P_OFF_TREE_MASK w14 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl,
        g32 P_OFF_FORS_SIG_BYTES w15 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_XMSS_SIG_BYTES w16 (by decide) rfl rfl rfl rfl,
        g32 P_OFF_LEAF_MASK w17 (by decide) rfl rfl rfl rfl⟩
    exact hgen (writeBytes (initMem primitivesModule pages) ADDR_PARAMS paramTableBytes)
      (ADDR_PARAMS + pid * PARAM_STRIDE)
      (BitVec.ofNat 32 (familyBit p)) (BitVec.ofNat 32 p.n) (BitVec.ofNat 32 p.h)
      (BitVec.ofNat 32 p.d) (BitVec.ofNat 32 p.hp) (BitVec.ofNat 32 p.a) (BitVec.ofNat 32 p.k)
      (BitVec.ofNat 32 p.m) (BitVec.ofNat 32 p.len1) (BitVec.ofNat 32 p.len)
      (BitVec.ofNat 32 p.mdBytes) (BitVec.ofNat 32 p.treeBytes) (BitVec.ofNat 32 p.leafBytes)
      (BitVec.ofNat 32 p.sigBytes) (BitVec.ofNat 64 (2 ^ (p.h - p.hp) - 1))
      (BitVec.ofNat 32 p.forsSigBytes) (BitVec.ofNat 32 p.xmssSigBytes)
      (BitVec.ofNat 32 (2 ^ p.hp - 1)) (by
        intro off hoff
        have h1 := hb off hoff
        have heq : encodeParamRow p =
            encodeU32LE (BitVec.ofNat 32 (familyBit p)) ++ (encodeU32LE (BitVec.ofNat 32 p.n) ++
            (encodeU32LE (BitVec.ofNat 32 p.h) ++ (encodeU32LE (BitVec.ofNat 32 p.d) ++
            (encodeU32LE (BitVec.ofNat 32 p.hp) ++ (encodeU32LE (BitVec.ofNat 32 p.a) ++
            (encodeU32LE (BitVec.ofNat 32 p.k) ++ (encodeU32LE (BitVec.ofNat 32 p.m) ++
            (encodeU32LE (BitVec.ofNat 32 p.len1) ++ (encodeU32LE (BitVec.ofNat 32 p.len) ++
            (encodeU32LE (BitVec.ofNat 32 p.mdBytes) ++ (encodeU32LE (BitVec.ofNat 32 p.treeBytes) ++
            (encodeU32LE (BitVec.ofNat 32 p.leafBytes) ++ (encodeU32LE (BitVec.ofNat 32 p.sigBytes) ++
            (encodeU64LE (BitVec.ofNat 64 (2 ^ (p.h - p.hp) - 1)) ++ (encodeU32LE (BitVec.ofNat 32 p.forsSigBytes) ++
            (encodeU32LE (BitVec.ofNat 32 p.xmssSigBytes) ++ (encodeU32LE (BitVec.ofNat 32 (2 ^ p.hp - 1)) ++
            encodeU32LE 0#32))))))))))))))))) := by
          unfold encodeParamRow familyBit
          simp only [List.append_assoc]; rfl
        simpa [heq] using h1)
  exact hrow_ok (paramOfId pid) hbyte

/-! ## 2. Full Scratch Zeroization (`[4096 .. 65536)`) -/

def ScratchZeroFull (m : Mem) : Prop :=
  ∀ k, FULL_SCRATCH_BASE ≤ k → k < IO_BASE → m[k]? = some 0#8

theorem steps_zeroScratchFull {mod stk locs mem}
    (hsz : IO_BASE ≤ mem.size) :
    ∃ mem', Steps mod { stack := stk, locals := locs, mem := mem } zeroScratchFull
      .normal { stack := stk, locals := locs, mem := mem' }
      [.fill FULL_SCRATCH_BASE FULL_SCRATCH_LEN] ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      ScratchZeroFull mem' := by
  obtain ⟨mem', hfill, hmsz, hfr, hzero⟩ := memFill_ok (m := mem) (dst := FULL_SCRATCH_BASE) (b := 0#8) (len := FULL_SCRATCH_LEN) (by simp [FULL_SCRATCH_BASE, FULL_SCRATCH_LEN, IO_BASE] at hsz ⊢; omega)
  refine ⟨mem', ?_, hmsz, by simpa [FULL_SCRATCH_BASE, FULL_SCRATCH_LEN, IO_BASE] using hfr, ?_⟩
  · unfold zeroScratchFull
    apply step_u32; apply step_u32; apply step_u32
    have hfill' : memFill mem (BitVec.ofNat 32 FULL_SCRATCH_BASE).toNat ((BitVec.ofNat 32 0).truncate 8) (BitVec.ofNat 32 FULL_SCRATCH_LEN).toNat = .ok mem' := by
      simpa [FULL_SCRATCH_BASE, FULL_SCRATCH_LEN] using hfill
    have hst := step_memFill hfill' (steps_nil mod { stack := stk, locals := locs, mem := mem' })
    simpa [FULL_SCRATCH_BASE, FULL_SCRATCH_LEN] using hst
  · intro k hk1 hk2
    have hz := hzero k hk1 (by simp [FULL_SCRATCH_BASE, FULL_SCRATCH_LEN, IO_BASE] at hk2 ⊢; omega)
    obtain ⟨hlt, heq⟩ := memLoad8_ok_inv hz
    rw [getElem?_pos mem' k hlt, heq]

/-! ## 3. Lifted Primitive Calls on `slhDsaModule` -/

theorem slh_sha256_compress (blockPtr : Nat)
    (hBlockBase : ADDR_TAIL256 ≤ blockPtr) (hBlockBound : blockPtr + 64 < 2 ^ 32)
    (mem : Mem) (st : List (BitVec 32)) (block : List (BitVec 8))
    (hconst : ConstantsOK mem) (hst : ProofSha256.StAt mem st)
    (hblen : block.length = 64) (hbytes : readBytes mem blockPtr 64 = block)
    (hmem : blockPtr + 64 ≤ mem.size) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 blockPtr) :: stk, locals := locs, mem := mem }
        [.call FN_SHA256_COMPRESS] .normal { stack := stk, locals := locs, mem := mem' }
        (ProofSha256.sha256CompressTrace blockPtr)) ∧
      ProofSha256.StAt mem' (Spec.SHA256.compress st block) ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' ADDR_ST256 ADDR_TAIL256 := by
  obtain ⟨mem', hst', h1, h2, h3⟩ := ProofSha256.fnSha256Compress_verified blockPtr hBlockBase hBlockBound mem st block hconst hst hblen hbytes hmem
  exact ⟨mem', fun stk locs => steps_mod_extend slhDsaModule_extends_primitives (hst' stk locs), h1, h2, h3⟩

theorem slh_sha256_core_inner (msgPtr msgLen outPtr : Nat)
    (hMsgBase : ADDR_TAIL256 + 128 ≤ msgPtr) (hMsgBound : msgPtr + msgLen < 2 ^ 32)
    (hMsgSmall : msgLen < 2 ^ 30) (hOutBase : ADDR_TAIL256 + 128 ≤ outPtr) (hOutBound : outPtr + 32 < 2 ^ 32)
    (mem : Mem) (msg : Spec.Bytes) (hconst : ConstantsOK mem)
    (hmlen : msg.length = msgLen) (hmbytes : readBytes mem msgPtr msgLen = msg)
    (hmsz : msgPtr + msgLen ≤ mem.size) (hosz : outPtr + 32 ≤ mem.size) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 msgLen) ::
                   .i32 (BitVec.ofNat 32 msgPtr) :: .i32 (BitVec.ofNat 32 0) ::
                   .i32 (BitVec.ofNat 32 0) :: stk, locals := locs, mem := mem }
        [.call FN_SHA256_CORE_INNER] .normal { stack := stk, locals := locs, mem := mem' }
        (ProofSha256.sha256CoreInnerTrace 0 0 msgPtr msgLen outPtr)) ∧
      mem'.size = mem.size ∧
      MemEqOutside2 mem mem' ADDR_ST256 (ADDR_TAIL256 + 128) outPtr (outPtr + 32) ∧
      readBytes mem' outPtr 32 = Spec.sha256 msg := by
  obtain ⟨mem', hst', h1, h2, h3⟩ := ProofSha256.fnSha256CoreInner_verified 0 0 msgPtr msgLen outPtr
    (Or.inl rfl) hMsgBase hMsgBound hMsgSmall hOutBase hOutBound mem [] msg hconst
    (fun h => by cases h) (fun _ => rfl) hmlen hmbytes hmsz hosz
  exact ⟨mem', fun stk locs => steps_mod_extend slhDsaModule_extends_primitives (hst' stk locs), h1, h2, by simpa using h3.2⟩

theorem slh_sha512_compress (blockPtr : Nat)
    (hBlockBase : ADDR_TAIL512 ≤ blockPtr) (hBlockBound : blockPtr + 128 < 2 ^ 32)
    (mem : Mem) (st : List (BitVec 64)) (block : List (BitVec 8))
    (hconst : ConstantsOK mem) (hst : ProofSha512.StAt mem st)
    (hblen : block.length = 128) (hbytes : readBytes mem blockPtr 128 = block)
    (hmem : blockPtr + 128 ≤ mem.size) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 blockPtr) :: stk, locals := locs, mem := mem }
        [.call FN_SHA512_COMPRESS] .normal { stack := stk, locals := locs, mem := mem' }
        (ProofSha512.sha512CompressTrace blockPtr)) ∧
      ProofSha512.StAt mem' (Spec.SHA512.compress st block) ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' ADDR_ST512 ADDR_TAIL512 := by
  obtain ⟨mem', hst', h1, h2, h3⟩ := ProofSha512.fnSha512Compress_verified blockPtr hBlockBase hBlockBound mem st block hconst hst hblen hbytes hmem
  exact ⟨mem', fun stk locs => steps_mod_extend slhDsaModule_extends_primitives (hst' stk locs), h1, h2, h3⟩

theorem slh_sha512_core_inner (msgPtr msgLen outPtr : Nat)
    (hMsgBase : ADDR_TAIL512 + 256 ≤ msgPtr) (hMsgBound : msgPtr + msgLen < 2 ^ 32)
    (hMsgSmall : msgLen < 2 ^ 30) (hOutBase : ADDR_TAIL512 + 256 ≤ outPtr) (hOutBound : outPtr + 64 < 2 ^ 32)
    (mem : Mem) (msg : Spec.Bytes) (hconst : ConstantsOK mem)
    (hmlen : msg.length = msgLen) (hmbytes : readBytes mem msgPtr msgLen = msg)
    (hmsz : msgPtr + msgLen ≤ mem.size) (hosz : outPtr + 64 ≤ mem.size) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 msgLen) ::
                   .i32 (BitVec.ofNat 32 msgPtr) :: .i32 (BitVec.ofNat 32 0) ::
                   .i32 (BitVec.ofNat 32 0) :: stk, locals := locs, mem := mem }
        [.call FN_SHA512_CORE_INNER] .normal { stack := stk, locals := locs, mem := mem' }
        (ProofSha512.sha512CoreInnerTrace 0 0 msgPtr msgLen outPtr)) ∧
      mem'.size = mem.size ∧
      MemEqOutside2 mem mem' ADDR_ST512 (ADDR_TAIL512 + 256) outPtr (outPtr + 64) ∧
      readBytes mem' outPtr 64 = Spec.sha512 msg := by
  obtain ⟨mem', hst', h1, h2, h3⟩ := ProofSha512.fnSha512CoreInner_verified 0 0 msgPtr msgLen outPtr
    (Or.inl rfl) hMsgBase hMsgBound hMsgSmall hOutBase hOutBound mem [] msg hconst
    (fun h => by cases h) (fun _ => rfl) hmlen hmbytes hmsz hosz
  exact ⟨mem', fun stk locs => steps_mod_extend slhDsaModule_extends_primitives (hst' stk locs), h1, h2, by simpa using h3.2⟩

theorem slh_keccak_permute (mem : Mem) (a : Spec.Keccak.State)
    (ha : a.size = 25) (hconst : ConstantsOK mem)
    (hlanes : ∀ i, i < 25 → memLoad64LE mem (ADDR_KECCAK_A + 8 * i) = .ok a[i]!) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := stk, locals := locs, mem := mem } [.call FN_KECCAK_PERMUTE]
        .normal { stack := stk, locals := locs, mem := mem' } ProofShake256.keccakPermuteTrace) ∧
      (∀ i, i < 25 → memLoad64LE mem' (ADDR_KECCAK_A + 8 * i) = .ok (Spec.Keccak.permute a)[i]!) ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' ADDR_KECCAK_A (ADDR_KECCAK_D + 40) := by
  obtain ⟨mem', hst', h1, h2, h3⟩ := ProofShake256.fnKeccakPermute_verified_explicit mem a ha hconst hlanes
  exact ⟨mem', fun stk locs => steps_mod_extend slhDsaModule_extends_primitives (hst' stk locs), h1, h2, h3⟩

/-! ## 4. Small Helper Step Rules -/

theorem steps_setParamBase {mod paramIdLoc pBaseLoc pid stk locs mem}
    (hp : locs[paramIdLoc]? = some (.i32 (BitVec.ofNat 32 pid)))
    (hsz : pBaseLoc < locs.size) :
    Steps mod { stack := stk, locals := locs, mem := mem }
      (setParamBase paramIdLoc pBaseLoc) .normal
      { stack := stk, locals := locs.set! pBaseLoc (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE))), mem := mem }
      [] := by
  unfold setParamBase
  apply step_u32; apply step_localGet hp; apply step_u32; apply step_i32Mul; apply step_i32Add
  have h1 : BitVec.ofNat 32 ADDR_PARAMS + BitVec.ofNat 32 pid * BitVec.ofNat 32 PARAM_STRIDE =
      BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE) := by simp [BitVec.ofNat_add, BitVec.ofNat_mul]
  rw [h1]
  exact step_localSet hsz (steps_nil _ _)

theorem steps_storeBE32Off {mod ptrLoc off valLoc ptr stk locs mem w}
    (hptr32 : ptr + off + 4 < 2 ^ 32) (hbound : ptr + off + 4 ≤ mem.size)
    (hpl : locs[ptrLoc]? = some (.i32 (BitVec.ofNat 32 ptr)))
    (hvl : locs[valLoc]? = some (.i32 w)) :
    ∃ mem', Steps mod { stack := stk, locals := locs, mem := mem } (storeBE32Off ptrLoc off valLoc)
      .normal { stack := stk, locals := locs, mem := mem' }
      [.store (ptr + off) 1, .store (ptr + off + 1) 1, .store (ptr + off + 2) 1, .store (ptr + off + 3) 1] ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' (ptr + off) (ptr + off + 4) ∧
      readBytes mem' (ptr + off) 4 = Spec.toByte w.toNat 4 := by
  have hp : (BitVec.ofNat 32 ptr).toNat = ptr := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptr < 2 ^ 32)]
  obtain ⟨m1, hs1, sz1, f1, l1⟩ := memStore8_ok (m := mem) (addr := ptr + off) (b := (w >>> 24).truncate 8) (by omega)
  obtain ⟨m2, hs2, sz2, f2, l2⟩ := memStore8_ok (m := m1) (addr := ptr + off + 1) (b := (w >>> 16).truncate 8) (by omega)
  obtain ⟨m3, hs3, sz3, f3, l3⟩ := memStore8_ok (m := m2) (addr := ptr + off + 2) (b := (w >>> 8).truncate 8) (by omega)
  obtain ⟨m4, hs4, sz4, f4, l4⟩ := memStore8_ok (m := m3) (addr := ptr + off + 3) (b := w.truncate 8) (by omega)
  have hf : MemEqOutside mem m4 (ptr + off) (ptr + off + 4) :=
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f1) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f2) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f3) (memEqOutside_mono (by omega) (by omega) f4)
  refine ⟨m4, ?_, by omega, hf, ?_⟩
  · unfold storeBE32Off
    have htr : [WasmLeak.store (ptr + off) 1, .store (ptr + off + 1) 1, .store (ptr + off + 2) 1, .store (ptr + off + 3) 1] =
        [.store ((BitVec.ofNat 32 ptr).toNat + off) 1, .store ((BitVec.ofNat 32 ptr).toNat + (off + 1)) 1,
         .store ((BitVec.ofNat 32 ptr).toNat + (off + 2)) 1, .store ((BitVec.ofNat 32 ptr).toNat + (off + 3)) 1] := by
      simp [hp, Nat.add_assoc]
    rw [htr]
    apply step_localGet hpl; apply step_localGet hvl; apply step_u32; apply step_i32ShrU
    apply step_i32Store8 (by simpa [hp, Nat.add_assoc] using hs1)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u32; apply step_i32ShrU
    apply step_i32Store8 (by simpa [hp, Nat.add_assoc] using hs2)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u32; apply step_i32ShrU
    apply step_i32Store8 (by simpa [hp, Nat.add_assoc] using hs3)
    apply step_localGet hpl; apply step_localGet hvl
    apply step_i32Store8 (by simpa [hp, Nat.add_assoc] using hs4)
    exact steps_nil _ _
  · rw [toByte4_eq]
    have e0 : memLoad8 m4 (ptr + off + 0) = .ok ((w >>> 24).truncate 8) := by
      rw [Nat.add_zero, memLoad8_frame f4 (Or.inl (by omega)), memLoad8_frame f3 (Or.inl (by omega)), memLoad8_frame f2 (Or.inl (by omega))]; exact l1
    have e1 : memLoad8 m4 (ptr + off + 1) = .ok ((w >>> 16).truncate 8) := by
      rw [memLoad8_frame f4 (Or.inl (by omega)), memLoad8_frame f3 (Or.inl (by omega))]; exact l2
    have e2 : memLoad8 m4 (ptr + off + 2) = .ok ((w >>> 8).truncate 8) := by
      rw [memLoad8_frame f4 (Or.inl (by omega))]; exact l3
    have e3 : memLoad8 m4 (ptr + off + 3) = .ok (w.truncate 8) := l4
    have hrb := readBytes_eq_of_memLoad8 (m := m4) (src := ptr + off)
      (bs := [(w >>> 24).truncate 8, (w >>> 16).truncate 8, (w >>> 8).truncate 8, w.truncate 8])
      (by intro i hi; match i with | 0 => exact e0 | 1 => exact e1 | 2 => exact e2 | 3 => exact e3)
    simpa using hrb

theorem steps_storeBE64Off {mod ptrLoc off valLoc ptr stk locs mem w}
    (hptr32 : ptr + off + 8 < 2 ^ 32) (hbound : ptr + off + 8 ≤ mem.size)
    (hpl : locs[ptrLoc]? = some (.i32 (BitVec.ofNat 32 ptr)))
    (hvl : locs[valLoc]? = some (.i64 w)) :
    ∃ mem', Steps mod { stack := stk, locals := locs, mem := mem } (storeBE64Off ptrLoc off valLoc)
      .normal { stack := stk, locals := locs, mem := mem' }
      [.store (ptr + off) 1, .store (ptr + off + 1) 1, .store (ptr + off + 2) 1, .store (ptr + off + 3) 1,
       .store (ptr + off + 4) 1, .store (ptr + off + 5) 1, .store (ptr + off + 6) 1, .store (ptr + off + 7) 1] ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' (ptr + off) (ptr + off + 8) ∧
      readBytes mem' (ptr + off) 8 = Spec.toByte w.toNat 8 := by
  have hp : (BitVec.ofNat 32 ptr).toNat = ptr := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptr < 2 ^ 32)]
  have htr : ∀ x : BitVec 64, (x.truncate 32).truncate 8 = x.truncate 8 := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp
  obtain ⟨m1, hs1, sz1, f1, l1⟩ := memStore8_ok (m := mem) (addr := ptr + off) (b := (w >>> 56).truncate 8) (by omega)
  obtain ⟨m2, hs2, sz2, f2, l2⟩ := memStore8_ok (m := m1) (addr := ptr + off + 1) (b := (w >>> 48).truncate 8) (by omega)
  obtain ⟨m3, hs3, sz3, f3, l3⟩ := memStore8_ok (m := m2) (addr := ptr + off + 2) (b := (w >>> 40).truncate 8) (by omega)
  obtain ⟨m4, hs4, sz4, f4, l4⟩ := memStore8_ok (m := m3) (addr := ptr + off + 3) (b := (w >>> 32).truncate 8) (by omega)
  obtain ⟨m5, hs5, sz5, f5, l5⟩ := memStore8_ok (m := m4) (addr := ptr + off + 4) (b := (w >>> 24).truncate 8) (by omega)
  obtain ⟨m6, hs6, sz6, f6, l6⟩ := memStore8_ok (m := m5) (addr := ptr + off + 5) (b := (w >>> 16).truncate 8) (by omega)
  obtain ⟨m7, hs7, sz7, f7, l7⟩ := memStore8_ok (m := m6) (addr := ptr + off + 6) (b := (w >>> 8).truncate 8) (by omega)
  obtain ⟨m8, hs8, sz8, f8, l8⟩ := memStore8_ok (m := m7) (addr := ptr + off + 7) (b := w.truncate 8) (by omega)
  have hf : MemEqOutside mem m8 (ptr + off) (ptr + off + 8) :=
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f1) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f2) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f3) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f4) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f5) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f6) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f7) (memEqOutside_mono (by omega) (by omega) f8)
  refine ⟨m8, ?_, by omega, hf, ?_⟩
  · unfold storeBE64Off
    have htrL : [WasmLeak.store (ptr + off) 1, .store (ptr + off + 1) 1, .store (ptr + off + 2) 1, .store (ptr + off + 3) 1,
        .store (ptr + off + 4) 1, .store (ptr + off + 5) 1, .store (ptr + off + 6) 1, .store (ptr + off + 7) 1] =
        [.store ((BitVec.ofNat 32 ptr).toNat + off) 1, .store ((BitVec.ofNat 32 ptr).toNat + (off + 1)) 1,
         .store ((BitVec.ofNat 32 ptr).toNat + (off + 2)) 1, .store ((BitVec.ofNat 32 ptr).toNat + (off + 3)) 1,
         .store ((BitVec.ofNat 32 ptr).toNat + (off + 4)) 1, .store ((BitVec.ofNat 32 ptr).toNat + (off + 5)) 1,
         .store ((BitVec.ofNat 32 ptr).toNat + (off + 6)) 1, .store ((BitVec.ofNat 32 ptr).toNat + (off + 7)) 1] := by
      simp [hp, Nat.add_assoc]
    rw [htrL]
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp, Nat.add_assoc] using hs1)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp, Nat.add_assoc] using hs2)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp, Nat.add_assoc] using hs3)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp, Nat.add_assoc] using hs4)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp, Nat.add_assoc] using hs5)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp, Nat.add_assoc] using hs6)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp, Nat.add_assoc] using hs7)
    apply step_localGet hpl; apply step_localGet hvl; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp, Nat.add_assoc] using hs8)
    exact steps_nil _ _
  · rw [toByte8_eq]
    have e0 : memLoad8 m8 (ptr + off + 0) = .ok ((w >>> 56).truncate 8) := by
      rw [Nat.add_zero, memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega)),
          memLoad8_frame f6 (Or.inl (by omega)), memLoad8_frame f5 (Or.inl (by omega)),
          memLoad8_frame f4 (Or.inl (by omega)), memLoad8_frame f3 (Or.inl (by omega)),
          memLoad8_frame f2 (Or.inl (by omega))]; exact l1
    have e1 : memLoad8 m8 (ptr + off + 1) = .ok ((w >>> 48).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega)),
          memLoad8_frame f6 (Or.inl (by omega)), memLoad8_frame f5 (Or.inl (by omega)),
          memLoad8_frame f4 (Or.inl (by omega)), memLoad8_frame f3 (Or.inl (by omega))]; exact l2
    have e2 : memLoad8 m8 (ptr + off + 2) = .ok ((w >>> 40).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega)),
          memLoad8_frame f6 (Or.inl (by omega)), memLoad8_frame f5 (Or.inl (by omega)),
          memLoad8_frame f4 (Or.inl (by omega))]; exact l3
    have e3 : memLoad8 m8 (ptr + off + 3) = .ok ((w >>> 32).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega)),
          memLoad8_frame f6 (Or.inl (by omega)), memLoad8_frame f5 (Or.inl (by omega))]; exact l4
    have e4 : memLoad8 m8 (ptr + off + 4) = .ok ((w >>> 24).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega)),
          memLoad8_frame f6 (Or.inl (by omega))]; exact l5
    have e5 : memLoad8 m8 (ptr + off + 5) = .ok ((w >>> 16).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega))]; exact l6
    have e6 : memLoad8 m8 (ptr + off + 6) = .ok ((w >>> 8).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega))]; exact l7
    have e7 : memLoad8 m8 (ptr + off + 7) = .ok (w.truncate 8) := l8
    have hrb := readBytes_eq_of_memLoad8 (m := m8) (src := ptr + off)
      (bs := [(w >>> 56).truncate 8, (w >>> 48).truncate 8, (w >>> 40).truncate 8, (w >>> 32).truncate 8,
              (w >>> 24).truncate 8, (w >>> 16).truncate 8, (w >>> 8).truncate 8, w.truncate 8])
      (by intro i hi; match i with
          | 0 => exact e0 | 1 => exact e1 | 2 => exact e2 | 3 => exact e3
          | 4 => exact e4 | 5 => exact e5 | 6 => exact e6 | 7 => exact e7)
    simpa using hrb

end Wasm.SlhRules
