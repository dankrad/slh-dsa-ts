import Wasm.ProofSlhBase

/-!
# SLH-DSA FORS & Authentication-Path Climb WebAssembly Proofs (`Wasm.ProofSlhFors`)

Proves functional correctness, memory framing (preserving constants and `[16384..16736)` /
`[16940..20480)`, including `ADDR_SLH_R` and `ADDR_SLH_DIGEST`), and universal constant-time
leakage traces for:
1. `FN_CLIMB` (`fnClimb_verified`)
2. `FN_FORS_NODE` (`fnForsNode_verified`)
3. `FN_FORS_SIGN` (`fnForsSign_verified`)
4. `FN_FORS_PK_FROM_SIG` (`fnForsPkFromSig_verified`)

All theorems are parameterized over `(H : SlhHashContract)`.
-/

namespace Wasm.ProofSlhFors

open Wasm
open Wasm.Rules
open Wasm.ProofHelpers
open Wasm.PrimitivesModule
open Wasm.SlhDsaModule
open Wasm.SlhRules
open Wasm.ProofSlhBase

/-! ## 0. Shared Memory, Byte-Slicing, BitVec, and Spec Helpers -/

/-- Addresses untouched by `FN_SLH_HASH` aside from its `outPtr` write target:
    read-only constants `[0..4096)`, SHA-256/512 streaming state `[16384..16736)`,
    `[16940..20480)` (covering `ADDR_SLH_R` and `ADDR_SLH_DIGEST`), and `[24640..)`. -/
def OutsideHashScratch (k : Nat) : Prop :=
  k < FULL_SCRATCH_BASE ∨
  (16384 ≤ k ∧ k < ADDR_STR_KECCAK_A) ∨
  (ADDR_STR_KECCAK_POS + 4 ≤ k ∧ k < ADDR_HASH_IN) ∨
  ADDR_HASH_OUT + 64 ≤ k

private theorem hashFrame_of_outside {m m' : Mem} {outPtr n k : Nat}
    (hf : HashFrame m m' outPtr n) (hk : OutsideHashScratch k)
    (hout : k < outPtr ∨ outPtr + n ≤ k)
    (h1 : k < m.size) (h2 : k < m'.size) : m[k]'h1 = m'[k]'h2 := by
  apply hf.2 k _ h1 h2
  rcases hk with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨h, hout⟩))

private theorem readBytes_len (m : Mem) (src len : Nat) : (readBytes m src len).length = len := by
  simp [readBytes]

private theorem readBytes_append (m : Mem) (src l1 l2 : Nat) :
    readBytes m src (l1 + l2) = readBytes m src l1 ++ readBytes m (src + l1) l2 := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.add_assoc]

private theorem readBytes_drop_take (m : Mem) (src total off len : Nat) (h : off + len ≤ total) :
    ((readBytes m src total).drop off).take len = readBytes m (src + off) len := by
  have htot : total = off + (len + (total - (off + len))) := by omega
  rw [htot, readBytes_append, readBytes_append]
  rw [List.drop_append_of_le_length (by simp [readBytes]),
      List.drop_eq_nil_of_le (by simp [readBytes]), List.nil_append,
      List.take_append_of_le_length (by simp [readBytes]),
      List.take_of_length_le (by simp [readBytes])]

private theorem readBytes_block (p : Spec.Params) (m : Mem) (src total i : Nat)
    (h : (i + 1) * p.n ≤ total) :
    Spec.block p (readBytes m src total) i = readBytes m (src + i * p.n) p.n := by
  unfold Spec.block
  exact readBytes_drop_take m src total (i * p.n) p.n (by rw [Nat.succ_mul] at h; exact h)

private theorem readBytes_eq_of_blocks (m : Mem) (base blkLen : Nat) (f : Nat → Spec.Bytes) :
    ∀ count,
      (∀ j, j < count → readBytes m (base + j * blkLen) blkLen = f j) →
      readBytes m base (count * blkLen) = (List.range count).flatMap f
  | 0, _ => by simp [readBytes]
  | count + 1, hf => by
    rw [Nat.succ_mul, readBytes_append, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [readBytes_eq_of_blocks m base blkLen f count (fun j hj => hf j (by omega)),
        hf count (by omega)]

private theorem readBytes_congr {m m' : Mem} {src len : Nat}
    (hsz : m.size = m'.size)
    (heq : ∀ k, src ≤ k → k < src + len → ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2) :
    readBytes m' src len = readBytes m src len := by
  unfold readBytes
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  by_cases hlt : src + i < m.size
  · have hlt' : src + i < m'.size := by omega
    simp only [hlt, hlt', ↓reduceDIte]
    exact (heq (src + i) (by omega) (by omega) hlt hlt').symm
  · have hlt' : ¬(src + i < m'.size) := by omega
    simp [hlt, hlt']

private theorem memLoad32LE_congr {m m' : Mem} {a : Nat}
    (hsz : m.size = m'.size)
    (heq : ∀ k, a ≤ k → k < a + 4 → ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2) :
    memLoad32LE m' a = memLoad32LE m a := by
  unfold memLoad32LE
  by_cases h : a + 4 ≤ m.size
  · have h' : a + 4 ≤ m'.size := by omega
    simp only [h, h', ↓reduceDIte]
    congr 1
    rw [← heq a (by omega) (by omega) (by omega) (by omega),
        ← heq (a + 1) (by omega) (by omega) (by omega) (by omega),
        ← heq (a + 2) (by omega) (by omega) (by omega) (by omega),
        ← heq (a + 3) (by omega) (by omega) (by omega) (by omega)]
  · have h' : ¬(a + 4 ≤ m'.size) := by omega
    simp [h', hsz]

private theorem memLoad8_of_readBytes {m : Mem} {src len i : Nat} {bs : Spec.Bytes}
    (hfit : src + len ≤ m.size) (hbytes : readBytes m src len = bs) (hi : i < len) :
    memLoad8 m (src + i) = .ok (bs[i]'(by rw [← hbytes, readBytes_len]; exact hi)) := by
  have hlt : src + i < m.size := by omega
  have hget : (readBytes m src len)[i]'(by rw [readBytes_len]; exact hi) = m[src + i]'hlt := by
    simp [readBytes, hlt]
  unfold memLoad8
  simp only [hlt, ↓reduceDIte]
  congr 1
  rw [← hget]
  subst hbytes
  rfl

private theorem bv32_shl_nat {a s : Nat} (ha : a * 2 ^ s < 2 ^ 32) (hs : s < 32) :
    BitVec.ofNat 32 a <<< ((BitVec.ofNat 32 s).toNat % 32) = BitVec.ofNat 32 (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have ha32 : a < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a h1) ha
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt ha32, Nat.mod_eq_of_lt (by omega : s < 2 ^ 32), Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ha]

private theorem bv32_shr_nat {a s : Nat} (ha : a < 2 ^ 32) (hs : s < 32) :
    BitVec.ofNat 32 a >>> ((BitVec.ofNat 32 s).toNat % 32) = BitVec.ofNat 32 (a / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  have hd : a / 2 ^ s < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : s < 2 ^ 32), Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hd]

private theorem bv32_and_one (a : Nat) :
    BitVec.ofNat 32 a &&& BitVec.ofNat 32 1 = BitVec.ofNat 32 (a % 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := BitVec.toNat_and (BitVec.ofNat 32 a) (BitVec.ofNat 32 1)
  rw [h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (1 : Nat) % 2 ^ 32 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hdvd : 2 ∣ 2 ^ 32 := by decide
  rw [Nat.pow_one, Nat.mod_mod_of_dvd _ hdvd,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt a (by decide)) (by decide))]

private theorem bv32_xor_one {a : Nat} (ha : a < 2 ^ 32) (hx : (a ^^^ 1) < 2 ^ 32) :
    BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 1 = BitVec.ofNat 32 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv32_toNat_lt ha, bv32_toNat_lt (by decide : 1 < 2 ^ 32), bv32_toNat_lt hx]

private theorem xor_one_lt_pow {x k : Nat} (hk : 1 ≤ k) (hx : x < 2 ^ k) : (x ^^^ 1) < 2 ^ k :=
  Nat.xor_lt_two_pow hx (Nat.one_lt_pow (by omega) (by decide))

private theorem div_pow_mod_two_eq {x y h j : Nat} (hj : j < h) (hmod : x % 2 ^ h = y % 2 ^ h) :
    (x / 2 ^ j) % 2 = (y / 2 ^ j) % 2 := by
  have h1 : 2 ^ h = 2 ^ (h - j) * 2 ^ j := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have h2 : (x % 2 ^ h) / 2 ^ j = (x / 2 ^ j) % 2 ^ (h - j) := by
    rw [h1, Nat.mod_mul_left_div_self]
  have h3 : (y % 2 ^ h) / 2 ^ j = (y / 2 ^ j) % 2 ^ (h - j) := by
    rw [h1, Nat.mod_mul_left_div_self]
  have hdvd : 2 ∣ 2 ^ (h - j) := by
    have hk : h - j = (h - j - 1) + 1 := by omega
    rw [hk, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  rw [← Nat.mod_mod_of_dvd (x / 2 ^ j) hdvd, ← h2, hmod, h3, Nat.mod_mod_of_dvd (y / 2 ^ j) hdvd]

private theorem bv8_zext_trunc (a : BitVec 8) : (a.zeroExtend 32).truncate 8 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_swap_zero (a b : BitVec 8) :
    let nb := a.zeroExtend 32
    let ab := b.zeroExtend 32
    let diff := (nb ^^^ ab) &&& (BitVec.ofNat 32 0 - BitVec.ofNat 32 0)
    (nb ^^^ diff).truncate 8 = a ∧ (ab ^^^ diff).truncate 8 = b := by
  have h0 : (BitVec.ofNat 32 0 - BitVec.ofNat 32 0) = 0#32 := by decide
  simp only [h0, BitVec.and_zero, BitVec.xor_zero]
  exact ⟨bv8_zext_trunc a, bv8_zext_trunc b⟩

private theorem bv32_swap_one (a b : BitVec 8) :
    let nb := a.zeroExtend 32
    let ab := b.zeroExtend 32
    let diff := (nb ^^^ ab) &&& (BitVec.ofNat 32 0 - BitVec.ofNat 32 1)
    (nb ^^^ diff).truncate 8 = b ∧ (ab ^^^ diff).truncate 8 = a := by
  have hmask : (BitVec.ofNat 32 0 - BitVec.ofNat 32 1) = BitVec.allOnes 32 := by decide
  simp only [hmask, BitVec.and_allOnes]
  constructor
  · rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]; exact bv8_zext_trunc b
  · rw [BitVec.xor_comm (a.zeroExtend 32) (b.zeroExtend 32), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    exact bv8_zext_trunc a

private theorem paramOfId_fors_bounds {pid : Nat} (hpid : pid < 12) :
    16 ≤ (paramOfId pid).n ∧ (paramOfId pid).n ≤ 32 ∧ 1 ≤ (paramOfId pid).a ∧ (paramOfId pid).a ≤ 14 ∧
    1 ≤ (paramOfId pid).k ∧ (paramOfId pid).k ≤ 35 ∧
    (paramOfId pid).mdBytes = ((paramOfId pid).k * (paramOfId pid).a + 7) / 8 ∧
    (paramOfId pid).forsSigBytes = (paramOfId pid).k * (1 + (paramOfId pid).a) * (paramOfId pid).n ∧
    (paramOfId pid).mdBytes ≤ 64 ∧ (paramOfId pid).forsSigBytes ≤ 16800 ∧
    (paramOfId pid).k * (paramOfId pid).n ≤ 1152 ∧
    (paramOfId pid).k * 2 ^ (paramOfId pid).a ≤ 573440 := by
  have hv := paramOfId_valid hpid
  have hn16 : 16 ≤ (paramOfId pid).n := by rcases hv.n_cases with h | h | h <;> omega
  have hn32 : (paramOfId pid).n ≤ 32 := by rcases hv.n_cases with h | h | h <;> omega
  have ha1 : 1 ≤ (paramOfId pid).a := hv.a_pos
  have ha14 : (paramOfId pid).a ≤ 14 := hv.a_le
  have hk1 : 1 ≤ (paramOfId pid).k := hv.k_pos
  have hk35 : (paramOfId pid).k ≤ 35 := hv.k_le
  have hka : (paramOfId pid).k * (paramOfId pid).a ≤ 490 :=
    Nat.le_trans (Nat.mul_le_mul hk35 ha14) (by decide)
  have hmd : (paramOfId pid).mdBytes ≤ 64 := by
    simp only [Spec.Params.mdBytes]; omega
  have hfs : (paramOfId pid).forsSigBytes ≤ 16800 := by
    simp only [Spec.Params.forsSigBytes]
    have h1 : (paramOfId pid).k * (1 + (paramOfId pid).a) ≤ 35 * 15 :=
      Nat.mul_le_mul hk35 (by omega)
    exact Nat.le_trans (Nat.mul_le_mul h1 hn32) (by decide)
  have hkn : (paramOfId pid).k * (paramOfId pid).n ≤ 1152 :=
    Nat.le_trans (Nat.mul_le_mul hk35 hn32) (by decide)
  have hpow : 2 ^ (paramOfId pid).a ≤ 16384 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) ha14) (by decide)
  have hkpow : (paramOfId pid).k * 2 ^ (paramOfId pid).a ≤ 573440 :=
    Nat.le_trans (Nat.mul_le_mul hk35 hpow) (by decide)
  exact ⟨hn16, hn32, ha1, ha14, hk1, hk35, rfl, rfl, hmd, hfs, hkn, hkpow⟩

private theorem forsNode_len {p : Spec.Params} (hp : p.Valid)
    (skSeed pkSeed : Spec.Bytes) (adrs : Spec.Adrs) :
    ∀ z i, (Spec.forsNode p skSeed i z pkSeed adrs).length = p.n
  | 0, i => by
    have h := slhHashSpec_len (isHT := 0) (layer := adrs.layer) (tree := adrs.tree)
      (typ := adrs.typ) (kp := adrs.keypair) (w2 := 0) (w3 := i)
      (pkSeed := pkSeed) (msg := Spec.forsSkGen p skSeed pkSeed adrs i) hp
    simpa [Spec.forsNode, slhHashSpec] using h
  | z + 1, i => by
    have h := slhHashSpec_len (isHT := 1) (layer := adrs.layer) (tree := adrs.tree)
      (typ := adrs.typ) (kp := adrs.keypair) (w2 := z + 1) (w3 := i)
      (pkSeed := pkSeed)
      (msg := Spec.forsNode p skSeed (2 * i) z pkSeed adrs ++ Spec.forsNode p skSeed (2 * i + 1) z pkSeed adrs) hp
    simpa [Spec.forsNode, slhHashSpec, Spec.T, Spec.H] using h

private def climbStep (p : Spec.Params) (idx : Nat) (auth pkSeed : Spec.Bytes) (adrs : Spec.Adrs)
    (st : Spec.Bytes × Nat) (j : Nat) : Spec.Bytes × Nat :=
  let (node, ti) := st
  if (idx / 2 ^ j) % 2 = 0 then
    let ti := ti / 2
    (Spec.H p pkSeed { adrs with word2 := j + 1, word3 := ti } (node ++ Spec.block p auth j), ti)
  else
    let ti := (ti - 1) / 2
    (Spec.H p pkSeed { adrs with word2 := j + 1, word3 := ti } (Spec.block p auth j ++ node), ti)

private theorem climb_eq_foldl (p : Spec.Params) (node : Spec.Bytes) (idx treeIdx : Nat)
    (auth : Spec.Bytes) (height : Nat) (pkSeed : Spec.Bytes) (adrs : Spec.Adrs) :
    Spec.climb p node idx treeIdx auth height pkSeed adrs =
      ((List.range height).foldl (climbStep p idx auth pkSeed adrs) (node, treeIdx)).1 := rfl

private theorem base2b_getElem!_lt (x : Spec.Bytes) (b count i : Nat) (hi : i < count) :
    (Spec.base2b x b count)[i]! < 2 ^ b := by
  have hlen : i < (Spec.base2b x b count).length := by rw [base2b_len]; exact hi
  rw [getElem!_pos (Spec.base2b x b count) i hlen, base2b_getElem x b count i hi]
  exact Nat.mod_lt _ (Nat.one_le_pow b 2 (by decide))

private theorem disj_of_range {a len lo hi k : Nat}
    (hdisj : a + len ≤ lo ∨ hi ≤ a) (hk1 : a ≤ k) (hk2 : k < a + len) :
    k < lo ∨ hi ≤ k :=
  hdisj.elim (fun h => Or.inl (Nat.lt_of_lt_of_le hk2 h)) (fun h => Or.inr (Nat.le_trans h hk1))

private theorem step_loadParam32 {mod pBaseLoc dstLoc off pid stk locs mem v}
    (hpBase : locs[pBaseLoc]? = some (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE))))
    (hpid : pid < 12)
    (hload : memLoad32LE mem (ADDR_PARAMS + pid * PARAM_STRIDE + off) = .ok v)
    (hsz : dstLoc < locs.size) :
    Steps mod { stack := stk, locals := locs, mem := mem }
      (loadParam32 pBaseLoc off ++ [.localSet dstLoc]) .normal
      { stack := stk, locals := locs.set! dstLoc (.i32 v), mem := mem }
      [.load (ADDR_PARAMS + pid * PARAM_STRIDE + off) 4] := by
  have hbase32 : (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)).toNat + off =
      ADDR_PARAMS + pid * PARAM_STRIDE + off := by
    simp [ADDR_PARAMS, PARAM_STRIDE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1280 + pid * 80 < 2 ^ 32)]
  unfold loadParam32; simp only [List.cons_append, List.nil_append]
  apply step_localGet hpBase
  rw [show WasmLeak.load (ADDR_PARAMS + pid * PARAM_STRIDE + off) 4 =
      WasmLeak.load ((BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)).toNat + off) 4 by rw [hbase32]]
  apply step_i32Load (by rw [hbase32]; exact hload)
  exact step_localSet hsz (steps_nil _ _)

/-! ## 1. Proof of `FN_CLIMB` (`climb`) -/

/-- `FN_CLIMB` modifies only hash scratch, `[ADDR_CLIMB_PAIR .. ADDR_CLIMB_NODE + 32)`,
    and `[outPtr .. outPtr + n)`. Preserves constants `[0..4096)`, `[16384..16736)`,
    and `[16940..20480)` (including `ADDR_SLH_R` and `ADDR_SLH_DIGEST`). -/
def ClimbFrame (m m' : Mem) (outPtr n : Nat) : Prop :=
  m.size = m'.size ∧
  ∀ k, OutsideHashScratch k →
    (k < ADDR_CLIMB_PAIR ∨ ADDR_CLIMB_NODE + 32 ≤ k) →
    (k < outPtr ∨ outPtr + n ≤ k) →
    ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2

theorem ClimbFrame.preserve_const {m m' : Mem} {outPtr n : Nat}
    (hc : SlhConstantsOK m) (hf : ClimbFrame m m' outPtr n) (ho : FULL_SCRATCH_BASE ≤ outPtr) :
    SlhConstantsOK m' := by
  have hfr : MemEqOutside m m' FULL_SCRATCH_BASE m.size := by
    refine ⟨hf.1, fun k hk h1 h2 => ?_⟩
    rcases hk with hlt | hge
    · exact hf.2 k (Or.inl hlt)
        (Or.inl (by simp [FULL_SCRATCH_BASE, ADDR_CLIMB_PAIR] at hlt ⊢; omega))
        (Or.inl (by omega)) h1 h2
    · omega
  exact hc.preserve hfr (Nat.le_refl _)

/-- Constant-time leakage trace of `FN_CLIMB`: independent of `idx`, `treeIdx`,
    `node`, `auth`, `pkSeed`, `layer`, `tree`, `typ`, and `keypair`. -/
def climbTrace (H : SlhHashContract) (pid nodePtr authPtr height pkSeedPtr outPtr : Nat) : List WasmLeak :=
  let p := paramOfId pid
  [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4,
   .copy ADDR_CLIMB_NODE nodePtr p.n] ++
  wasmForTrace height (fun j =>
    wasmForTrace p.n (fun b =>
      [.load (ADDR_CLIMB_NODE + b) 1,
       .load (authPtr + j * p.n + b) 1,
       .store (ADDR_CLIMB_PAIR + b) 1,
       .store (ADDR_CLIMB_PAIR + p.n + b) 1]) ++
    H.trace pid 1 pkSeedPtr ADDR_CLIMB_PAIR (2 * p.n) ADDR_CLIMB_NODE) ++
  [.copy outPtr ADDR_CLIMB_NODE p.n]

theorem fnClimb_verified (H : SlhHashContract)
    (pid nodePtr idx treeIdx authPtr height pkSeedPtr layer : Nat) (tree : BitVec 64)
    (typ kp outPtr : Nat)
    (hpid : pid < 12) (hh : height ≤ 16)
    (hidx32 : idx < 2 ^ 32) (hti32 : treeIdx < 2 ^ 32)
    (hmod : treeIdx % 2 ^ height = idx % 2 ^ height)
    (hlayer32 : layer < 2 ^ 32) (htyp32 : typ < 2 ^ 32) (hkp32 : kp < 2 ^ 32)
    (mem : Mem) (node auth pkSeed : Spec.Bytes)
    (hconst : SlhConstantsOK mem)
    (hnodeLen : node.length = (paramOfId pid).n)
    (hnodeBytes : readBytes mem nodePtr (paramOfId pid).n = node)
    (hnodeSz : nodePtr + (paramOfId pid).n ≤ mem.size)
    (hnode32 : nodePtr + (paramOfId pid).n < 2 ^ 32)
    (hauthLen : auth.length = height * (paramOfId pid).n)
    (hauthBytes : readBytes mem authPtr (height * (paramOfId pid).n) = auth)
    (hauthBase : ADDR_HASH_OUT + 64 ≤ authPtr)
    (hauthSz : authPtr + height * (paramOfId pid).n ≤ mem.size)
    (hauth32 : authPtr + height * (paramOfId pid).n < 2 ^ 32)
    (hauthDisj : authPtr + height * (paramOfId pid).n ≤ ADDR_CLIMB_PAIR ∨ ADDR_CLIMB_NODE + 32 ≤ authPtr)
    (hpkLen : pkSeed.length = (paramOfId pid).n)
    (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed)
    (hpkBase : ADDR_HASH_OUT + 64 ≤ pkSeedPtr)
    (hpkSz : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hpkDisj : pkSeedPtr + (paramOfId pid).n ≤ ADDR_CLIMB_PAIR ∨ ADDR_CLIMB_NODE + 32 ≤ pkSeedPtr)
    (houtBase : FULL_SCRATCH_BASE ≤ outPtr)
    (houtSz : outPtr + (paramOfId pid).n ≤ mem.size)
    (hout32 : outPtr + (paramOfId pid).n < 2 ^ 32) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 kp) ::
                   .i32 (BitVec.ofNat 32 typ) :: .i64 tree ::
                   .i32 (BitVec.ofNat 32 layer) :: .i32 (BitVec.ofNat 32 pkSeedPtr) ::
                   .i32 (BitVec.ofNat 32 height) :: .i32 (BitVec.ofNat 32 authPtr) ::
                   .i32 (BitVec.ofNat 32 treeIdx) :: .i32 (BitVec.ofNat 32 idx) ::
                   .i32 (BitVec.ofNat 32 nodePtr) :: .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_CLIMB] .normal
        { stack := stk, locals := locs, mem := mem' }
        (climbTrace H pid nodePtr authPtr height pkSeedPtr outPtr)) ∧
      SlhConstantsOK mem' ∧
      ClimbFrame mem mem' outPtr (paramOfId pid).n ∧
      readBytes mem' outPtr (paramOfId pid).n =
        Spec.climb (paramOfId pid) node idx treeIdx auth height pkSeed
          { layer := layer, tree := tree.toNat, typ := typ, keypair := kp, word2 := 0, word3 := 0 } := by
  let _ := hauthLen
  let p := paramOfId pid
  have hp_eq : paramOfId pid = p := rfl
  simp only [hp_eq] at *
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpa_eq : (paramOfId pid).a = p.a := rfl
  have hpk_eq : (paramOfId pid).k = p.k := rfl
  have hpmd_eq : (paramOfId pid).mdBytes = p.mdBytes := rfl
  have hpfs_eq : (paramOfId pid).forsSigBytes = p.forsSigBytes := rfl
  have hv : p.Valid := paramOfId_valid hpid
  have hpBounds :
      16 ≤ p.n ∧ p.n ≤ 32 ∧ 1 ≤ p.a ∧ p.a ≤ 14 ∧ 1 ≤ p.k ∧ p.k ≤ 35 ∧
      p.mdBytes = (p.k * p.a + 7) / 8 ∧ p.forsSigBytes = p.k * (1 + p.a) * p.n ∧
      p.mdBytes ≤ 64 ∧ p.forsSigBytes ≤ 16800 ∧ p.k * p.n ≤ 1152 ∧
      p.k * 2 ^ p.a ≤ 573440 := paramOfId_fors_bounds hpid
  rcases hpBounds with ⟨hn16, hn32, _, _, _, _, _, _, _, _, _, _⟩
  let adrs : Spec.Adrs := { layer := layer, tree := tree.toNat, typ := typ, keypair := kp, word2 := 0, word3 := 0 }
  have hmemIO : IO_END ≤ mem.size := hconst.2.1
  have hClimbFit : ADDR_CLIMB_NODE + p.n ≤ mem.size := by
    simp only [ADDR_CLIMB_NODE, IO_END] at hmemIO ⊢; omega
  have hPairFit : ADDR_CLIMB_PAIR + 2 * p.n ≤ mem.size := by
    simp only [ADDR_CLIMB_PAIR, IO_END] at hmemIO ⊢; omega
  -- Initial copy: nodePtr -> ADDR_CLIMB_NODE
  obtain ⟨m1, hcp1, hsz1, hfr1, hrb1⟩ := memCopy_ok (m := mem) (dst := ADDR_CLIMB_NODE) (src := nodePtr) (len := p.n) hnodeSz hClimbFit
  have hcf1 : ClimbFrame mem m1 ADDR_CLIMB_NODE 0 := by
    refine ⟨hsz1.symm, fun k _ hc _ p1 p2 => ?_⟩
    apply hfr1.2 k _ p1 p2
    rcases hc with h | h
    · left; simp only [ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE] at h ⊢; omega
    · right; omega
  -- Construct initial locals array for fnClimb
  let args : List Val :=
    [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 nodePtr),
     .i32 (BitVec.ofNat 32 idx), .i32 (BitVec.ofNat 32 treeIdx),
     .i32 (BitVec.ofNat 32 authPtr), .i32 (BitVec.ofNat 32 height),
     .i32 (BitVec.ofNat 32 pkSeedPtr), .i32 (BitVec.ofNat 32 layer),
     .i64 tree, .i32 (BitVec.ofNat 32 typ),
     .i32 (BitVec.ofNat 32 kp), .i32 (BitVec.ofNat 32 outPtr)]
  let locs0 : Array Val := (args ++ fnClimb.locals.map defaultVal).toArray
  have hlocs0Sz : locs0.size = 21 := rfl
  let locs1 := locs0.set! 12 (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))
  let locs2 := locs1.set! 13 (.i32 (BitVec.ofNat 32 p.n))
  have hlocs2Sz : locs2.size = 21 := by simp [locs2, locs1, hlocs0Sz]
  -- Outer loop invariant
  let OuterInv : Nat → Array Val → Mem → Prop := fun j ls m =>
    let st := (List.range j).foldl (climbStep p idx auth pkSeed adrs) (node, treeIdx)
    ls[0]? = some (.i32 (BitVec.ofNat 32 pid)) ∧
    ls[2]? = some (.i32 (BitVec.ofNat 32 idx)) ∧
    ls[3]? = some (.i32 (BitVec.ofNat 32 st.2)) ∧
    ls[4]? = some (.i32 (BitVec.ofNat 32 authPtr)) ∧
    ls[5]? = some (.i32 (BitVec.ofNat 32 height)) ∧
    ls[6]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) ∧
    ls[7]? = some (.i32 (BitVec.ofNat 32 layer)) ∧
    ls[8]? = some (.i64 tree) ∧
    ls[9]? = some (.i32 (BitVec.ofNat 32 typ)) ∧
    ls[10]? = some (.i32 (BitVec.ofNat 32 kp)) ∧
    ls[11]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
    ls[13]? = some (.i32 (BitVec.ofNat 32 p.n)) ∧
    st.2 = treeIdx / 2 ^ j ∧
    st.1.length = p.n ∧
    readBytes m ADDR_CLIMB_NODE p.n = st.1 ∧
    ClimbFrame mem m ADDR_CLIMB_NODE 0
  let outerTr : Nat → List WasmLeak := fun j =>
    wasmForTrace p.n (fun b =>
      [.load (ADDR_CLIMB_NODE + b) 1,
       .load (authPtr + j * p.n + b) 1,
       .store (ADDR_CLIMB_PAIR + b) 1,
       .store (ADDR_CLIMB_PAIR + p.n + b) 1]) ++
    H.trace pid 1 pkSeedPtr ADDR_CLIMB_PAIR (2 * p.n) ADDR_CLIMB_NODE
  -- Execute outer wasmFor loop
  have hOuter : ∃ locsF memF,
      Steps slhDsaModule { stack := [], locals := locs2, mem := m1 }
        (wasmFor 14 [.localGet 5]
          ([.localGet 2, .localGet 14, .i32ShrU, u32 1, .i32And, .localSet 15,
            u32 0, .localGet 15, .i32Sub, .localSet 16,
            .localGet 3, .localGet 15, .i32Sub, u32 1, .i32ShrU, .localSet 3] ++
           wasmFor 17 [.localGet 13]
             [u32 ADDR_CLIMB_NODE, .localGet 17, .i32Add, .i32Load8U 0, .localSet 18,
              .localGet 4, .localGet 14, .localGet 13, .i32Mul, .i32Add, .localGet 17, .i32Add, .i32Load8U 0, .localSet 19,
              .localGet 18, .localGet 19, .i32Xor, .localGet 16, .i32And, .localSet 20,
              u32 ADDR_CLIMB_PAIR, .localGet 17, .i32Add, .localGet 18, .localGet 20, .i32Xor, .i32Store8 0,
              u32 ADDR_CLIMB_PAIR, .localGet 13, .i32Add, .localGet 17, .i32Add, .localGet 19, .localGet 20, .i32Xor, .i32Store8 0] ++
           [.localGet 0, u32 1, .localGet 6, .localGet 7, .localGet 8, .localGet 9, .localGet 10,
            .localGet 14, u32 1, .i32Add, .localGet 3,
            u32 ADDR_CLIMB_PAIR, .localGet 13, u32 1, .i32Shl, u32 ADDR_CLIMB_NODE,
            .call FN_SLH_HASH]))
        .normal { stack := [], locals := locsF, mem := memF }
        (wasmForTrace height outerTr) ∧
      locsF.size = 21 ∧
      locsF[14]? = some (.i32 (BitVec.ofNat 32 height)) ∧
      OuterInv height locsF memF := by
    apply steps_wasmFor_explicit (n := height) (nLocals := 21) (by omega) (by decide) outerTr OuterInv
    · intro k _ ls m hinv _
      exact step_localGet hinv.2.2.2.2.1 (steps_nil _ _)
    · intro j hj ls m hinv hlsSz hlj
      rcases hinv with ⟨hl0, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl13, htiEq, hstLen, hrbNode, hcfM⟩
      let st := (List.range j).foldl (climbStep p idx auth pkSeed adrs) (node, treeIdx)
      have hmsz : m.size = mem.size := hcfM.1.symm
      have hbitVal : (BitVec.ofNat 32 idx >>> ((BitVec.ofNat 32 j).toNat % 32)) &&& BitVec.ofNat 32 1 =
          BitVec.ofNat 32 ((idx / 2 ^ j) % 2) := by
        rw [bv32_shr_nat hidx32 (by omega), bv32_and_one]
      let bitNat := (idx / 2 ^ j) % 2
      have hbitLt2 : bitNat < 2 := Nat.mod_lt _ (by decide)
      have htiLt32 : st.2 < 2 ^ 32 := by
        change ((List.range j).foldl (climbStep p idx auth pkSeed adrs) (node, treeIdx)).2 < 2 ^ 32
        rw [htiEq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hti32
      have htiMod : st.2 % 2 = bitNat := by
        change ((List.range j).foldl (climbStep p idx auth pkSeed adrs) (node, treeIdx)).2 % 2 = bitNat
        rw [htiEq]
        exact div_pow_mod_two_eq hj hmod
      let tiNext := (st.2 - bitNat) / 2
      have htiNextEq : tiNext = treeIdx / 2 ^ (j + 1) := by
        have h1 : treeIdx / 2 ^ (j + 1) = (treeIdx / 2 ^ j) / 2 := by
          rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
        rw [h1]
        have htiEq' : st.2 = treeIdx / 2 ^ j := htiEq
        simp only [tiNext]; omega
      have htiSub : (BitVec.ofNat 32 st.2 - BitVec.ofNat 32 bitNat) >>> ((BitVec.ofNat 32 1).toNat % 32) =
          BitVec.ofNat 32 tiNext := by
        have hle : bitNat ≤ st.2 := by omega
        rw [bv32_sub htiLt32 hle, bv32_shr_nat (by omega) (by decide)]
      let maskVal : BitVec 32 := BitVec.ofNat 32 0 - BitVec.ofNat 32 bitNat
      let lsA := ((ls.set! 15 (.i32 (BitVec.ofNat 32 bitNat))).set! 16 (.i32 maskVal)).set! 3 (.i32 (BitVec.ofNat 32 tiNext))
      have hlsASz : lsA.size = 21 := by simp [lsA, hlsSz]
      have hPre : Steps slhDsaModule { stack := [], locals := ls, mem := m }
          [.localGet 2, .localGet 14, .i32ShrU, u32 1, .i32And, .localSet 15,
           u32 0, .localGet 15, .i32Sub, .localSet 16,
           .localGet 3, .localGet 15, .i32Sub, u32 1, .i32ShrU, .localSet 3]
          .normal { stack := [], locals := lsA, mem := m } [] := by
        apply step_localGet hl2; apply step_localGet hlj; apply step_i32ShrU
        apply step_u32; apply step_i32And; rw [hbitVal]
        apply step_localSet (by omega)
        apply step_u32
        apply step_localGet (by rw [getElem?_set!_eq (by omega)])
        apply step_i32Sub
        apply step_localSet (by simp [hlsSz])
        apply step_localGet (by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl3)
        apply step_localGet (by rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)])
        apply step_i32Sub; apply step_u32; apply step_i32ShrU; rw [htiSub]
        exact step_localSet (by simp [hlsSz]) (steps_nil _ _)
      -- Auth block at j in m matches Spec.block p auth j
      have hAuthBlock : readBytes m (authPtr + j * p.n) p.n = Spec.block p auth j := by
        have heqM : readBytes m authPtr (height * p.n) = auth := by
          rw [← hauthBytes]
          apply readBytes_congr hcfM.1
          intro k hk1 hk2 p1 p2
          have hko : OutsideHashScratch k := Or.inr (Or.inr (Or.inr (by omega)))
          have hkc : k < ADDR_CLIMB_PAIR ∨ ADDR_CLIMB_NODE + 32 ≤ k := by
            rcases hauthDisj with h | h
            · left; omega
            · right; omega
          exact hcfM.2 k hko hkc (by omega) p1 p2
        rw [← heqM]
        exact (readBytes_block p m authPtr (height * p.n) j (Nat.mul_le_mul_right p.n hj)).symm
      let authBlk := Spec.block p auth j
      have hAuthBlkLen : authBlk.length = p.n := by simp only [authBlk]; rw [← hAuthBlock, readBytes_len]
      have hAuthBlkFit : authPtr + j * p.n + p.n ≤ m.size := by
        have : (j + 1) * p.n ≤ height * p.n := Nat.mul_le_mul_right p.n hj
        rw [Nat.succ_mul] at this; omega
      have hAuthBlk32 : authPtr + j * p.n + p.n < 2 ^ 32 := by
        have : (j + 1) * p.n ≤ height * p.n := Nat.mul_le_mul_right p.n hj
        rw [Nat.succ_mul] at this; omega
      -- Target bytes for ADDR_CLIMB_PAIR
      let leftBytes : Spec.Bytes := if bitNat = 0 then st.1 else authBlk
      let rightBytes : Spec.Bytes := if bitNat = 0 then authBlk else st.1
      have hLeftLen : leftBytes.length = p.n := by
        simp only [leftBytes]; split
        · exact hstLen
        · exact hAuthBlkLen
      have hRightLen : rightBytes.length = p.n := by
        simp only [rightBytes]; split
        · exact hAuthBlkLen
        · exact hstLen
      -- Inner loop over b = 0 .. p.n - 1
      let InnerInv : Nat → Array Val → Mem → Prop := fun b lsI mI =>
        lsI[0]? = some (.i32 (BitVec.ofNat 32 pid)) ∧
        lsI[2]? = some (.i32 (BitVec.ofNat 32 idx)) ∧
        lsI[3]? = some (.i32 (BitVec.ofNat 32 tiNext)) ∧
        lsI[4]? = some (.i32 (BitVec.ofNat 32 authPtr)) ∧
        lsI[5]? = some (.i32 (BitVec.ofNat 32 height)) ∧
        lsI[6]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) ∧
        lsI[7]? = some (.i32 (BitVec.ofNat 32 layer)) ∧
        lsI[8]? = some (.i64 tree) ∧
        lsI[9]? = some (.i32 (BitVec.ofNat 32 typ)) ∧
        lsI[10]? = some (.i32 (BitVec.ofNat 32 kp)) ∧
        lsI[11]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
        lsI[13]? = some (.i32 (BitVec.ofNat 32 p.n)) ∧
        lsI[14]? = some (.i32 (BitVec.ofNat 32 j)) ∧
        lsI[16]? = some (.i32 maskVal) ∧
        MemEqOutside m mI ADDR_CLIMB_PAIR (ADDR_CLIMB_PAIR + 2 * p.n) ∧
        (∀ t, (ht : t < b) → (htn : t < p.n) →
          memLoad8 mI (ADDR_CLIMB_PAIR + t) = .ok (leftBytes[t]'(by rw [hLeftLen]; exact htn)) ∧
          memLoad8 mI (ADDR_CLIMB_PAIR + p.n + t) = .ok (rightBytes[t]'(by rw [hRightLen]; exact htn)))
      let innerTr : Nat → List WasmLeak := fun b =>
        [.load (ADDR_CLIMB_NODE + b) 1,
         .load (authPtr + j * p.n + b) 1,
         .store (ADDR_CLIMB_PAIR + b) 1,
         .store (ADDR_CLIMB_PAIR + p.n + b) 1]
      have hInner : ∃ lsB mB,
          Steps slhDsaModule { stack := [], locals := lsA, mem := m }
            (wasmFor 17 [.localGet 13]
              [u32 ADDR_CLIMB_NODE, .localGet 17, .i32Add, .i32Load8U 0, .localSet 18,
               .localGet 4, .localGet 14, .localGet 13, .i32Mul, .i32Add, .localGet 17, .i32Add, .i32Load8U 0, .localSet 19,
               .localGet 18, .localGet 19, .i32Xor, .localGet 16, .i32And, .localSet 20,
               u32 ADDR_CLIMB_PAIR, .localGet 17, .i32Add, .localGet 18, .localGet 20, .i32Xor, .i32Store8 0,
               u32 ADDR_CLIMB_PAIR, .localGet 13, .i32Add, .localGet 17, .i32Add, .localGet 19, .localGet 20, .i32Xor, .i32Store8 0])
            .normal { stack := [], locals := lsB, mem := mB }
            (wasmForTrace p.n innerTr) ∧
          lsB.size = 21 ∧
          lsB[17]? = some (.i32 (BitVec.ofNat 32 p.n)) ∧
          InnerInv p.n lsB mB := by
        apply steps_wasmFor_explicit (n := p.n) (nLocals := 21) (by omega) (by decide) innerTr InnerInv
        · intro b _ lsI mI hI _
          exact step_localGet hI.2.2.2.2.2.2.2.2.2.2.2.1 (steps_nil _ _)
        · intro b hb lsI mI hI hlsISz hlb
          rcases hI with ⟨i0, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i13, i14, i16, hfrI, hbytesI⟩
          have hmIsz : mI.size = m.size := hfrI.1.symm
          have hNbLoad : memLoad8 mI (ADDR_CLIMB_NODE + b) = .ok (st.1[b]'(by rw [hstLen]; exact hb)) := by
            rw [memLoad8_frame hfrI (Or.inr (by simp [ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE]; omega))]
            have h := memLoad8_of_readBytes (by omega : ADDR_CLIMB_NODE + p.n ≤ m.size) hrbNode hb
            simpa using h
          have hAbLoad : memLoad8 mI (authPtr + j * p.n + b) = .ok (authBlk[b]'(by rw [hAuthBlkLen]; exact hb)) := by
            rw [memLoad8_frame hfrI (by
              rcases hauthDisj with h | h
              · left; have : (j + 1) * p.n ≤ height * p.n := Nat.mul_le_mul_right p.n hj
                rw [Nat.succ_mul] at this; omega
              · right; simp [ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE] at h ⊢; omega)]
            have h := memLoad8_of_readBytes hAuthBlkFit hAuthBlock hb
            simpa using h
          let nbVal := (st.1[b]'(by rw [hstLen]; exact hb)).zeroExtend 32
          let abVal := (authBlk[b]'(by rw [hAuthBlkLen]; exact hb)).zeroExtend 32
          let diffVal := (nbVal ^^^ abVal) &&& maskVal
          have hSwap : (nbVal ^^^ diffVal).truncate 8 = leftBytes[b]'(by rw [hLeftLen]; exact hb) ∧
              (abVal ^^^ diffVal).truncate 8 = rightBytes[b]'(by rw [hRightLen]; exact hb) := by
            by_cases hbit0 : bitNat = 0
            · simp only [leftBytes, rightBytes, hbit0, ↓reduceIte, diffVal, maskVal]
              exact bv32_swap_zero _ _
            · have hbit1 : bitNat = 1 := by omega
              simp only [leftBytes, rightBytes, hbit1, diffVal, maskVal]
              exact bv32_swap_one _ _
          obtain ⟨mI1, hs1, hszI1, hfrI1, hlI1⟩ := memStore8_ok (m := mI) (addr := ADDR_CLIMB_PAIR + b)
            (b := (nbVal ^^^ diffVal).truncate 8) (by omega)
          obtain ⟨mI2, hs2, hszI2, hfrI2, hlI2⟩ := memStore8_ok (m := mI1) (addr := ADDR_CLIMB_PAIR + p.n + b)
            (b := (abVal ^^^ diffVal).truncate 8) (by omega)
          let lsI' := ((lsI.set! 18 (.i32 nbVal)).set! 19 (.i32 abVal)).set! 20 (.i32 diffVal)
          refine ⟨lsI', mI2, ?_, by simp [lsI', hlsISz], by simp [lsI', hlb], ?_⟩
          · apply step_u32; apply step_localGet hlb; apply step_i32Add; rw [bv32_add]
            apply step_i32Load8U0 (by simp [ADDR_CLIMB_NODE]; omega) hNbLoad
            apply step_localSet (by omega)
            apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact i4)
            apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact i14)
            apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact i13)
            apply step_i32Mul; rw [bv32_mul]; apply step_i32Add; rw [bv32_add]
            apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact hlb)
            apply step_i32Add; rw [bv32_add]
            apply step_i32Load8U0 (by omega) hAbLoad
            apply step_localSet (by simp [hlsISz])
            apply step_localGet (by rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)])
            apply step_localGet (by rw [getElem?_set!_eq (by simp [hlsISz])])
            apply step_i32Xor
            apply step_localGet (by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i16)
            apply step_i32And
            apply step_localSet (by simp [hlsISz])
            apply step_u32
            apply step_localGet (by simp [hlb]; rfl)
            apply step_i32Add; rw [bv32_add]
            apply step_localGet (by simp [hlsISz]; rfl)
            apply step_localGet (by simp [hlsISz]; rfl)
            apply step_i32Xor
            apply step_i32Store80 (by simp [ADDR_CLIMB_PAIR]; omega) hs1
            apply step_u32
            apply step_localGet (by simp [i13]; rfl)
            apply step_i32Add; rw [bv32_add]
            apply step_localGet (by simp [hlb]; rfl)
            apply step_i32Add; rw [bv32_add]
            apply step_localGet (by simp [hlsISz]; rfl)
            apply step_localGet (by simp [hlsISz]; rfl)
            apply step_i32Xor
            apply step_i32Store80 (by simp [ADDR_CLIMB_PAIR]; omega) hs2
            exact steps_nil _ _
          · have hfrStep : MemEqOutside mI mI2 ADDR_CLIMB_PAIR (ADDR_CLIMB_PAIR + 2 * p.n) :=
              memEqOutside_trans (memEqOutside_mono (by omega) (by omega) hfrI1)
                (memEqOutside_mono (by omega) (by omega) hfrI2)
            refine ⟨by simp [lsI', i0], by simp [lsI', i2],
                    by simp [lsI', i3], by simp [lsI', i4],
                    by simp [lsI', i5], by simp [lsI', i6],
                    by simp [lsI', i7], by simp [lsI', i8],
                    by simp [lsI', i9], by simp [lsI', i10],
                    by simp [lsI', i11], by simp [lsI', i13],
                    by simp [lsI', i14], by simp [lsI', i16],
                    memEqOutside_trans hfrI hfrStep, ?_⟩
            intro t ht htn
            by_cases htb : t = b
            · subst htb
              constructor
              · rw [memLoad8_frame hfrI2 (Or.inl (by omega)), hlI1, hSwap.1]
              · rw [hlI2, hSwap.2]
            · have htlt : t < b := by omega
              have ⟨hprev1, hprev2⟩ := hbytesI t htlt htn
              constructor
              · rw [memLoad8_frame hfrI2 (Or.inl (by omega)), memLoad8_frame hfrI1 (Or.inl (by omega)), hprev1]
              · rw [memLoad8_frame hfrI2 (Or.inl (by omega)), memLoad8_frame hfrI1 (Or.inr (by omega)), hprev2]
        · exact hlsASz
        · refine ⟨by simp [lsA, hl0], by simp [lsA, hl2],
                  by simp [lsA, hlsSz],
                  by simp [lsA, hl4], by simp [lsA, hl5],
                  by simp [lsA, hl6], by simp [lsA, hl7],
                  by simp [lsA, hl8], by simp [lsA, hl9],
                  by simp [lsA, hl10], by simp [lsA, hl11],
                  by simp [lsA, hl13], by simp [lsA, hlj],
                  by simp [lsA, hlsSz],
                  memEqOutside_refl m _ _, fun _ ht _ => by omega⟩
      obtain ⟨lsB, mB, hInnerSteps, hlsBSz, _, hInvB⟩ := hInner
      rcases hInvB with ⟨b0, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b13, b14, _, hfrB, hPairBytes⟩
      -- Prove readBytes mB ADDR_CLIMB_PAIR (2 * p.n) = leftBytes ++ rightBytes
      have hrbPair : readBytes mB ADDR_CLIMB_PAIR (2 * p.n) = leftBytes ++ rightBytes := by
        rw [show 2 * p.n = p.n + p.n by omega, readBytes_append]
        have hL : readBytes mB ADDR_CLIMB_PAIR p.n = leftBytes := by
          have := readBytes_eq_of_memLoad8 (m := mB) (src := ADDR_CLIMB_PAIR) (bs := leftBytes)
            (fun t ht => (hPairBytes t (by rw [← hLeftLen]; exact ht) (by rw [← hLeftLen]; exact ht)).1)
          simpa [hLeftLen] using this
        have hR : readBytes mB (ADDR_CLIMB_PAIR + p.n) p.n = rightBytes := by
          have := readBytes_eq_of_memLoad8 (m := mB) (src := ADDR_CLIMB_PAIR + p.n) (bs := rightBytes)
            (fun t ht => (hPairBytes t (by rw [← hRightLen]; exact ht) (by rw [← hRightLen]; exact ht)).2)
          simpa [hRightLen] using this
        rw [hL, hR]
      -- Frame from mem to mB
      have hcfMB : ClimbFrame mem mB ADDR_CLIMB_NODE 0 := by
        refine ⟨hcfM.1.trans hfrB.1, fun k hk hc ho p1 p3 => ?_⟩
        have p2 : k < m.size := by rw [← hcfM.1]; exact p1
        rw [hcfM.2 k hk hc ho p1 p2]
        apply hfrB.2 k _ p2 p3
        rcases hc with h | h
        · left; exact h
        · right; simp [ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE] at h ⊢; omega
      have hconstMB : SlhConstantsOK mB := hcfMB.preserve_const hconst (by simp [FULL_SCRATCH_BASE, ADDR_CLIMB_NODE])
      have hpkMB : readBytes mB pkSeedPtr p.n = pkSeed := by
        rw [← hpkBytes]
        apply readBytes_congr hcfMB.1
        intro k hk1 hk2 p1 p2
        exact hcfMB.2 k (Or.inr (Or.inr (Or.inr (by omega))))
          (disj_of_range hpkDisj hk1 hk2)
          (by omega) p1 p2
      -- Call FN_SLH_HASH
      obtain ⟨mC, hHashSteps, hHashFrame, hHashOut⟩ :=
        H.verified pid 1 pkSeedPtr layer tree typ kp (j + 1) tiNext ADDR_CLIMB_PAIR (2 * p.n) ADDR_CLIMB_NODE
          mB pkSeed (leftBytes ++ rightBytes)
          hpid (Or.inr rfl) hconstMB
          hpkBase (by rw [← hcfMB.1]; exact hpkSz) hpk32
          (by simp [ADDR_HASH_OUT, ADDR_CLIMB_PAIR]) (by rw [← hcfMB.1]; exact hPairFit) (by simp [ADDR_CLIMB_PAIR]; omega) (by omega)
          (by simp [ADDR_HASH_OUT, ADDR_CLIMB_NODE]) (by rw [← hcfMB.1]; exact hClimbFit) (by simp [ADDR_CLIMB_NODE]; omega)
          hlayer32 htyp32 hkp32 (by omega) (by omega)
          hpkLen hpkMB
          (by simp [hLeftLen, hRightLen]; omega) hrbPair
      have hPost : Steps slhDsaModule { stack := [], locals := lsB, mem := mB }
          [.localGet 0, u32 1, .localGet 6, .localGet 7, .localGet 8, .localGet 9, .localGet 10,
           .localGet 14, u32 1, .i32Add, .localGet 3,
           u32 ADDR_CLIMB_PAIR, .localGet 13, u32 1, .i32Shl, u32 ADDR_CLIMB_NODE,
           .call FN_SLH_HASH]
          .normal { stack := [], locals := lsB, mem := mC }
          (H.trace pid 1 pkSeedPtr ADDR_CLIMB_PAIR (2 * p.n) ADDR_CLIMB_NODE) := by
        apply step_localGet b0; apply step_u32; apply step_localGet b6; apply step_localGet b7
        apply step_localGet b8; apply step_localGet b9; apply step_localGet b10
        apply step_localGet b14; apply step_u32; apply step_i32Add; rw [bv32_add]
        apply step_localGet b3; apply step_u32; apply step_localGet b13; apply step_u32
        apply step_i32Shl; rw [bv32_shl_nat (by omega) (by decide), show p.n * 2 ^ 1 = 2 * p.n by omega]
        apply step_u32
        exact hHashSteps [] lsB
      -- Relate new state to foldl at j + 1
      have hcfMC : ClimbFrame mem mC ADDR_CLIMB_NODE 0 := by
        refine ⟨hcfMB.1.trans hHashFrame.1, fun k hk hc ho p1 p3 => ?_⟩
        have p2 : k < mB.size := by rw [← hcfMB.1]; exact p1
        rw [hcfMB.2 k hk hc ho p1 p2]
        apply hashFrame_of_outside hHashFrame hk _ p2 p3
        rcases hc with h | h
        · left; simp [ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE] at h ⊢; omega
        · right; omega
      have hStepEq : (List.range (j + 1)).foldl (climbStep p idx auth pkSeed adrs) (node, treeIdx) =
          (slhHashSpec p 1 pkSeed layer tree.toNat typ kp (j + 1) tiNext (leftBytes ++ rightBytes), tiNext) := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change climbStep p idx auth pkSeed adrs st j = _
        unfold climbStep
        by_cases hbit0 : (idx / 2 ^ j) % 2 = 0
        · simp only [hbit0, ↓reduceIte, leftBytes, rightBytes, bitNat, tiNext, Nat.sub_zero,
            slhHashSpec, Spec.T, Spec.H, adrs, authBlk, Nat.one_ne_zero]
        · simp only [hbit0, ↓reduceIte, leftBytes, rightBytes, bitNat, tiNext,
            slhHashSpec, Spec.T, Spec.H, adrs, authBlk, Nat.one_ne_zero]
          have hbit1 : (idx / 2 ^ j) % 2 = 1 := by omega
          simp [hbit1]
      have hBody := steps_append0 hPre (steps_append hInnerSteps hPost)
      refine ⟨lsB, mC, by simpa [List.append_assoc, outerTr] using hBody, hlsBSz, b14, ?_⟩
      refine ⟨by simp [b0], by simp [b2],
              by rw [hStepEq]; simp [b3],
              by simp [b4], by simp [b5],
              by simp [b6], by simp [b7],
              by simp [b8], by simp [b9],
              by simp [b10], by simp [b11],
              by simp [b13],
              by rw [hStepEq]; exact htiNextEq,
              by rw [hStepEq]; dsimp only; exact slhHashSpec_len hv,
              by rw [hStepEq]; exact hHashOut,
              hcfMC⟩
    · exact hlocs2Sz
    · refine ⟨by simp [locs2, locs1, locs0, args],
              by simp [locs2, locs1, locs0, args],
              by simp [locs2, locs1, locs0, args],
              by simp [locs2, locs1, locs0, args],
              by simp [locs2, locs1, locs0, args],
              by simp [locs2, locs1, locs0, args],
              by simp [locs2, locs1, locs0, args],
              by simp [locs2, locs1, locs0, args],
              by simp [locs2, locs1, locs0, args],
              by simp [locs2, locs1, locs0, args],
              by simp [locs2, locs1, locs0, args],
              by simp [locs2, locs1, hlocs0Sz],
              by simp, hnodeLen, by simpa [hrb1] using hnodeBytes, hcf1⟩
  obtain ⟨locsF, memF, hOuterSteps, _, _, hOuterInv⟩ := hOuter
  rcases hOuterInv with ⟨_, _, _, _, _, _, _, _, _, _, fl11, fl13, _, _, hrbFinalNode, hcfF⟩
  -- Final copy: ADDR_CLIMB_NODE -> outPtr
  obtain ⟨mem', hcpOut, hszOut, hfrOut, hrbOut⟩ :=
    memCopy_ok (m := memF) (dst := outPtr) (src := ADDR_CLIMB_NODE) (len := p.n)
      (by rw [← hcfF.1]; exact hClimbFit) (by rw [← hcfF.1]; exact houtSz)
  have hcfFinal : ClimbFrame mem mem' outPtr p.n := by
    refine ⟨hcfF.1.trans hszOut.symm, fun k hk hc ho p1 p3 => ?_⟩
    have p2 : k < memF.size := by rw [← hcfF.1]; exact p1
    rw [hcfF.2 k hk hc (by omega) p1 p2]
    exact hfrOut.2 k ho p2 p3
  have hconstFinal : SlhConstantsOK mem' := hcfFinal.preserve_const hconst houtBase
  have hSpecOut : readBytes mem' outPtr p.n = Spec.climb p node idx treeIdx auth height pkSeed adrs := by
    rw [hrbOut, hrbFinalNode, climb_eq_foldl]
  -- Assemble full body steps
  have hBody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem } fnClimb.body .normal
      { stack := [], locals := locsF, mem := mem' }
      (climbTrace H pid nodePtr authPtr height pkSeedPtr outPtr) := by
    have h1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 12) .normal { stack := [], locals := locs1, mem := mem } [] :=
      steps_setParamBase (by simp [locs0, args]) (by omega)
    have h2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
        (loadParam32 12 P_OFF_N ++ [.localSet 13]) .normal { stack := [], locals := locs2, mem := mem }
        [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4] :=
      step_loadParam32 (by simp [locs1, hlocs0Sz]) hpid (hconst.2.2 pid hpid).2.1 (by simp [locs1, hlocs0Sz])
    have h3 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
        [u32 ADDR_CLIMB_NODE, .localGet 1, .localGet 13, .memoryCopy] .normal
        { stack := [], locals := locs2, mem := m1 } [.copy ADDR_CLIMB_NODE nodePtr p.n] := by
      apply step_u32
      apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
      apply step_localGet (by simp [locs2, locs1, hlocs0Sz]; rfl)
      have hcp1' : memCopy mem (BitVec.ofNat 32 ADDR_CLIMB_NODE).toNat (BitVec.ofNat 32 nodePtr).toNat (BitVec.ofNat 32 p.n).toNat = .ok m1 := by
        simpa [bv32_toNat_lt (by simp [ADDR_CLIMB_NODE] : ADDR_CLIMB_NODE < 2 ^ 32),
               bv32_toNat_lt (by omega : nodePtr < 2 ^ 32),
               bv32_toNat_lt (by omega : p.n < 2 ^ 32)] using hcp1
      simpa [bv32_toNat_lt (by simp [ADDR_CLIMB_NODE] : ADDR_CLIMB_NODE < 2 ^ 32),
             bv32_toNat_lt (by omega : nodePtr < 2 ^ 32),
             bv32_toNat_lt (by omega : p.n < 2 ^ 32)] using step_memoryCopy hcp1' (steps_nil _ _)
    have h5 : Steps slhDsaModule { stack := [], locals := locsF, mem := memF }
        [.localGet 11, u32 ADDR_CLIMB_NODE, .localGet 13, .memoryCopy] .normal
        { stack := [], locals := locsF, mem := mem' } [.copy outPtr ADDR_CLIMB_NODE p.n] := by
      apply step_localGet fl11; apply step_u32; apply step_localGet fl13
      have hcpOut' : memCopy memF (BitVec.ofNat 32 outPtr).toNat (BitVec.ofNat 32 ADDR_CLIMB_NODE).toNat (BitVec.ofNat 32 p.n).toNat = .ok mem' := by
        simpa [bv32_toNat_lt (by omega : outPtr < 2 ^ 32),
               bv32_toNat_lt (by simp [ADDR_CLIMB_NODE] : ADDR_CLIMB_NODE < 2 ^ 32),
               bv32_toNat_lt (by omega : p.n < 2 ^ 32)] using hcpOut
      simpa [bv32_toNat_lt (by omega : outPtr < 2 ^ 32),
             bv32_toNat_lt (by simp [ADDR_CLIMB_NODE] : ADDR_CLIMB_NODE < 2 ^ 32),
             bv32_toNat_lt (by omega : p.n < 2 ^ 32)] using step_memoryCopy hcpOut' (steps_nil _ _)
    have hAll := steps_append0 h1 (steps_append h2 (steps_append h3 (steps_append hOuterSteps h5)))
    simpa [fnClimb, climbTrace, outerTr, p, List.append_assoc] using hAll
  refine ⟨mem', fun stk locs => ?_, hconstFinal, hcfFinal, hSpecOut⟩
  exact steps_call_void (fIdx := FN_CLIMB) (fn := fnClimb) (args := args)
    rfl rfl rfl rfl (Or.inl rfl) hBody

/-! ## 2. Proof of `FN_FORS_NODE` (`fors_node`) -/

/-- `FN_FORS_NODE` at height `z` modifies only hash scratch, `ADDR_FORS_SK` `[28800..28832)`,
    the stack prefix `[ADDR_NODE_STACK .. ADDR_NODE_STACK + 64 * z)`, and `[outPtr .. outPtr + n)`.
    Preserves constants `[0..4096)`, `[16384..16736)`, `[16940..20480)` (including `ADDR_SLH_R`
    and `ADDR_SLH_DIGEST`), `ADDR_FORS_IDX`, `ADDR_FORS_ROOTS`, deeper stack slots `≥ z`, and `IO_*`. -/
def ForsNodeFrame (m m' : Mem) (z outPtr n : Nat) : Prop :=
  m.size = m'.size ∧
  ∀ k, OutsideHashScratch k →
    (k < ADDR_FORS_SK ∨ ADDR_FORS_SK + 32 ≤ k) →
    (k < ADDR_NODE_STACK ∨ ADDR_NODE_STACK + 64 * z ≤ k) →
    (k < outPtr ∨ outPtr + n ≤ k) →
    ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2

theorem ForsNodeFrame.preserve_const {m m' : Mem} {z outPtr n : Nat}
    (hc : SlhConstantsOK m) (hf : ForsNodeFrame m m' z outPtr n) (ho : FULL_SCRATCH_BASE ≤ outPtr) :
    SlhConstantsOK m' := by
  have hfr : MemEqOutside m m' FULL_SCRATCH_BASE m.size := by
    refine ⟨hf.1, fun k hk h1 h2 => ?_⟩
    rcases hk with hlt | hge
    · exact hf.2 k (Or.inl hlt)
        (Or.inl (by simp [FULL_SCRATCH_BASE, ADDR_FORS_SK] at hlt ⊢; omega))
        (Or.inl (by simp [FULL_SCRATCH_BASE, ADDR_NODE_STACK] at hlt ⊢; omega))
        (Or.inl (by omega)) h1 h2
    · omega
  exact hc.preserve hfr (Nat.le_refl _)

/-- Constant-time leakage trace of `FN_FORS_NODE`: depends ONLY on `pid`, `skSeedPtr`,
    `pkSeedPtr`, `height`, and `outPtr` (independent of `idx`, `layer`, `tree`, `keypair`,
    and all secret/public byte contents). -/
def forsNodeTrace (H : SlhHashContract) (pid skSeedPtr pkSeedPtr : Nat) : Nat → Nat → List WasmLeak
  | 0, outPtr =>
    let p := paramOfId pid
    [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4, .br true] ++
    H.trace pid 0 pkSeedPtr skSeedPtr p.n ADDR_FORS_SK ++
    H.trace pid 0 pkSeedPtr ADDR_FORS_SK p.n outPtr
  | z + 1, outPtr =>
    let p := paramOfId pid
    let slot := ADDR_NODE_STACK + z * 64
    [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4, .br false] ++
    forsNodeTrace H pid skSeedPtr pkSeedPtr z slot ++
    forsNodeTrace H pid skSeedPtr pkSeedPtr z (slot + p.n) ++
    H.trace pid 1 pkSeedPtr slot (2 * p.n) outPtr

theorem fnForsNode_verified (H : SlhHashContract)
    (pid skSeedPtr pkSeedPtr layer : Nat) (tree : BitVec 64) (kp : Nat) :
    ∀ height idx outPtr,
      pid < 12 →
      height ≤ 16 →
      (idx + 1) * 2 ^ height ≤ 2 ^ 32 →
      layer < 2 ^ 32 →
      kp < 2 ^ 32 →
      ∀ (mem : Mem) (skSeed pkSeed : Spec.Bytes),
        SlhConstantsOK mem →
        skSeed.length = (paramOfId pid).n →
        readBytes mem skSeedPtr (paramOfId pid).n = skSeed →
        ADDR_HASH_OUT + 64 ≤ skSeedPtr →
        skSeedPtr + (paramOfId pid).n ≤ mem.size →
        skSeedPtr + (paramOfId pid).n < 2 ^ 32 →
        (skSeedPtr + (paramOfId pid).n ≤ ADDR_FORS_SK ∨ ADDR_FORS_SK + 32 ≤ skSeedPtr) →
        (skSeedPtr + (paramOfId pid).n ≤ ADDR_NODE_STACK ∨ ADDR_NODE_STACK + 64 * height ≤ skSeedPtr) →
        pkSeed.length = (paramOfId pid).n →
        readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed →
        ADDR_HASH_OUT + 64 ≤ pkSeedPtr →
        pkSeedPtr + (paramOfId pid).n ≤ mem.size →
        pkSeedPtr + (paramOfId pid).n < 2 ^ 32 →
        (pkSeedPtr + (paramOfId pid).n ≤ ADDR_FORS_SK ∨ ADDR_FORS_SK + 32 ≤ pkSeedPtr) →
        (pkSeedPtr + (paramOfId pid).n ≤ ADDR_NODE_STACK ∨ ADDR_NODE_STACK + 64 * height ≤ pkSeedPtr) →
        ADDR_HASH_OUT + 64 ≤ outPtr →
        outPtr + (paramOfId pid).n ≤ mem.size →
        outPtr + (paramOfId pid).n < 2 ^ 32 →
        ∃ mem',
          (∀ stk locs, Steps slhDsaModule
            { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 height) ::
                       .i32 (BitVec.ofNat 32 idx) :: .i32 (BitVec.ofNat 32 kp) ::
                       .i64 tree :: .i32 (BitVec.ofNat 32 layer) ::
                       .i32 (BitVec.ofNat 32 pkSeedPtr) :: .i32 (BitVec.ofNat 32 skSeedPtr) ::
                       .i32 (BitVec.ofNat 32 pid) :: stk,
              locals := locs, mem := mem }
            [.call FN_FORS_NODE] .normal
            { stack := stk, locals := locs, mem := mem' }
            (forsNodeTrace H pid skSeedPtr pkSeedPtr height outPtr)) ∧
          SlhConstantsOK mem' ∧
          ForsNodeFrame mem mem' height outPtr (paramOfId pid).n ∧
          readBytes mem' outPtr (paramOfId pid).n =
            Spec.forsNode (paramOfId pid) skSeed idx height pkSeed
              { layer := layer, tree := tree.toNat, typ := Spec.FORS_TREE, keypair := kp, word2 := 0, word3 := 0 }
  | 0, idx, outPtr, hpid, _, hidxBound, hlayer32, hkp32, mem, skSeed, pkSeed,
    hconst, hskLen, hskBytes, hskBase, hskSz, hsk32, hskDisjSk, _,
    hpkLen, hpkBytes, hpkBase, hpkSz, hpk32, hpkDisjSk, _,
    houtBase, houtSz, hout32 => by
    let p := paramOfId pid
    have hp_eq : paramOfId pid = p := rfl
    simp only [hp_eq] at *
    have hpn_eq : (paramOfId pid).n = p.n := rfl
    have hpa_eq : (paramOfId pid).a = p.a := rfl
    have hpk_eq : (paramOfId pid).k = p.k := rfl
    have hpmd_eq : (paramOfId pid).mdBytes = p.mdBytes := rfl
    have hpfs_eq : (paramOfId pid).forsSigBytes = p.forsSigBytes := rfl
    have hv : p.Valid := paramOfId_valid hpid
    have hpBounds :
        16 ≤ p.n ∧ p.n ≤ 32 ∧ 1 ≤ p.a ∧ p.a ≤ 14 ∧ 1 ≤ p.k ∧ p.k ≤ 35 ∧
        p.mdBytes = (p.k * p.a + 7) / 8 ∧ p.forsSigBytes = p.k * (1 + p.a) * p.n ∧
        p.mdBytes ≤ 64 ∧ p.forsSigBytes ≤ 16800 ∧ p.k * p.n ≤ 1152 ∧
        p.k * 2 ^ p.a ≤ 573440 := paramOfId_fors_bounds hpid
    rcases hpBounds with ⟨hn16, hn32, _, _, _, _, _, _, _, _, _, _⟩
    have hidx32 : idx < 2 ^ 32 := by simp at hidxBound; omega
    have hmemIO : IO_END ≤ mem.size := hconst.2.1
    have hForsSkFit : ADDR_FORS_SK + p.n ≤ mem.size := by simp [ADDR_FORS_SK, IO_END] at hmemIO ⊢; omega
    -- First hash: forsSkGen -> ADDR_FORS_SK
    obtain ⟨m1, hH1, hfr1, hrb1⟩ :=
      H.verified pid 0 pkSeedPtr layer tree Spec.FORS_PRF kp 0 idx skSeedPtr p.n ADDR_FORS_SK
        mem pkSeed skSeed
        hpid (Or.inl rfl) hconst
        hpkBase hpkSz hpk32
        hskBase hskSz hsk32 (by omega)
        (by simp [ADDR_HASH_OUT, ADDR_FORS_SK]) hForsSkFit (by simp [ADDR_FORS_SK]; omega)
        hlayer32 (by decide) hkp32 (by decide) hidx32
        hpkLen hpkBytes
        hskLen hskBytes
    have hconst1 : SlhConstantsOK m1 := hfr1.preserve_const hconst
    have hpk1 : readBytes m1 pkSeedPtr p.n = pkSeed := by
      rw [← hpkBytes]
      apply readBytes_congr hfr1.1
      intro k hk1 hk2 p1 p2
      exact hashFrame_of_outside hfr1 (Or.inr (Or.inr (Or.inr (by omega))))
        (hpkDisjSk.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) p1 p2
    let sk := slhHashSpec p 0 pkSeed layer tree.toNat Spec.FORS_PRF kp 0 idx skSeed
    have hskGenLen : sk.length = p.n := slhHashSpec_len hv
    -- Second hash: F(ADDR_FORS_SK) -> outPtr
    obtain ⟨m2, hH2, hfr2, hrb2⟩ :=
      H.verified pid 0 pkSeedPtr layer tree Spec.FORS_TREE kp 0 idx ADDR_FORS_SK p.n outPtr
        m1 pkSeed sk
        hpid (Or.inl rfl) hconst1
        hpkBase (by rw [← hfr1.1]; exact hpkSz) hpk32
        (by simp [ADDR_HASH_OUT, ADDR_FORS_SK]) (by rw [← hfr1.1]; exact hForsSkFit) (by simp [ADDR_FORS_SK]; omega) (by omega)
        houtBase (by rw [← hfr1.1]; exact houtSz) hout32
        hlayer32 (by decide) hkp32 (by decide) hidx32
        hpkLen hpk1
        hskGenLen hrb1
    have hconst2 : SlhConstantsOK m2 := hfr2.preserve_const hconst1
    have hfnf : ForsNodeFrame mem m2 0 outPtr p.n := by
      refine ⟨hfr1.1.trans hfr2.1, fun k hk hsk _ ho p1 p3 => ?_⟩
      have p2 : k < m1.size := by rw [← hfr1.1]; exact p1
      rw [hashFrame_of_outside hfr1 hk (by exact (hsk).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) p1 p2]
      exact hashFrame_of_outside hfr2 hk ho p2 p3
    let args : List Val :=
      [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 skSeedPtr),
       .i32 (BitVec.ofNat 32 pkSeedPtr), .i32 (BitVec.ofNat 32 layer),
       .i64 tree, .i32 (BitVec.ofNat 32 kp),
       .i32 (BitVec.ofNat 32 idx), .i32 (BitVec.ofNat 32 0),
       .i32 (BitVec.ofNat 32 outPtr)]
    let locs0 : Array Val := (args ++ fnForsNode.locals.map defaultVal).toArray
    have hlocs0Sz : locs0.size = 12 := rfl
    let locs1 := locs0.set! 9 (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))
    let locs2 := locs1.set! 10 (.i32 (BitVec.ofNat 32 p.n))
    have hBody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem } fnForsNode.body .normal
        { stack := [], locals := locs2, mem := m2 } (forsNodeTrace H pid skSeedPtr pkSeedPtr 0 outPtr) := by
      have hs1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          (setParamBase 0 9) .normal { stack := [], locals := locs1, mem := mem } [] :=
        steps_setParamBase (by simp [locs0, args]) (by omega)
      have hs2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
          (loadParam32 9 P_OFF_N ++ [.localSet 10]) .normal { stack := [], locals := locs2, mem := mem }
          [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4] :=
        step_loadParam32 (by simp [locs1, hlocs0Sz]) hpid (hconst.2.2 pid hpid).2.1 (by simp [locs1, hlocs0Sz])
      have hsThen : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
          [.localGet 0, u32 0, .localGet 2, .localGet 3, .localGet 4, u32 Spec.FORS_PRF, .localGet 5,
           u32 0, .localGet 6, .localGet 1, .localGet 10, u32 ADDR_FORS_SK, .call FN_SLH_HASH,
           .localGet 0, u32 0, .localGet 2, .localGet 3, .localGet 4, u32 Spec.FORS_TREE, .localGet 5,
           u32 0, .localGet 6, u32 ADDR_FORS_SK, .localGet 10, .localGet 8, .call FN_SLH_HASH]
          .normal { stack := [], locals := locs2, mem := m2 }
          (H.trace pid 0 pkSeedPtr skSeedPtr p.n ADDR_FORS_SK ++ H.trace pid 0 pkSeedPtr ADDR_FORS_SK p.n outPtr) := by
        have hpart1 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
            [.localGet 0, u32 0, .localGet 2, .localGet 3, .localGet 4, u32 Spec.FORS_PRF, .localGet 5,
             u32 0, .localGet 6, .localGet 1, .localGet 10, u32 ADDR_FORS_SK, .call FN_SLH_HASH]
            .normal { stack := [], locals := locs2, mem := m1 }
            (H.trace pid 0 pkSeedPtr skSeedPtr p.n ADDR_FORS_SK) := by
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_u32
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_u32
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_u32
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_localGet (by simp [locs2, locs1, hlocs0Sz]; rfl)
          apply step_u32
          exact hH1 [] locs2
        have hpart2 : Steps slhDsaModule { stack := [], locals := locs2, mem := m1 }
            [.localGet 0, u32 0, .localGet 2, .localGet 3, .localGet 4, u32 Spec.FORS_TREE, .localGet 5,
             u32 0, .localGet 6, u32 ADDR_FORS_SK, .localGet 10, .localGet 8, .call FN_SLH_HASH]
            .normal { stack := [], locals := locs2, mem := m2 }
            (H.trace pid 0 pkSeedPtr ADDR_FORS_SK p.n outPtr) := by
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_u32
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_u32
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_u32
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          apply step_u32
          apply step_localGet (by simp [locs2, locs1, hlocs0Sz]; rfl)
          apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
          exact hH2 [] locs2
        exact steps_append hpart1 hpart2
      have hs3 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
          [.localGet 7, .i32Eqz,
           .ifElse
             [.localGet 0, u32 0, .localGet 2, .localGet 3, .localGet 4, u32 Spec.FORS_PRF, .localGet 5,
              u32 0, .localGet 6, .localGet 1, .localGet 10, u32 ADDR_FORS_SK, .call FN_SLH_HASH,
              .localGet 0, u32 0, .localGet 2, .localGet 3, .localGet 4, u32 Spec.FORS_TREE, .localGet 5,
              u32 0, .localGet 6, u32 ADDR_FORS_SK, .localGet 10, .localGet 8, .call FN_SLH_HASH]
             [u32 ADDR_NODE_STACK, .localGet 7, u32 1, .i32Sub, u32 64, .i32Mul, .i32Add, .localSet 11,
              .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5,
              .localGet 6, u32 1, .i32Shl, .localGet 7, u32 1, .i32Sub, .localGet 11, .call FN_FORS_NODE,
              .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5,
              .localGet 6, u32 1, .i32Shl, u32 1, .i32Add, .localGet 7, u32 1, .i32Sub,
              .localGet 11, .localGet 10, .i32Add, .call FN_FORS_NODE,
              .localGet 0, u32 1, .localGet 2, .localGet 3, .localGet 4, u32 Spec.FORS_TREE, .localGet 5,
              .localGet 7, .localGet 6, .localGet 11, .localGet 10, u32 1, .i32Shl, .localGet 8, .call FN_SLH_HASH]]
          .normal { stack := [], locals := locs2, mem := m2 }
          (.br true :: (H.trace pid 0 pkSeedPtr skSeedPtr p.n ADDR_FORS_SK ++ H.trace pid 0 pkSeedPtr ADDR_FORS_SK p.n outPtr)) := by
        apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
        apply step_i32Eqz
        simp only [beq_self_eq_true, ↓reduceIte]
        exact steps_if_true_normal (by decide) hsThen
      have hAll := steps_append0 hs1 (steps_append hs2 hs3)
      simpa [fnForsNode, forsNodeTrace, p, List.append_assoc] using hAll
    refine ⟨m2, fun stk locs => ?_, hconst2, hfnf, ?_⟩
    · exact steps_call_void (fIdx := FN_FORS_NODE) (fn := fnForsNode) (args := args)
        rfl rfl rfl rfl (Or.inl rfl) hBody
    · simpa [Spec.forsNode, Spec.forsSkGen, Spec.Adrs.setTypeAndClear, slhHashSpec, Spec.F, Spec.PRF, sk, p] using hrb2
  | z + 1, idx, outPtr, hpid, hz16, hidxBound, hlayer32, hkp32, mem, skSeed, pkSeed,
    hconst, hskLen, hskBytes, hskBase, hskSz, hsk32, hskDisjSk, hskDisjStk,
    hpkLen, hpkBytes, hpkBase, hpkSz, hpk32, hpkDisjSk, hpkDisjStk,
    houtBase, houtSz, hout32 => by
    let p := paramOfId pid
    have hp_eq : paramOfId pid = p := rfl
    simp only [hp_eq] at *
    have hpn_eq : (paramOfId pid).n = p.n := rfl
    have hpa_eq : (paramOfId pid).a = p.a := rfl
    have hpk_eq : (paramOfId pid).k = p.k := rfl
    have hpmd_eq : (paramOfId pid).mdBytes = p.mdBytes := rfl
    have hpfs_eq : (paramOfId pid).forsSigBytes = p.forsSigBytes := rfl
    have hv : p.Valid := paramOfId_valid hpid
    have hpBounds :
        16 ≤ p.n ∧ p.n ≤ 32 ∧ 1 ≤ p.a ∧ p.a ≤ 14 ∧ 1 ≤ p.k ∧ p.k ≤ 35 ∧
        p.mdBytes = (p.k * p.a + 7) / 8 ∧ p.forsSigBytes = p.k * (1 + p.a) * p.n ∧
        p.mdBytes ≤ 64 ∧ p.forsSigBytes ≤ 16800 ∧ p.k * p.n ≤ 1152 ∧
        p.k * 2 ^ p.a ≤ 573440 := paramOfId_fors_bounds hpid
    rcases hpBounds with ⟨hn16, hn32, _, _, _, _, _, _, _, _, _, _⟩
    have hpowPos : 1 ≤ 2 ^ z := Nat.one_le_pow z 2 (by decide)
    have hidxBound2 : (2 * idx + 1 + 1) * 2 ^ z ≤ 2 ^ 32 := by
      have : (2 * idx + 1 + 1) * 2 ^ z = (idx + 1) * 2 ^ (z + 1) := by
        rw [Nat.pow_succ, show 2 * idx + 1 + 1 = (idx + 1) * 2 by omega, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ z)]
      omega
    have hidxBoundL : (2 * idx + 1) * 2 ^ z ≤ 2 ^ 32 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hidxBound2
    have hidx32 : idx < 2 ^ 32 := by
      have : idx + 1 ≤ (idx + 1) * 2 ^ (z + 1) := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 2 (by decide))
      omega
    have hidx2_32 : 2 * idx + 1 < 2 ^ 32 := by
      have : 2 * idx + 1 + 1 ≤ (2 * idx + 1 + 1) * 2 ^ z := Nat.le_mul_of_pos_right _ hpowPos
      omega
    have hmemIO : IO_END ≤ mem.size := hconst.2.1
    let slot := ADDR_NODE_STACK + z * 64
    have hslotBase : ADDR_HASH_OUT + 64 ≤ slot := by simp [slot, ADDR_HASH_OUT, ADDR_NODE_STACK]; omega
    have hslot2nFit : slot + 2 * p.n ≤ mem.size := by simp [slot, ADDR_NODE_STACK, IO_END] at hmemIO ⊢; omega
    have hslot2n32 : slot + 2 * p.n < 2 ^ 32 := by simp [slot, ADDR_NODE_STACK]; omega
    have hskDisjZ : skSeedPtr + p.n ≤ ADDR_NODE_STACK ∨ ADDR_NODE_STACK + 64 * z ≤ skSeedPtr := by
      exact (hskDisjStk).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
    have hpkDisjZ : pkSeedPtr + p.n ≤ ADDR_NODE_STACK ∨ ADDR_NODE_STACK + 64 * z ≤ pkSeedPtr := by
      exact (hpkDisjStk).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
    -- First recursive call: lnode -> slot
    obtain ⟨m1, hRec1, hconst1, hfr1, hrb1⟩ :=
      fnForsNode_verified H pid skSeedPtr pkSeedPtr layer tree kp z (2 * idx) slot
        hpid (by omega) hidxBoundL hlayer32 hkp32 mem skSeed pkSeed hconst
        hskLen hskBytes hskBase hskSz hsk32 hskDisjSk hskDisjZ
        hpkLen hpkBytes hpkBase hpkSz hpk32 hpkDisjSk hpkDisjZ
        hslotBase (by omega) (by omega)
    have hsk1 : readBytes m1 skSeedPtr p.n = skSeed := by
      rw [← hskBytes]
      apply readBytes_congr hfr1.1
      intro k hk1 hk2 p1 p2
      exact hfr1.2 k (Or.inr (Or.inr (Or.inr (by omega))))
        (by exact (hskDisjSk).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (by exact (hskDisjZ).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (by exact (hskDisjStk).elim (fun h => Or.inl (by simp [slot]; omega)) (fun h => Or.inr (by simp [slot]; omega))) p1 p2
    have hpk1 : readBytes m1 pkSeedPtr p.n = pkSeed := by
      rw [← hpkBytes]
      apply readBytes_congr hfr1.1
      intro k hk1 hk2 p1 p2
      exact hfr1.2 k (Or.inr (Or.inr (Or.inr (by omega))))
        (by exact (hpkDisjSk).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (by exact (hpkDisjZ).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (by exact (hpkDisjStk).elim (fun h => Or.inl (by simp [slot]; omega)) (fun h => Or.inr (by simp [slot]; omega))) p1 p2
    -- Second recursive call: rnode -> slot + p.n
    obtain ⟨m2, hRec2, hconst2, hfr2, hrb2⟩ :=
      fnForsNode_verified H pid skSeedPtr pkSeedPtr layer tree kp z (2 * idx + 1) (slot + p.n)
        hpid (by omega) hidxBound2 hlayer32 hkp32 m1 skSeed pkSeed hconst1
        hskLen hsk1 hskBase (by rw [← hfr1.1]; exact hskSz) hsk32 hskDisjSk hskDisjZ
        hpkLen hpk1 hpkBase (by rw [← hfr1.1]; exact hpkSz) hpk32 hpkDisjSk hpkDisjZ
        (by omega) (by rw [← hfr1.1]; omega) (by omega)
    -- First slot [slot .. slot + p.n) is preserved by second recursive call
    have hrb1_m2 : readBytes m2 slot p.n =
        Spec.forsNode p skSeed (2 * idx) z pkSeed
          { layer := layer, tree := tree.toNat, typ := Spec.FORS_TREE, keypair := kp, word2 := 0, word3 := 0 } := by
      rw [← hrb1]
      apply readBytes_congr hfr2.1
      intro k hk1 hk2 p1 p2
      exact hfr2.2 k (Or.inr (Or.inr (Or.inr (by omega))))
        (Or.inr (by simp [slot, ADDR_NODE_STACK, ADDR_FORS_SK] at hk1 ⊢; omega))
        (Or.inr (by simp [slot] at hk1 ⊢; omega))
        (Or.inl (by omega)) p1 p2
    have hpk2 : readBytes m2 pkSeedPtr p.n = pkSeed := by
      rw [← hpk1]
      apply readBytes_congr hfr2.1
      intro k hk1 hk2 p1 p2
      exact hfr2.2 k (Or.inr (Or.inr (Or.inr (by omega))))
        (by exact (hpkDisjSk).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (by exact (hpkDisjZ).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (by exact (hpkDisjStk).elim (fun h => Or.inl (by simp [slot]; omega)) (fun h => Or.inr (by simp [slot]; omega))) p1 p2
    let adrs : Spec.Adrs := { layer := layer, tree := tree.toNat, typ := Spec.FORS_TREE, keypair := kp, word2 := 0, word3 := 0 }
    let lnode := Spec.forsNode p skSeed (2 * idx) z pkSeed adrs
    let rnode := Spec.forsNode p skSeed (2 * idx + 1) z pkSeed adrs
    have hpairBytes : readBytes m2 slot (2 * p.n) = lnode ++ rnode := by
      rw [show 2 * p.n = p.n + p.n by omega, readBytes_append, hrb1_m2, hrb2]
    -- Final hash: H(slot, 2*n) -> outPtr
    obtain ⟨m3, hH3, hfr3, hrb3⟩ :=
      H.verified pid 1 pkSeedPtr layer tree Spec.FORS_TREE kp (z + 1) idx slot (2 * p.n) outPtr
        m2 pkSeed (lnode ++ rnode)
        hpid (Or.inr rfl) hconst2
        hpkBase (by rw [← hfr2.1, ← hfr1.1]; exact hpkSz) hpk32
        hslotBase (by rw [← hfr2.1, ← hfr1.1]; exact hslot2nFit) hslot2n32 (by omega)
        houtBase (by rw [← hfr2.1, ← hfr1.1]; exact houtSz) hout32
        hlayer32 (by decide) hkp32 (by omega) hidx32
        hpkLen hpk2
        (by simp [lnode, rnode, forsNode_len hv]; omega) hpairBytes
    have hconst3 : SlhConstantsOK m3 := hfr3.preserve_const hconst2
    have hfnf : ForsNodeFrame mem m3 (z + 1) outPtr p.n := by
      refine ⟨hfr1.1.trans (hfr2.1.trans hfr3.1), fun k hk hsk hstk ho p1 p4 => ?_⟩
      have p2 : k < m1.size := by rw [← hfr1.1]; exact p1
      have p3 : k < m2.size := by rw [← hfr2.1]; exact p2
      have hstkZ : k < ADDR_NODE_STACK ∨ ADDR_NODE_STACK + 64 * z ≤ k := by
        exact (hstk).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
      have hout1 : k < slot ∨ slot + p.n ≤ k := by
        exact (hstk).elim (fun h => Or.inl (by simp [slot]; omega)) (fun h => Or.inr (by simp [slot]; omega))
      have hout2 : k < slot + p.n ∨ (slot + p.n) + p.n ≤ k := by
        exact (hstk).elim (fun h => Or.inl (by simp [slot]; omega)) (fun h => Or.inr (by simp [slot]; omega))
      rw [hfr1.2 k hk hsk hstkZ hout1 p1 p2,
          hfr2.2 k hk hsk hstkZ hout2 p2 p3]
      exact hashFrame_of_outside hfr3 hk ho p3 p4
    let args : List Val :=
      [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 skSeedPtr),
       .i32 (BitVec.ofNat 32 pkSeedPtr), .i32 (BitVec.ofNat 32 layer),
       .i64 tree, .i32 (BitVec.ofNat 32 kp),
       .i32 (BitVec.ofNat 32 idx), .i32 (BitVec.ofNat 32 (z + 1)),
       .i32 (BitVec.ofNat 32 outPtr)]
    let locs0 : Array Val := (args ++ fnForsNode.locals.map defaultVal).toArray
    have hlocs0Sz : locs0.size = 12 := rfl
    let locs1 := locs0.set! 9 (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))
    let locs2 := locs1.set! 10 (.i32 (BitVec.ofNat 32 p.n))
    let locs3 := locs2.set! 11 (.i32 (BitVec.ofNat 32 slot))
    have hBody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem } fnForsNode.body .normal
        { stack := [], locals := locs3, mem := m3 } (forsNodeTrace H pid skSeedPtr pkSeedPtr (z + 1) outPtr) := by
      have hs1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          (setParamBase 0 9) .normal { stack := [], locals := locs1, mem := mem } [] :=
        steps_setParamBase (by simp [locs0, args]) (by omega)
      have hs2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
          (loadParam32 9 P_OFF_N ++ [.localSet 10]) .normal { stack := [], locals := locs2, mem := mem }
          [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4] :=
        step_loadParam32 (by simp [locs1, hlocs0Sz]) hpid (hconst.2.2 pid hpid).2.1 (by simp [locs1, hlocs0Sz])
      have hsElse0 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
          [u32 ADDR_NODE_STACK, .localGet 7, u32 1, .i32Sub, u32 64, .i32Mul, .i32Add, .localSet 11]
          .normal { stack := [], locals := locs3, mem := mem } [] := by
        apply step_u32
        apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
        apply step_u32; apply step_i32Sub
        rw [bv32_sub (by omega) (by omega), show z + 1 - 1 = z by omega]
        apply step_u32; apply step_i32Mul; rw [bv32_mul]
        apply step_i32Add; rw [bv32_add]
        exact step_localSet (by simp [locs2, locs1, hlocs0Sz]) (steps_nil _ _)
      have hsElse1 : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
          [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5,
           .localGet 6, u32 1, .i32Shl, .localGet 7, u32 1, .i32Sub, .localGet 11, .call FN_FORS_NODE]
          .normal { stack := [], locals := locs3, mem := m1 }
          (forsNodeTrace H pid skSeedPtr pkSeedPtr z slot) := by
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_u32; apply step_i32Shl
        rw [bv32_shl_nat (by omega) (by decide), show idx * 2 ^ 1 = 2 * idx by omega]
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_u32; apply step_i32Sub
        rw [bv32_sub (by omega) (by omega), show z + 1 - 1 = z by omega]
        apply step_localGet (by simp [locs3, locs2, locs1, hlocs0Sz]; rfl)
        exact hRec1 [] locs3
      have hsElse2 : Steps slhDsaModule { stack := [], locals := locs3, mem := m1 }
          [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5,
           .localGet 6, u32 1, .i32Shl, u32 1, .i32Add, .localGet 7, u32 1, .i32Sub,
           .localGet 11, .localGet 10, .i32Add, .call FN_FORS_NODE]
          .normal { stack := [], locals := locs3, mem := m2 }
          (forsNodeTrace H pid skSeedPtr pkSeedPtr z (slot + p.n)) := by
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_u32; apply step_i32Shl
        rw [bv32_shl_nat (by omega) (by decide), show idx * 2 ^ 1 = 2 * idx by omega]
        apply step_u32; apply step_i32Add; rw [bv32_add]
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_u32; apply step_i32Sub
        rw [bv32_sub (by omega) (by omega), show z + 1 - 1 = z by omega]
        apply step_localGet (by simp [locs3, locs2, locs1, hlocs0Sz]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, hlocs0Sz]; rfl)
        apply step_i32Add; rw [bv32_add]
        exact hRec2 [] locs3
      have hsElse3 : Steps slhDsaModule { stack := [], locals := locs3, mem := m2 }
          [.localGet 0, u32 1, .localGet 2, .localGet 3, .localGet 4, u32 Spec.FORS_TREE, .localGet 5,
           .localGet 7, .localGet 6, .localGet 11, .localGet 10, u32 1, .i32Shl, .localGet 8, .call FN_SLH_HASH]
          .normal { stack := [], locals := locs3, mem := m3 }
          (H.trace pid 1 pkSeedPtr slot (2 * p.n) outPtr) := by
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_u32
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_u32
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, hlocs0Sz]; rfl)
        apply step_localGet (by simp [locs3, locs2, locs1, hlocs0Sz]; rfl)
        apply step_u32; apply step_i32Shl
        rw [bv32_shl_nat (by omega) (by decide), show p.n * 2 ^ 1 = 2 * p.n by omega]
        apply step_localGet (by simp [locs3, locs2, locs1, locs0, args]; rfl)
        exact hH3 [] locs3
      have hsElse := steps_append0 hsElse0 (steps_append hsElse1 (steps_append hsElse2 hsElse3))
      have hs3 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
          [.localGet 7, .i32Eqz,
           .ifElse
             [.localGet 0, u32 0, .localGet 2, .localGet 3, .localGet 4, u32 Spec.FORS_PRF, .localGet 5,
              u32 0, .localGet 6, .localGet 1, .localGet 10, u32 ADDR_FORS_SK, .call FN_SLH_HASH,
              .localGet 0, u32 0, .localGet 2, .localGet 3, .localGet 4, u32 Spec.FORS_TREE, .localGet 5,
              u32 0, .localGet 6, u32 ADDR_FORS_SK, .localGet 10, .localGet 8, .call FN_SLH_HASH]
             [u32 ADDR_NODE_STACK, .localGet 7, u32 1, .i32Sub, u32 64, .i32Mul, .i32Add, .localSet 11,
              .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5,
              .localGet 6, u32 1, .i32Shl, .localGet 7, u32 1, .i32Sub, .localGet 11, .call FN_FORS_NODE,
              .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5,
              .localGet 6, u32 1, .i32Shl, u32 1, .i32Add, .localGet 7, u32 1, .i32Sub,
              .localGet 11, .localGet 10, .i32Add, .call FN_FORS_NODE,
              .localGet 0, u32 1, .localGet 2, .localGet 3, .localGet 4, u32 Spec.FORS_TREE, .localGet 5,
              .localGet 7, .localGet 6, .localGet 11, .localGet 10, u32 1, .i32Shl, .localGet 8, .call FN_SLH_HASH]]
          .normal { stack := [], locals := locs3, mem := m3 }
          (.br false :: (forsNodeTrace H pid skSeedPtr pkSeedPtr z slot ++
            (forsNodeTrace H pid skSeedPtr pkSeedPtr z (slot + p.n) ++
             H.trace pid 1 pkSeedPtr slot (2 * p.n) outPtr))) := by
        apply step_localGet (by simp [locs2, locs1, locs0, args]; rfl)
        apply step_i32Eqz
        rw [bv32_ne_zero (by omega) (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact steps_if_false_normal (by simpa [List.append_assoc] using hsElse)
      have hAll := steps_append0 hs1 (steps_append hs2 hs3)
      simpa [fnForsNode, forsNodeTrace, p, slot, List.append_assoc] using hAll
    refine ⟨m3, fun stk locs => ?_, hconst3, hfnf, ?_⟩
    · exact steps_call_void (fIdx := FN_FORS_NODE) (fn := fnForsNode) (args := args)
        rfl rfl rfl rfl (Or.inl rfl) hBody
    · simpa [Spec.forsNode, slhHashSpec, Spec.T, Spec.H, lnode, rnode, adrs, p] using hrb3

/-! ## 3. Proof of `FN_FORS_SIGN` (`fors_sign`) -/

/-- `FN_FORS_SIGN` modifies only hash scratch, `ADDR_FORS_IDX` `[27392..27536)`,
    `ADDR_FORS_SK` `[28800..28832)`, `ADDR_NODE_STACK` `[29184..30208)`, and
    `[sigOutPtr .. sigOutPtr + sigLen)`. In particular it preserves constants `[0..4096)`,
    `[16384..16736)`, and `[16940..20480)` (including `ADDR_SLH_R` and `ADDR_SLH_DIGEST`). -/
def ForsSignFrame (m m' : Mem) (sigOutPtr sigLen : Nat) : Prop :=
  m.size = m'.size ∧
  ∀ k, OutsideHashScratch k →
    (k < ADDR_FORS_IDX ∨ ADDR_FORS_IDX + 144 ≤ k) →
    (k < ADDR_FORS_SK ∨ ADDR_FORS_SK + 32 ≤ k) →
    (k < ADDR_NODE_STACK ∨ ADDR_NODE_STACK + 1024 ≤ k) →
    (k < sigOutPtr ∨ sigOutPtr + sigLen ≤ k) →
    ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2

theorem ForsSignFrame.preserve_const {m m' : Mem} {sigOutPtr sigLen : Nat}
    (hc : SlhConstantsOK m) (hf : ForsSignFrame m m' sigOutPtr sigLen) (ho : FULL_SCRATCH_BASE ≤ sigOutPtr) :
    SlhConstantsOK m' := by
  have hfr : MemEqOutside m m' FULL_SCRATCH_BASE m.size := by
    refine ⟨hf.1, fun k hk h1 h2 => ?_⟩
    rcases hk with hlt | hge
    · exact hf.2 k (Or.inl hlt)
        (Or.inl (by simp [FULL_SCRATCH_BASE, ADDR_FORS_IDX] at hlt ⊢; omega))
        (Or.inl (by simp [FULL_SCRATCH_BASE, ADDR_FORS_SK] at hlt ⊢; omega))
        (Or.inl (by simp [FULL_SCRATCH_BASE, ADDR_NODE_STACK] at hlt ⊢; omega))
        (Or.inl (by omega)) h1 h2
    · omega
  exact hc.preserve hfr (Nat.le_refl _)

/-- Universal constant-time leakage trace of `FN_FORS_SIGN`: completely independent of
    `md`, `skSeed`, `pkSeed`, `layer`, `tree`, `keypair`, and all FORS indices. -/
def forsSignTrace (H : SlhHashContract) (pid mdPtr skSeedPtr pkSeedPtr sigOutPtr : Nat) : List WasmLeak :=
  let p := paramOfId pid
  [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4,
   .load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_A) 4,
   .load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_K) 4] ++
  base2bTrace mdPtr p.a p.k ADDR_FORS_IDX ++
  wasmForTrace p.k (fun i =>
    let treeBase := sigOutPtr + i * (p.a + 1) * p.n
    [.load (ADDR_FORS_IDX + 4 * i) 4] ++
    H.trace pid 0 pkSeedPtr skSeedPtr p.n treeBase ++
    wasmForTrace p.a (fun j =>
      forsNodeTrace H pid skSeedPtr pkSeedPtr j (treeBase + (j + 1) * p.n)))

theorem fnForsSign_verified (H : SlhHashContract)
    (pid mdPtr skSeedPtr pkSeedPtr layer : Nat) (tree : BitVec 64) (kp sigOutPtr : Nat)
    (hpid : pid < 12) (hlayer32 : layer < 2 ^ 32) (hkp32 : kp < 2 ^ 32)
    (mem : Mem) (md skSeed pkSeed : Spec.Bytes)
    (hconst : SlhConstantsOK mem)
    (hmdLen : md.length = (paramOfId pid).mdBytes)
    (hmdBytes : readBytes mem mdPtr (paramOfId pid).mdBytes = md)
    (hmdSz : mdPtr + (paramOfId pid).mdBytes ≤ mem.size)
    (hmd32 : mdPtr + (paramOfId pid).mdBytes < 2 ^ 32)
    (hmdDisjIdx : mdPtr + (paramOfId pid).mdBytes ≤ ADDR_FORS_IDX ∨ ADDR_FORS_IDX + 144 ≤ mdPtr)
    (hskLen : skSeed.length = (paramOfId pid).n)
    (hskBytes : readBytes mem skSeedPtr (paramOfId pid).n = skSeed)
    (hskBase : ADDR_HASH_OUT + 64 ≤ skSeedPtr)
    (hskSz : skSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hsk32 : skSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hskDisjIdx : skSeedPtr + (paramOfId pid).n ≤ ADDR_FORS_IDX ∨ ADDR_FORS_IDX + 144 ≤ skSeedPtr)
    (hskDisjSk : skSeedPtr + (paramOfId pid).n ≤ ADDR_FORS_SK ∨ ADDR_FORS_SK + 32 ≤ skSeedPtr)
    (hskDisjStk : skSeedPtr + (paramOfId pid).n ≤ ADDR_NODE_STACK ∨ ADDR_NODE_STACK + 1024 ≤ skSeedPtr)
    (hskDisjOut : skSeedPtr + (paramOfId pid).n ≤ sigOutPtr ∨ sigOutPtr + (paramOfId pid).forsSigBytes ≤ skSeedPtr)
    (hpkLen : pkSeed.length = (paramOfId pid).n)
    (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed)
    (hpkBase : ADDR_HASH_OUT + 64 ≤ pkSeedPtr)
    (hpkSz : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hpkDisjIdx : pkSeedPtr + (paramOfId pid).n ≤ ADDR_FORS_IDX ∨ ADDR_FORS_IDX + 144 ≤ pkSeedPtr)
    (hpkDisjSk : pkSeedPtr + (paramOfId pid).n ≤ ADDR_FORS_SK ∨ ADDR_FORS_SK + 32 ≤ pkSeedPtr)
    (hpkDisjStk : pkSeedPtr + (paramOfId pid).n ≤ ADDR_NODE_STACK ∨ ADDR_NODE_STACK + 1024 ≤ pkSeedPtr)
    (hpkDisjOut : pkSeedPtr + (paramOfId pid).n ≤ sigOutPtr ∨ sigOutPtr + (paramOfId pid).forsSigBytes ≤ pkSeedPtr)
    (hsigBase : ADDR_HASH_OUT + 64 ≤ sigOutPtr)
    (hsigSz : sigOutPtr + (paramOfId pid).forsSigBytes ≤ mem.size)
    (hsig32 : sigOutPtr + (paramOfId pid).forsSigBytes < 2 ^ 32)
    (hsigDisjIdx : sigOutPtr + (paramOfId pid).forsSigBytes ≤ ADDR_FORS_IDX ∨ ADDR_FORS_IDX + 144 ≤ sigOutPtr)
    (hsigDisjSk : sigOutPtr + (paramOfId pid).forsSigBytes ≤ ADDR_FORS_SK ∨ ADDR_FORS_SK + 32 ≤ sigOutPtr)
    (hsigDisjStk : sigOutPtr + (paramOfId pid).forsSigBytes ≤ ADDR_NODE_STACK ∨ ADDR_NODE_STACK + 1024 ≤ sigOutPtr) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 sigOutPtr) :: .i32 (BitVec.ofNat 32 kp) ::
                   .i64 tree :: .i32 (BitVec.ofNat 32 layer) ::
                   .i32 (BitVec.ofNat 32 pkSeedPtr) :: .i32 (BitVec.ofNat 32 skSeedPtr) ::
                   .i32 (BitVec.ofNat 32 mdPtr) :: .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_FORS_SIGN] .normal
        { stack := stk, locals := locs, mem := mem' }
        (forsSignTrace H pid mdPtr skSeedPtr pkSeedPtr sigOutPtr)) ∧
      SlhConstantsOK mem' ∧
      ForsSignFrame mem mem' sigOutPtr (paramOfId pid).forsSigBytes ∧
      readBytes mem' sigOutPtr (paramOfId pid).forsSigBytes =
        Spec.forsSign (paramOfId pid) md skSeed pkSeed
          { layer := layer, tree := tree.toNat, typ := Spec.FORS_TREE, keypair := kp, word2 := 0, word3 := 0 } := by
  let p := paramOfId pid
  have hp_eq : paramOfId pid = p := rfl
  simp only [hp_eq] at *
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpa_eq : (paramOfId pid).a = p.a := rfl
  have hpk_eq : (paramOfId pid).k = p.k := rfl
  have hpmd_eq : (paramOfId pid).mdBytes = p.mdBytes := rfl
  have hpfs_eq : (paramOfId pid).forsSigBytes = p.forsSigBytes := rfl
  have hpBounds :
      16 ≤ p.n ∧ p.n ≤ 32 ∧ 1 ≤ p.a ∧ p.a ≤ 14 ∧ 1 ≤ p.k ∧ p.k ≤ 35 ∧
      p.mdBytes = (p.k * p.a + 7) / 8 ∧ p.forsSigBytes = p.k * (1 + p.a) * p.n ∧
      p.mdBytes ≤ 64 ∧ p.forsSigBytes ≤ 16800 ∧ p.k * p.n ≤ 1152 ∧
      p.k * 2 ^ p.a ≤ 573440 := paramOfId_fors_bounds hpid
  rcases hpBounds with ⟨hn16, hn32, ha1, ha14, hk1, hk35, hmdDef, hfsDef, _, _, _, hkpow⟩
  let adrs : Spec.Adrs := { layer := layer, tree := tree.toNat, typ := Spec.FORS_TREE, keypair := kp, word2 := 0, word3 := 0 }
  let indices := Spec.base2b md p.a p.k
  have hmemIO : IO_END ≤ mem.size := hconst.2.1
  -- Step 1: FN_BASE2B(mdPtr, a, k, ADDR_FORS_IDX)
  obtain ⟨m1, hB2b, hsz1, hfr1, hIdxMemRaw⟩ :=
    fnBase2b_verified mdPtr p.a p.k ADDR_FORS_IDX mem md
      (by omega) (by omega) (by omega)
      (by rw [hmdLen, hmdDef]; exact Nat.le_refl _)
      (by rw [hmdLen]; exact hmdBytes)
      (by rw [hmdLen]; exact hmdSz)
      (by rw [hmdLen]; exact hmd32)
      (by simp [ADDR_FORS_IDX, IO_END] at hmemIO ⊢; omega)
      (by simp [ADDR_FORS_IDX]; omega)
      (by rw [hmdLen]; exact (hmdDisjIdx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have hIdxMem : ∀ t, t < p.k → memLoad32LE m1 (ADDR_FORS_IDX + 4 * t) = .ok (BitVec.ofNat 32 indices[t]!) := by
    intro t ht
    have h1 := hIdxMemRaw t ht
    have hlt : t < indices.length := by rw [base2b_len]; exact ht
    simpa [indices, getElem!_pos indices t hlt] using h1
  have hfsf1 : ForsSignFrame mem m1 sigOutPtr p.forsSigBytes := by
    refine ⟨hsz1.symm, fun k _ hidx _ _ _ p1 p2 => ?_⟩
    exact hfr1.2 k (by exact (hidx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) p1 p2
  -- Locals setup
  let args : List Val :=
    [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 mdPtr),
     .i32 (BitVec.ofNat 32 skSeedPtr), .i32 (BitVec.ofNat 32 pkSeedPtr),
     .i32 (BitVec.ofNat 32 layer), .i64 tree,
     .i32 (BitVec.ofNat 32 kp), .i32 (BitVec.ofNat 32 sigOutPtr)]
  let locs0 : Array Val := (args ++ fnForsSign.locals.map defaultVal).toArray
  have hlocs0Sz : locs0.size = 16 := rfl
  let locs1 := locs0.set! 8 (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))
  let locs2 := locs1.set! 9 (.i32 (BitVec.ofNat 32 p.n))
  let locs3 := locs2.set! 10 (.i32 (BitVec.ofNat 32 p.a))
  let locs4 := locs3.set! 11 (.i32 (BitVec.ofNat 32 p.k))
  have hlocs4Sz : locs4.size = 16 := by simp [locs4, locs3, locs2, locs1, hlocs0Sz]
  -- Tree block spec helper
  let treeSig : Nat → Spec.Bytes := fun i =>
    Spec.forsSkGen p skSeed pkSeed adrs (i * 2 ^ p.a + indices[i]!) ++
      (List.range p.a).flatMap fun j =>
        let s := (indices[i]! / 2 ^ j) ^^^ 1
        Spec.forsNode p skSeed (i * 2 ^ (p.a - j) + s) j pkSeed adrs
  -- Outer loop over i = 0 .. p.k - 1
  let OuterInv : Nat → Array Val → Mem → Prop := fun i ls m =>
    ls[0]? = some (.i32 (BitVec.ofNat 32 pid)) ∧
    ls[2]? = some (.i32 (BitVec.ofNat 32 skSeedPtr)) ∧
    ls[3]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) ∧
    ls[4]? = some (.i32 (BitVec.ofNat 32 layer)) ∧
    ls[5]? = some (.i64 tree) ∧
    ls[6]? = some (.i32 (BitVec.ofNat 32 kp)) ∧
    ls[7]? = some (.i32 (BitVec.ofNat 32 sigOutPtr)) ∧
    ls[9]? = some (.i32 (BitVec.ofNat 32 p.n)) ∧
    ls[10]? = some (.i32 (BitVec.ofNat 32 p.a)) ∧
    ls[11]? = some (.i32 (BitVec.ofNat 32 p.k)) ∧
    ForsSignFrame mem m sigOutPtr p.forsSigBytes ∧
    (∀ t, t < p.k → memLoad32LE m (ADDR_FORS_IDX + 4 * t) = .ok (BitVec.ofNat 32 indices[t]!)) ∧
    (∀ t, t < i → readBytes m (sigOutPtr + t * ((1 + p.a) * p.n)) ((1 + p.a) * p.n) = treeSig t)
  let outerTr : Nat → List WasmLeak := fun i =>
    let treeBase := sigOutPtr + i * (p.a + 1) * p.n
    [.load (ADDR_FORS_IDX + 4 * i) 4] ++
    H.trace pid 0 pkSeedPtr skSeedPtr p.n treeBase ++
    wasmForTrace p.a (fun j =>
      forsNodeTrace H pid skSeedPtr pkSeedPtr j (treeBase + (j + 1) * p.n))
  have hOuter : ∃ locsF memF,
      Steps slhDsaModule { stack := [], locals := locs4, mem := m1 }
        (wasmFor 12 [.localGet 11]
          ([u32 ADDR_FORS_IDX, .localGet 12, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet 14,
            .localGet 7, .localGet 12, .localGet 10, u32 1, .i32Add, .i32Mul, .localGet 9, .i32Mul, .i32Add, .localSet 15,
            .localGet 0, u32 0, .localGet 3, .localGet 4, .localGet 5, u32 Spec.FORS_PRF, .localGet 6,
            u32 0, .localGet 12, .localGet 10, .i32Shl, .localGet 14, .i32Add,
            .localGet 2, .localGet 9, .localGet 15, .call FN_SLH_HASH] ++
           wasmFor 13 [.localGet 10]
             [.localGet 0, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6,
              .localGet 12, .localGet 10, .localGet 13, .i32Sub, .i32Shl,
              .localGet 14, .localGet 13, .i32ShrU, u32 1, .i32Xor, .i32Add,
              .localGet 13,
              .localGet 15, .localGet 13, u32 1, .i32Add, .localGet 9, .i32Mul, .i32Add,
              .call FN_FORS_NODE]))
        .normal { stack := [], locals := locsF, mem := memF }
        (wasmForTrace p.k outerTr) ∧
      locsF.size = 16 ∧
      locsF[12]? = some (.i32 (BitVec.ofNat 32 p.k)) ∧
      OuterInv p.k locsF memF := by
    apply steps_wasmFor_explicit (n := p.k) (nLocals := 16) (by omega) (by decide) outerTr OuterInv
    · intro k _ ls m hinv _
      exact step_localGet hinv.2.2.2.2.2.2.2.2.2.1 (steps_nil _ _)
    · intro i hi ls m hinv hlsSz hli
      rcases hinv with ⟨hl0, hl2, hl3, hl4, hl5, hl6, hl7, hl9, hl10, hl11, hfsfM, hIdxM, hTreesM⟩
      have hconstM : SlhConstantsOK m := hfsfM.preserve_const hconst (by simp [FULL_SCRATCH_BASE, ADDR_HASH_OUT] at hsigBase ⊢; omega)
      have hskM : readBytes m skSeedPtr p.n = skSeed := by
        rw [← hskBytes]
        apply readBytes_congr hfsfM.1
        intro k hk1 hk2 p1 p2
        exact hfsfM.2 k (Or.inr (Or.inr (Or.inr (by omega))))
          (disj_of_range hskDisjIdx hk1 hk2)
          (disj_of_range hskDisjSk hk1 hk2)
          (disj_of_range hskDisjStk hk1 hk2)
          (disj_of_range hskDisjOut hk1 hk2) p1 p2
      have hpkM : readBytes m pkSeedPtr p.n = pkSeed := by
        rw [← hpkBytes]
        apply readBytes_congr hfsfM.1
        intro k hk1 hk2 p1 p2
        exact hfsfM.2 k (Or.inr (Or.inr (Or.inr (by omega))))
          (disj_of_range hpkDisjIdx hk1 hk2)
          (disj_of_range hpkDisjSk hk1 hk2)
          (disj_of_range hpkDisjStk hk1 hk2)
          (disj_of_range hpkDisjOut hk1 hk2) p1 p2
      let idxVal := indices[i]!
      have hidxLtPow : idxVal < 2 ^ p.a := base2b_getElem!_lt md p.a p.k i hi
      have hpowLe : 2 ^ p.a ≤ 16384 :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) ha14) (by decide)
      have hLeafBound : i * 2 ^ p.a + idxVal < 2 ^ 32 := by
        have h1 : i * 2 ^ p.a + idxVal < (i + 1) * 2 ^ p.a := by rw [Nat.succ_mul]; omega
        have h2 : (i + 1) * 2 ^ p.a ≤ p.k * 2 ^ p.a := Nat.mul_le_mul_right _ hi
        omega
      let treeBase := sigOutPtr + i * (p.a + 1) * p.n
      have hnLeBlock : p.n ≤ (1 + p.a) * p.n := by rw [Nat.add_mul, Nat.one_mul]; omega
      have htreeEndLe : treeBase + (1 + p.a) * p.n ≤ sigOutPtr + p.forsSigBytes := by
        have h1 : (i + 1) * (1 + p.a) ≤ p.k * (1 + p.a) := Nat.mul_le_mul_right _ hi
        have h2 : (i + 1) * (1 + p.a) * p.n ≤ p.k * (1 + p.a) * p.n := Nat.mul_le_mul_right p.n h1
        have h3 : i * (p.a + 1) * p.n + (1 + p.a) * p.n = (i + 1) * (1 + p.a) * p.n := by
          rw [Nat.add_comm p.a 1, ← Nat.add_mul, Nat.succ_mul]
        simp only [treeBase, hfsDef]; omega
      -- Step A: load idx, compute treeBase, call FN_SLH_HASH for forsSkGen -> treeBase
      obtain ⟨mA, hHashSk, hfrA, hrbSk⟩ :=
        H.verified pid 0 pkSeedPtr layer tree Spec.FORS_PRF kp 0 (i * 2 ^ p.a + idxVal)
          skSeedPtr p.n treeBase
          m pkSeed skSeed
          hpid (Or.inl rfl) hconstM
          hpkBase (by rw [← hfsfM.1]; exact hpkSz) hpk32
          hskBase (by rw [← hfsfM.1]; exact hskSz) hsk32 (by omega)
          (by simp only [treeBase]; omega) (by rw [← hfsfM.1]; omega) (by omega)
          hlayer32 (by decide) hkp32 (by decide) hLeafBound
          hpkLen hpkM
          hskLen hskM
      let lsA := (ls.set! 14 (.i32 (BitVec.ofNat 32 idxVal))).set! 15 (.i32 (BitVec.ofNat 32 treeBase))
      have hlsASz : lsA.size = 16 := by simp [lsA, hlsSz]
      have hPreA : Steps slhDsaModule { stack := [], locals := ls, mem := m }
          [u32 ADDR_FORS_IDX, .localGet 12, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet 14,
           .localGet 7, .localGet 12, .localGet 10, u32 1, .i32Add, .i32Mul, .localGet 9, .i32Mul, .i32Add, .localSet 15,
           .localGet 0, u32 0, .localGet 3, .localGet 4, .localGet 5, u32 Spec.FORS_PRF, .localGet 6,
           u32 0, .localGet 12, .localGet 10, .i32Shl, .localGet 14, .i32Add,
           .localGet 2, .localGet 9, .localGet 15, .call FN_SLH_HASH]
          .normal { stack := [], locals := lsA, mem := mA }
          ([.load (ADDR_FORS_IDX + 4 * i) 4] ++ H.trace pid 0 pkSeedPtr skSeedPtr p.n treeBase) := by
        apply step_u32; apply step_localGet hli; apply step_u32; apply step_i32Mul; rw [bv32_mul]
        apply step_i32Add; rw [bv32_add, show i * 4 = 4 * i by omega]
        apply step_i32Load0 (by simp [ADDR_FORS_IDX]; omega) (hIdxM i hi)
        apply step_localSet (by omega)
        apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact hl7)
        apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact hli)
        apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact hl10)
        apply step_u32; apply step_i32Add; rw [bv32_add]
        apply step_i32Mul; rw [bv32_mul]
        apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact hl9)
        apply step_i32Mul; rw [bv32_mul]
        apply step_i32Add; rw [bv32_add]
        apply step_localSet (by simp [hlsSz])
        apply step_localGet (by simp [hl0]; rfl)
        apply step_u32
        apply step_localGet (by simp [hl3]; rfl)
        apply step_localGet (by simp [hl4]; rfl)
        apply step_localGet (by simp [hl5]; rfl)
        apply step_u32
        apply step_localGet (by simp [hl6]; rfl)
        apply step_u32
        apply step_localGet (by simp [hli]; rfl)
        apply step_localGet (by simp [hl10]; rfl)
        apply step_i32Shl; rw [bv32_shl_nat (by omega) (by omega)]
        apply step_localGet (by rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)])
        apply step_i32Add; rw [bv32_add]
        apply step_localGet (by simp [hl2]; rfl)
        apply step_localGet (by simp [hl9]; rfl)
        apply step_localGet (by rw [getElem?_set!_eq (by simp [hlsSz])])
        exact hHashSk [] lsA
      -- Framing from mem to mA
      have hfsfA : ForsSignFrame mem mA sigOutPtr p.forsSigBytes := by
        refine ⟨hfsfM.1.trans hfrA.1, fun k hk hidx hsk hstk ho p1 p3 => ?_⟩
        have p2 : k < m.size := by rw [← hfsfM.1]; exact p1
        rw [hfsfM.2 k hk hidx hsk hstk ho p1 p2]
        exact hashFrame_of_outside hfrA hk (by exact (ho).elim (fun h => Or.inl (by simp only [treeBase]; omega)) (fun h => Or.inr (by simp only [treeBase]; omega))) p2 p3
      have hIdxA : ∀ t, t < p.k → memLoad32LE mA (ADDR_FORS_IDX + 4 * t) = .ok (BitVec.ofNat 32 indices[t]!) := by
        intro t ht
        rw [← hIdxM t ht]
        apply memLoad32LE_congr hfrA.1
        intro k hk1 hk2 p1 p2
        exact hashFrame_of_outside hfrA (Or.inr (Or.inr (Or.inr (by simp [ADDR_HASH_OUT, ADDR_FORS_IDX] at hk1 ⊢; omega))))
          (hsigDisjIdx.elim (fun h => Or.inr (by simp only [treeBase] at htreeEndLe ⊢; omega))
            (fun h => Or.inl (by simp only [treeBase]; omega))) p1 p2
      have hTreesA : ∀ t, t < i → readBytes mA (sigOutPtr + t * ((1 + p.a) * p.n)) ((1 + p.a) * p.n) = treeSig t := by
        intro t ht
        rw [← hTreesM t ht]
        apply readBytes_congr hfrA.1
        intro k hk1 hk2 p1 p2
        have hle : (t + 1) * ((1 + p.a) * p.n) ≤ i * (p.a + 1) * p.n := by
          have h2 : (t + 1) * ((1 + p.a) * p.n) ≤ i * ((1 + p.a) * p.n) := Nat.mul_le_mul_right ((1 + p.a) * p.n) ht
          have h3 : i * ((1 + p.a) * p.n) = i * (p.a + 1) * p.n := by rw [Nat.add_comm 1 p.a, Nat.mul_assoc]
          omega
        exact hashFrame_of_outside hfrA (Or.inr (Or.inr (Or.inr (by omega))))
          (Or.inl (by simp only [treeBase]; rw [Nat.succ_mul] at hle; omega)) p1 p2
      -- Step B: Inner loop over j = 0 .. p.a - 1 calling FN_FORS_NODE
      let authNode : Nat → Spec.Bytes := fun j =>
        let s := (idxVal / 2 ^ j) ^^^ 1
        Spec.forsNode p skSeed (i * 2 ^ (p.a - j) + s) j pkSeed adrs
      let InnerInv : Nat → Array Val → Mem → Prop := fun j lsJ mJ =>
        lsJ[0]? = some (.i32 (BitVec.ofNat 32 pid)) ∧
        lsJ[2]? = some (.i32 (BitVec.ofNat 32 skSeedPtr)) ∧
        lsJ[3]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) ∧
        lsJ[4]? = some (.i32 (BitVec.ofNat 32 layer)) ∧
        lsJ[5]? = some (.i64 tree) ∧
        lsJ[6]? = some (.i32 (BitVec.ofNat 32 kp)) ∧
        lsJ[7]? = some (.i32 (BitVec.ofNat 32 sigOutPtr)) ∧
        lsJ[9]? = some (.i32 (BitVec.ofNat 32 p.n)) ∧
        lsJ[10]? = some (.i32 (BitVec.ofNat 32 p.a)) ∧
        lsJ[11]? = some (.i32 (BitVec.ofNat 32 p.k)) ∧
        lsJ[12]? = some (.i32 (BitVec.ofNat 32 i)) ∧
        lsJ[14]? = some (.i32 (BitVec.ofNat 32 idxVal)) ∧
        lsJ[15]? = some (.i32 (BitVec.ofNat 32 treeBase)) ∧
        ForsSignFrame mem mJ sigOutPtr p.forsSigBytes ∧
        (∀ t, t < p.k → memLoad32LE mJ (ADDR_FORS_IDX + 4 * t) = .ok (BitVec.ofNat 32 indices[t]!)) ∧
        (∀ t, t < i → readBytes mJ (sigOutPtr + t * ((1 + p.a) * p.n)) ((1 + p.a) * p.n) = treeSig t) ∧
        readBytes mJ treeBase p.n = Spec.forsSkGen p skSeed pkSeed adrs (i * 2 ^ p.a + idxVal) ∧
        (∀ r, r < j → readBytes mJ (treeBase + p.n + r * p.n) p.n = authNode r)
      let innerTr : Nat → List WasmLeak := fun j =>
        forsNodeTrace H pid skSeedPtr pkSeedPtr j (treeBase + (j + 1) * p.n)
      have hInner : ∃ lsB mB,
          Steps slhDsaModule { stack := [], locals := lsA, mem := mA }
            (wasmFor 13 [.localGet 10]
              [.localGet 0, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6,
               .localGet 12, .localGet 10, .localGet 13, .i32Sub, .i32Shl,
               .localGet 14, .localGet 13, .i32ShrU, u32 1, .i32Xor, .i32Add,
               .localGet 13,
               .localGet 15, .localGet 13, u32 1, .i32Add, .localGet 9, .i32Mul, .i32Add,
               .call FN_FORS_NODE])
            .normal { stack := [], locals := lsB, mem := mB }
            (wasmForTrace p.a innerTr) ∧
          lsB.size = 16 ∧
          lsB[13]? = some (.i32 (BitVec.ofNat 32 p.a)) ∧
          InnerInv p.a lsB mB := by
        apply steps_wasmFor_explicit (n := p.a) (nLocals := 16) (by omega) (by decide) innerTr InnerInv
        · intro k _ lsJ mJ hJ _
          exact step_localGet hJ.2.2.2.2.2.2.2.2.1 (steps_nil _ _)
        · intro j hj lsJ mJ hJ hlsJSz hlj
          rcases hJ with ⟨j0, j2, j3, j4, j5, j6, j7, j9, j10, j11, j12, j14, j15, hfsfJ, hIdxJ, hTreesJ, hSkJ, hAuthJ⟩
          have hconstJ : SlhConstantsOK mJ := hfsfJ.preserve_const hconst (by simp [FULL_SCRATCH_BASE, ADDR_HASH_OUT] at hsigBase ⊢; omega)
          have hskJ : readBytes mJ skSeedPtr p.n = skSeed := by
            rw [← hskBytes]
            apply readBytes_congr hfsfJ.1
            intro k hk1 hk2 p1 p2
            exact hfsfJ.2 k (Or.inr (Or.inr (Or.inr (by omega))))
              (disj_of_range hskDisjIdx hk1 hk2)
              (disj_of_range hskDisjSk hk1 hk2)
              (disj_of_range hskDisjStk hk1 hk2)
              (disj_of_range hskDisjOut hk1 hk2) p1 p2
          have hpkJ : readBytes mJ pkSeedPtr p.n = pkSeed := by
            rw [← hpkBytes]
            apply readBytes_congr hfsfJ.1
            intro k hk1 hk2 p1 p2
            exact hfsfJ.2 k (Or.inr (Or.inr (Or.inr (by omega))))
              (disj_of_range hpkDisjIdx hk1 hk2)
              (disj_of_range hpkDisjSk hk1 hk2)
              (disj_of_range hpkDisjStk hk1 hk2)
              (disj_of_range hpkDisjOut hk1 hk2) p1 p2
          let s := (idxVal / 2 ^ j) ^^^ 1
          have hdivLt : idxVal / 2 ^ j < 2 ^ (p.a - j) := by
            rw [Nat.div_lt_iff_lt_mul (Nat.one_le_pow j 2 (by decide))]
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            exact hidxLtPow
          have hsLt : s < 2 ^ (p.a - j) := xor_one_lt_pow (by omega) hdivLt
          have hpowSplit : 2 ^ (p.a - j) * 2 ^ j = 2 ^ p.a := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hNodeIdxBound : (i * 2 ^ (p.a - j) + s + 1) * 2 ^ j ≤ 2 ^ 32 := by
            have h1 : i * 2 ^ (p.a - j) + s + 1 ≤ (i + 1) * 2 ^ (p.a - j) := by rw [Nat.succ_mul]; omega
            have h2 := Nat.mul_le_mul_right (2 ^ j) h1
            rw [Nat.mul_assoc, hpowSplit] at h2
            have h3 : (i + 1) * 2 ^ p.a ≤ p.k * 2 ^ p.a := Nat.mul_le_mul_right _ hi
            omega
          have hShlBound : i * 2 ^ (p.a - j) < 2 ^ 32 := by
            have h1 : i * 2 ^ (p.a - j) < (i * 2 ^ (p.a - j) + s + 1) * 2 ^ j :=
              Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow j 2 (by decide)))
            omega
          have hOutJEnd : treeBase + (j + 1) * p.n + p.n ≤ treeBase + (1 + p.a) * p.n := by
            have h1 : j + 2 ≤ 1 + p.a := by omega
            have h2 := Nat.mul_le_mul_right p.n h1
            have h3 : (j + 1) * p.n + p.n = (j + 2) * p.n := by rw [Nat.succ_mul (j + 1)]
            omega
          let outJ := treeBase + (j + 1) * p.n
          obtain ⟨mJ', hNodeCall, _, hfrJ', hrbNodeJ⟩ :=
            fnForsNode_verified H pid skSeedPtr pkSeedPtr layer tree kp j (i * 2 ^ (p.a - j) + s) outJ
              hpid (by omega) hNodeIdxBound hlayer32 hkp32 mJ skSeed pkSeed hconstJ
              hskLen hskJ hskBase (by rw [← hfsfJ.1]; exact hskSz) hsk32 hskDisjSk
              (by exact (hskDisjStk).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
              hpkLen hpkJ hpkBase (by rw [← hfsfJ.1]; exact hpkSz) hpk32 hpkDisjSk
              (by exact (hpkDisjStk).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
              (by simp only [outJ, treeBase]; omega) (by rw [← hfsfJ.1]; omega) (by omega)
          have hStepJ : Steps slhDsaModule { stack := [], locals := lsJ, mem := mJ }
              [.localGet 0, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6,
               .localGet 12, .localGet 10, .localGet 13, .i32Sub, .i32Shl,
               .localGet 14, .localGet 13, .i32ShrU, u32 1, .i32Xor, .i32Add,
               .localGet 13,
               .localGet 15, .localGet 13, u32 1, .i32Add, .localGet 9, .i32Mul, .i32Add,
               .call FN_FORS_NODE]
              .normal { stack := [], locals := lsJ, mem := mJ' }
              (innerTr j) := by
            apply step_localGet j0; apply step_localGet j2; apply step_localGet j3
            apply step_localGet j4; apply step_localGet j5; apply step_localGet j6
            apply step_localGet j12; apply step_localGet j10; apply step_localGet hlj
            apply step_i32Sub; rw [bv32_sub (by omega) (by omega)]
            apply step_i32Shl; rw [bv32_shl_nat hShlBound (by omega)]
            apply step_localGet j14; apply step_localGet hlj
            apply step_i32ShrU; rw [bv32_shr_nat (by omega) (by omega)]
            apply step_u32; apply step_i32Xor
            have hpowSubLe : 2 ^ (p.a - j) ≤ 2 ^ p.a := Nat.pow_le_pow_right (by decide) (by omega)
            rw [bv32_xor_one (by omega) (by omega)]
            apply step_i32Add; rw [bv32_add]
            apply step_localGet hlj
            apply step_localGet j15; apply step_localGet hlj; apply step_u32; apply step_i32Add; rw [bv32_add]
            apply step_localGet j9; apply step_i32Mul; rw [bv32_mul]
            apply step_i32Add; rw [bv32_add]
            exact hNodeCall [] lsJ
          -- Preserve all invariants across FN_FORS_NODE
          have hfsfJ' : ForsSignFrame mem mJ' sigOutPtr p.forsSigBytes := by
            refine ⟨hfsfJ.1.trans hfrJ'.1, fun k hk hidx hsk hstk ho p1 p3 => ?_⟩
            have p2 : k < mJ.size := by rw [← hfsfJ.1]; exact p1
            rw [hfsfJ.2 k hk hidx hsk hstk ho p1 p2]
            exact hfrJ'.2 k hk hsk (by exact (hstk).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
              (by exact (ho).elim (fun h => Or.inl (by simp only [outJ, treeBase]; omega)) (fun h => Or.inr (by simp only [outJ, treeBase]; omega))) p2 p3
          have hIdxJ' : ∀ t, t < p.k → memLoad32LE mJ' (ADDR_FORS_IDX + 4 * t) = .ok (BitVec.ofNat 32 indices[t]!) := by
            intro t ht
            rw [← hIdxJ t ht]
            apply memLoad32LE_congr hfrJ'.1
            intro k hk1 hk2 p1 p2
            exact hfrJ'.2 k (Or.inr (Or.inr (Or.inr (by simp [ADDR_HASH_OUT, ADDR_FORS_IDX] at hk1 ⊢; omega))))
              (Or.inl (by simp [ADDR_FORS_IDX, ADDR_FORS_SK] at hk2 ⊢; omega))
              (Or.inl (by simp [ADDR_FORS_IDX, ADDR_NODE_STACK] at hk2 ⊢; omega))
              (hsigDisjIdx.elim (fun h => Or.inr (by simp only [outJ, treeBase] at hOutJEnd htreeEndLe ⊢; omega))
                (fun h => Or.inl (by simp only [outJ, treeBase]; omega))) p1 p2
          have hTreesJ' : ∀ t, t < i → readBytes mJ' (sigOutPtr + t * ((1 + p.a) * p.n)) ((1 + p.a) * p.n) = treeSig t := by
            intro t ht
            rw [← hTreesJ t ht]
            apply readBytes_congr hfrJ'.1
            intro k hk1 hk2 p1 p2
            have hle : (t + 1) * ((1 + p.a) * p.n) ≤ i * (p.a + 1) * p.n := by
              have h1 : (t + 1) * ((1 + p.a) * p.n) ≤ i * ((1 + p.a) * p.n) := Nat.mul_le_mul_right ((1 + p.a) * p.n) ht
              have h2 : i * ((1 + p.a) * p.n) = i * (p.a + 1) * p.n := by rw [Nat.add_comm 1 p.a, Nat.mul_assoc]
              omega
            rw [Nat.succ_mul] at hle
            exact hfrJ'.2 k (Or.inr (Or.inr (Or.inr (by omega))))
              (hsigDisjSk.elim (fun h => Or.inl (by simp only [treeBase] at htreeEndLe; omega))
                (fun h => Or.inr (by omega)))
              (hsigDisjStk.elim (fun h => Or.inl (by simp only [treeBase] at htreeEndLe; omega))
                (fun h => Or.inr (by omega)))
              (Or.inl (by simp only [outJ, treeBase]; omega)) p1 p2
          have hSkJ' : readBytes mJ' treeBase p.n = Spec.forsSkGen p skSeed pkSeed adrs (i * 2 ^ p.a + idxVal) := by
            rw [← hSkJ]
            apply readBytes_congr hfrJ'.1
            intro k hk1 hk2 p1 p2
            exact hfrJ'.2 k (Or.inr (Or.inr (Or.inr (by simp only [treeBase] at hk1; omega))))
              (by exact (hsigDisjSk).elim (fun h => Or.inl (by simp only [treeBase] at hk2; omega)) (fun h => Or.inr (by simp only [treeBase] at hk1; omega)))
              (by exact (hsigDisjStk).elim (fun h => Or.inl (by simp only [treeBase] at hk2; omega)) (fun h => Or.inr (by simp only [treeBase] at hk1; omega)))
              (Or.inl (by simp only [outJ]; rw [Nat.succ_mul]; omega)) p1 p2
          have hAuthJ' : ∀ r, r < j + 1 → readBytes mJ' (treeBase + p.n + r * p.n) p.n = authNode r := by
            intro r hr
            by_cases hrj : r = j
            · subst hrj
              have haddr : treeBase + p.n + r * p.n = outJ := by simp only [outJ, Nat.succ_mul]; omega
              rw [haddr]; exact hrbNodeJ
            · have hrlt : r < j := by omega
              rw [← hAuthJ r hrlt]
              apply readBytes_congr hfrJ'.1
              intro k hk1 hk2 p1 p2
              have hle : (r + 1) * p.n ≤ j * p.n := Nat.mul_le_mul_right p.n hrlt
              rw [Nat.succ_mul] at hle
              have hOutJEnd' : treeBase + j * p.n + p.n ≤ treeBase + (1 + p.a) * p.n := by
                rw [Nat.succ_mul] at hOutJEnd; omega
              exact hfrJ'.2 k (Or.inr (Or.inr (Or.inr (by simp only [treeBase] at hk1; omega))))
                (hsigDisjSk.elim (fun h => Or.inl (by simp only [treeBase] at hk2 hOutJEnd' htreeEndLe; omega))
                  (fun h => Or.inr (by simp only [treeBase] at hk1; omega)))
                (hsigDisjStk.elim (fun h => Or.inl (by simp only [treeBase] at hk2 hOutJEnd' htreeEndLe; omega))
                  (fun h => Or.inr (by simp only [treeBase] at hk1; omega)))
                (Or.inl (by simp only [outJ]; rw [Nat.succ_mul]; omega)) p1 p2
          refine ⟨lsJ, mJ', hStepJ, hlsJSz, hlj, ?_⟩
          exact ⟨by simp [j0], by simp [j2],
                 by simp [j3], by simp [j4],
                 by simp [j5], by simp [j6],
                 by simp [j7], by simp [j9],
                 by simp [j10], by simp [j11],
                 by simp [j12], by simp [j14],
                 by simp [j15],
                 hfsfJ', hIdxJ', hTreesJ', hSkJ', hAuthJ'⟩
        · exact hlsASz
        · refine ⟨by simp [lsA, hl0], by simp [lsA, hl2],
                  by simp [lsA, hl3], by simp [lsA, hl4],
                  by simp [lsA, hl5], by simp [lsA, hl6],
                  by simp [lsA, hl7], by simp [lsA, hl9],
                  by simp [lsA, hl10], by simp [lsA, hl11],
                  by simp [lsA, hli],
                  by simp [lsA, hlsSz],
                  by simp [lsA, hlsSz],
                  hfsfA, hIdxA, hTreesA,
                  by simpa [Spec.forsSkGen, Spec.Adrs.setTypeAndClear, slhHashSpec, Spec.F, Spec.PRF, adrs] using hrbSk,
                  fun r hr => by omega⟩
      obtain ⟨lsB, mB, hInnerSteps, hlsBSz, _, hInvB⟩ := hInner
      rcases hInvB with ⟨b0, b2, b3, b4, b5, b6, b7, b9, b10, b11, b12, _, _, hfsfB, hIdxB, hTreesB, hSkB, hAuthB⟩
      have hTreeDone : readBytes mB (sigOutPtr + i * ((1 + p.a) * p.n)) ((1 + p.a) * p.n) = treeSig i := by
        have haddr : sigOutPtr + i * ((1 + p.a) * p.n) = treeBase := by simp only [treeBase, Nat.add_comm 1 p.a, Nat.mul_assoc]
        rw [haddr, show (1 + p.a) * p.n = p.n + p.a * p.n by rw [Nat.add_mul, Nat.one_mul], readBytes_append, hSkB]
        rw [readBytes_eq_of_blocks mB (treeBase + p.n) p.n authNode p.a hAuthB]
      refine ⟨lsB, mB, by simpa [List.append_assoc, outerTr, treeBase] using steps_append hPreA hInnerSteps,
              hlsBSz, b12, ?_⟩
      refine ⟨by simp [b0], by simp [b2],
              by simp [b3], by simp [b4],
              by simp [b5], by simp [b6],
              by simp [b7], by simp [b9],
              by simp [b10], by simp [b11],
              hfsfB, hIdxB, ?_⟩
      intro t ht
      by_cases hti : t = i
      · subst hti; exact hTreeDone
      · exact hTreesB t (by omega)
    · exact hlocs4Sz
    · refine ⟨by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, hlocs0Sz],
              by simp [locs4, locs3, locs2, locs1, hlocs0Sz],
              by simp [locs4, locs3, locs2, locs1, hlocs0Sz],
              hfsf1, hIdxMem, fun t ht => by omega⟩
  obtain ⟨locsF, memF, hOuterSteps, _, _, hOuterInv⟩ := hOuter
  rcases hOuterInv with ⟨_, _, _, _, _, _, _, _, _, _, hfsfF, _, hTreesF⟩
  have hconstF : SlhConstantsOK memF := hfsfF.preserve_const hconst (by simp [FULL_SCRATCH_BASE, ADDR_HASH_OUT] at hsigBase ⊢; omega)
  have hSpecOut : readBytes memF sigOutPtr p.forsSigBytes = Spec.forsSign p md skSeed pkSeed adrs := by
    have hmul : p.forsSigBytes = p.k * ((1 + p.a) * p.n) := by simp [Spec.Params.forsSigBytes, Nat.mul_assoc]
    rw [hmul, readBytes_eq_of_blocks memF sigOutPtr ((1 + p.a) * p.n) treeSig p.k hTreesF]
    rfl
  -- Assemble body steps
  have hBody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem } fnForsSign.body .normal
      { stack := [], locals := locsF, mem := memF }
      (forsSignTrace H pid mdPtr skSeedPtr pkSeedPtr sigOutPtr) := by
    have hs1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 8) .normal { stack := [], locals := locs1, mem := mem } [] :=
      steps_setParamBase (by simp [locs0, args]) (by omega)
    have hs2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
        (loadParam32 8 P_OFF_N ++ [.localSet 9]) .normal { stack := [], locals := locs2, mem := mem }
        [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4] :=
      step_loadParam32 (by simp [locs1, hlocs0Sz]) hpid (hconst.2.2 pid hpid).2.1 (by simp [locs1, hlocs0Sz])
    have hs3 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
        (loadParam32 8 P_OFF_A ++ [.localSet 10]) .normal { stack := [], locals := locs3, mem := mem }
        [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_A) 4] :=
      step_loadParam32 (by simp [locs2, locs1, hlocs0Sz]) hpid
        (hconst.2.2 pid hpid).2.2.2.2.2.1 (by simp [locs2, locs1, hlocs0Sz])
    have hs4 : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        (loadParam32 8 P_OFF_K ++ [.localSet 11]) .normal { stack := [], locals := locs4, mem := mem }
        [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_K) 4] :=
      step_loadParam32 (by simp [locs3, locs2, locs1, hlocs0Sz]) hpid
        (hconst.2.2 pid hpid).2.2.2.2.2.2.1 (by simp [locs3, locs2, locs1, hlocs0Sz])
    have hs5 : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
        [.localGet 1, .localGet 10, .localGet 11, u32 ADDR_FORS_IDX, .call FN_BASE2B]
        .normal { stack := [], locals := locs4, mem := m1 }
        (base2bTrace mdPtr p.a p.k ADDR_FORS_IDX) := by
      apply step_localGet (by simp [locs4, locs3, locs2, locs1, locs0, args]; rfl)
      apply step_localGet (by simp [locs4, locs3, locs2, locs1, hlocs0Sz]; rfl)
      apply step_localGet (by simp [locs4, locs3, locs2, locs1, hlocs0Sz]; rfl)
      apply step_u32
      exact hB2b [] locs4
    have hAll := steps_append0 hs1 (steps_append hs2 (steps_append hs3 (steps_append hs4 (steps_append hs5 hOuterSteps))))
    simpa [fnForsSign, forsSignTrace, outerTr, p, List.append_assoc] using hAll
  refine ⟨memF, fun stk locs => ?_, hconstF, hfsfF, hSpecOut⟩
  exact steps_call_void (fIdx := FN_FORS_SIGN) (fn := fnForsSign) (args := args)
    rfl rfl rfl rfl (Or.inl rfl) hBody

/-! ## 4. Proof of `FN_FORS_PK_FROM_SIG` (`fors_pk_from_sig`) -/

/-- `FN_FORS_PK_FROM_SIG` modifies only hash scratch, `ADDR_FORS_IDX` `[27392..27536)`,
    `ADDR_FORS_ROOTS` `[27648..28800)`, `[ADDR_CLIMB_PAIR .. ADDR_CLIMB_NODE + 32)`,
    and `[outPtr .. outPtr + n)`. Preserves constants `[0..4096)`, `[16384..16736)`,
    `[16940..20480)` (including `ADDR_SLH_R` and `ADDR_SLH_DIGEST`), and caller I/O. -/
def ForsPkFromSigFrame (m m' : Mem) (outPtr n : Nat) : Prop :=
  m.size = m'.size ∧
  ∀ k, OutsideHashScratch k →
    (k < ADDR_FORS_IDX ∨ ADDR_FORS_IDX + 144 ≤ k) →
    (k < ADDR_FORS_ROOTS ∨ ADDR_FORS_ROOTS + 1152 ≤ k) →
    (k < ADDR_CLIMB_PAIR ∨ ADDR_CLIMB_NODE + 32 ≤ k) →
    (k < outPtr ∨ outPtr + n ≤ k) →
    ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2

theorem ForsPkFromSigFrame.preserve_const {m m' : Mem} {outPtr n : Nat}
    (hc : SlhConstantsOK m) (hf : ForsPkFromSigFrame m m' outPtr n) (ho : FULL_SCRATCH_BASE ≤ outPtr) :
    SlhConstantsOK m' := by
  have hfr : MemEqOutside m m' FULL_SCRATCH_BASE m.size := by
    refine ⟨hf.1, fun k hk h1 h2 => ?_⟩
    rcases hk with hlt | hge
    · exact hf.2 k (Or.inl hlt)
        (Or.inl (by simp [FULL_SCRATCH_BASE, ADDR_FORS_IDX] at hlt ⊢; omega))
        (Or.inl (by simp [FULL_SCRATCH_BASE, ADDR_FORS_ROOTS] at hlt ⊢; omega))
        (Or.inl (by simp [FULL_SCRATCH_BASE, ADDR_CLIMB_PAIR] at hlt ⊢; omega))
        (Or.inl (by omega)) h1 h2
    · omega
  exact hc.preserve hfr (Nat.le_refl _)

/-- Universal constant-time leakage trace of `FN_FORS_PK_FROM_SIG`: completely independent of
    `sig`, `md`, `pkSeed`, `layer`, `tree`, `keypair`, and FORS indices. -/
def forsPkFromSigTrace (H : SlhHashContract) (pid sigPtr mdPtr pkSeedPtr outPtr : Nat) : List WasmLeak :=
  let p := paramOfId pid
  [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4,
   .load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_A) 4,
   .load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_K) 4] ++
  base2bTrace mdPtr p.a p.k ADDR_FORS_IDX ++
  wasmForTrace p.k (fun i =>
    let treeBase := sigPtr + i * (p.a + 1) * p.n
    [.load (ADDR_FORS_IDX + 4 * i) 4] ++
    H.trace pid 0 pkSeedPtr treeBase p.n ADDR_CLIMB_NODE ++
    climbTrace H pid ADDR_CLIMB_NODE (treeBase + p.n) p.a pkSeedPtr (ADDR_FORS_ROOTS + i * p.n)) ++
  H.trace pid 1 pkSeedPtr ADDR_FORS_ROOTS (p.k * p.n) outPtr

theorem fnForsPkFromSig_verified (H : SlhHashContract)
    (pid sigPtr mdPtr pkSeedPtr layer : Nat) (tree : BitVec 64) (kp outPtr : Nat)
    (hpid : pid < 12) (hlayer32 : layer < 2 ^ 32) (hkp32 : kp < 2 ^ 32)
    (mem : Mem) (sig md pkSeed : Spec.Bytes)
    (hconst : SlhConstantsOK mem)
    (hsigLen : sig.length = (paramOfId pid).forsSigBytes)
    (hsigBytes : readBytes mem sigPtr (paramOfId pid).forsSigBytes = sig)
    (hsigBase : ADDR_HASH_OUT + 64 ≤ sigPtr)
    (hsigSz : sigPtr + (paramOfId pid).forsSigBytes ≤ mem.size)
    (hsig32 : sigPtr + (paramOfId pid).forsSigBytes < 2 ^ 32)
    (hsigDisjIdx : sigPtr + (paramOfId pid).forsSigBytes ≤ ADDR_FORS_IDX ∨ ADDR_FORS_IDX + 144 ≤ sigPtr)
    (hsigDisjRoots : sigPtr + (paramOfId pid).forsSigBytes ≤ ADDR_FORS_ROOTS ∨ ADDR_FORS_ROOTS + 1152 ≤ sigPtr)
    (hsigDisjClimb : sigPtr + (paramOfId pid).forsSigBytes ≤ ADDR_CLIMB_PAIR ∨ ADDR_CLIMB_NODE + 32 ≤ sigPtr)
    (hmdLen : md.length = (paramOfId pid).mdBytes)
    (hmdBytes : readBytes mem mdPtr (paramOfId pid).mdBytes = md)
    (hmdSz : mdPtr + (paramOfId pid).mdBytes ≤ mem.size)
    (hmd32 : mdPtr + (paramOfId pid).mdBytes < 2 ^ 32)
    (hmdDisjIdx : mdPtr + (paramOfId pid).mdBytes ≤ ADDR_FORS_IDX ∨ ADDR_FORS_IDX + 144 ≤ mdPtr)
    (hpkLen : pkSeed.length = (paramOfId pid).n)
    (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed)
    (hpkBase : ADDR_HASH_OUT + 64 ≤ pkSeedPtr)
    (hpkSz : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hpkDisjIdx : pkSeedPtr + (paramOfId pid).n ≤ ADDR_FORS_IDX ∨ ADDR_FORS_IDX + 144 ≤ pkSeedPtr)
    (hpkDisjRoots : pkSeedPtr + (paramOfId pid).n ≤ ADDR_FORS_ROOTS ∨ ADDR_FORS_ROOTS + 1152 ≤ pkSeedPtr)
    (hpkDisjClimb : pkSeedPtr + (paramOfId pid).n ≤ ADDR_CLIMB_PAIR ∨ ADDR_CLIMB_NODE + 32 ≤ pkSeedPtr)
    (houtBase : ADDR_HASH_OUT + 64 ≤ outPtr)
    (houtSz : outPtr + (paramOfId pid).n ≤ mem.size)
    (hout32 : outPtr + (paramOfId pid).n < 2 ^ 32) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 kp) ::
                   .i64 tree :: .i32 (BitVec.ofNat 32 layer) ::
                   .i32 (BitVec.ofNat 32 pkSeedPtr) :: .i32 (BitVec.ofNat 32 mdPtr) ::
                   .i32 (BitVec.ofNat 32 sigPtr) :: .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_FORS_PK_FROM_SIG] .normal
        { stack := stk, locals := locs, mem := mem' }
        (forsPkFromSigTrace H pid sigPtr mdPtr pkSeedPtr outPtr)) ∧
      SlhConstantsOK mem' ∧
      ForsPkFromSigFrame mem mem' outPtr (paramOfId pid).n ∧
      readBytes mem' outPtr (paramOfId pid).n =
        Spec.forsPkFromSig (paramOfId pid) sig md pkSeed
          { layer := layer, tree := tree.toNat, typ := Spec.FORS_TREE, keypair := kp, word2 := 0, word3 := 0 } := by
  let _ := hsigLen
  let p := paramOfId pid
  have hp_eq : paramOfId pid = p := rfl
  simp only [hp_eq] at *
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpa_eq : (paramOfId pid).a = p.a := rfl
  have hpk_eq : (paramOfId pid).k = p.k := rfl
  have hpmd_eq : (paramOfId pid).mdBytes = p.mdBytes := rfl
  have hpfs_eq : (paramOfId pid).forsSigBytes = p.forsSigBytes := rfl
  have hv : p.Valid := paramOfId_valid hpid
  have hpBounds :
      16 ≤ p.n ∧ p.n ≤ 32 ∧ 1 ≤ p.a ∧ p.a ≤ 14 ∧ 1 ≤ p.k ∧ p.k ≤ 35 ∧
      p.mdBytes = (p.k * p.a + 7) / 8 ∧ p.forsSigBytes = p.k * (1 + p.a) * p.n ∧
      p.mdBytes ≤ 64 ∧ p.forsSigBytes ≤ 16800 ∧ p.k * p.n ≤ 1152 ∧
      p.k * 2 ^ p.a ≤ 573440 := paramOfId_fors_bounds hpid
  rcases hpBounds with ⟨hn16, hn32, ha1, ha14, hk1, hk35, hmdDef, hfsDef, _, _, hkn1152, hkpow⟩
  let adrs : Spec.Adrs := { layer := layer, tree := tree.toNat, typ := Spec.FORS_TREE, keypair := kp, word2 := 0, word3 := 0 }
  let indices := Spec.base2b md p.a p.k
  have hmemIO : IO_END ≤ mem.size := hconst.2.1
  -- Step 1: FN_BASE2B(mdPtr, a, k, ADDR_FORS_IDX)
  obtain ⟨m1, hB2b, hsz1, hfr1, hIdxMemRaw⟩ :=
    fnBase2b_verified mdPtr p.a p.k ADDR_FORS_IDX mem md
      (by omega) (by omega) (by omega)
      (by rw [hmdLen, hmdDef]; exact Nat.le_refl _)
      (by rw [hmdLen]; exact hmdBytes)
      (by rw [hmdLen]; exact hmdSz)
      (by rw [hmdLen]; exact hmd32)
      (by simp [ADDR_FORS_IDX, IO_END] at hmemIO ⊢; omega)
      (by simp [ADDR_FORS_IDX]; omega)
      (by rw [hmdLen]; exact (hmdDisjIdx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have hIdxMem : ∀ t, t < p.k → memLoad32LE m1 (ADDR_FORS_IDX + 4 * t) = .ok (BitVec.ofNat 32 indices[t]!) := by
    intro t ht
    have h1 := hIdxMemRaw t ht
    have hlt : t < indices.length := by rw [base2b_len]; exact ht
    simpa [indices, getElem!_pos indices t hlt] using h1
  have hfpf1 : ForsPkFromSigFrame mem m1 ADDR_FORS_ROOTS 0 := by
    refine ⟨hsz1.symm, fun k _ hidx _ _ _ p1 p2 => ?_⟩
    exact hfr1.2 k (by exact (hidx).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) p1 p2
  -- Locals setup
  let args : List Val :=
    [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 sigPtr),
     .i32 (BitVec.ofNat 32 mdPtr), .i32 (BitVec.ofNat 32 pkSeedPtr),
     .i32 (BitVec.ofNat 32 layer), .i64 tree,
     .i32 (BitVec.ofNat 32 kp), .i32 (BitVec.ofNat 32 outPtr)]
  let locs0 : Array Val := (args ++ fnForsPkFromSig.locals.map defaultVal).toArray
  have hlocs0Sz : locs0.size = 16 := rfl
  let locs1 := locs0.set! 8 (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))
  let locs2 := locs1.set! 9 (.i32 (BitVec.ofNat 32 p.n))
  let locs3 := locs2.set! 10 (.i32 (BitVec.ofNat 32 p.a))
  let locs4 := locs3.set! 11 (.i32 (BitVec.ofNat 32 p.k))
  have hlocs4Sz : locs4.size = 16 := by simp [locs4, locs3, locs2, locs1, hlocs0Sz]
  -- Root spec for tree i
  let treeRoot : Nat → Spec.Bytes := fun i =>
    let idx := indices[i]!
    let leaf := i * 2 ^ p.a + idx
    let sk := Spec.block p sig (i * (p.a + 1))
    let auth := (sig.drop ((i * (p.a + 1) + 1) * p.n)).take (p.a * p.n)
    let node := Spec.F p pkSeed { adrs with word2 := 0, word3 := leaf } sk
    Spec.climb p node idx leaf auth p.a pkSeed adrs
  -- Loop over i = 0 .. p.k - 1
  let LoopInv : Nat → Array Val → Mem → Prop := fun i ls m =>
    ls[0]? = some (.i32 (BitVec.ofNat 32 pid)) ∧
    ls[1]? = some (.i32 (BitVec.ofNat 32 sigPtr)) ∧
    ls[3]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) ∧
    ls[4]? = some (.i32 (BitVec.ofNat 32 layer)) ∧
    ls[5]? = some (.i64 tree) ∧
    ls[6]? = some (.i32 (BitVec.ofNat 32 kp)) ∧
    ls[7]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
    ls[9]? = some (.i32 (BitVec.ofNat 32 p.n)) ∧
    ls[10]? = some (.i32 (BitVec.ofNat 32 p.a)) ∧
    ls[11]? = some (.i32 (BitVec.ofNat 32 p.k)) ∧
    ForsPkFromSigFrame mem m ADDR_FORS_ROOTS 0 ∧
    (∀ t, t < p.k → memLoad32LE m (ADDR_FORS_IDX + 4 * t) = .ok (BitVec.ofNat 32 indices[t]!)) ∧
    (∀ t, t < i → readBytes m (ADDR_FORS_ROOTS + t * p.n) p.n = treeRoot t)
  let loopTr : Nat → List WasmLeak := fun i =>
    let treeBase := sigPtr + i * (p.a + 1) * p.n
    [.load (ADDR_FORS_IDX + 4 * i) 4] ++
    H.trace pid 0 pkSeedPtr treeBase p.n ADDR_CLIMB_NODE ++
    climbTrace H pid ADDR_CLIMB_NODE (treeBase + p.n) p.a pkSeedPtr (ADDR_FORS_ROOTS + i * p.n)
  have hLoop : ∃ locsF memF,
      Steps slhDsaModule { stack := [], locals := locs4, mem := m1 }
        (wasmFor 12 [.localGet 11]
          [u32 ADDR_FORS_IDX, .localGet 12, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet 13,
           .localGet 12, .localGet 10, .i32Shl, .localGet 13, .i32Add, .localSet 14,
           .localGet 1, .localGet 12, .localGet 10, u32 1, .i32Add, .i32Mul, .localGet 9, .i32Mul, .i32Add, .localSet 15,
           .localGet 0, u32 0, .localGet 3, .localGet 4, .localGet 5, u32 Spec.FORS_TREE, .localGet 6,
           u32 0, .localGet 14, .localGet 15, .localGet 9, u32 ADDR_CLIMB_NODE, .call FN_SLH_HASH,
           .localGet 0, u32 ADDR_CLIMB_NODE, .localGet 13, .localGet 14,
           .localGet 15, .localGet 9, .i32Add, .localGet 10,
           .localGet 3, .localGet 4, .localGet 5, u32 Spec.FORS_TREE, .localGet 6,
           u32 ADDR_FORS_ROOTS, .localGet 12, .localGet 9, .i32Mul, .i32Add,
           .call FN_CLIMB])
        .normal { stack := [], locals := locsF, mem := memF }
        (wasmForTrace p.k loopTr) ∧
      locsF.size = 16 ∧
      locsF[12]? = some (.i32 (BitVec.ofNat 32 p.k)) ∧
      LoopInv p.k locsF memF := by
    apply steps_wasmFor_explicit (n := p.k) (nLocals := 16) (by omega) (by decide) loopTr LoopInv
    · intro k _ ls m hinv _
      exact step_localGet hinv.2.2.2.2.2.2.2.2.2.1 (steps_nil _ _)
    · intro i hi ls m hinv hlsSz hli
      rcases hinv with ⟨hl0, hl1, hl3, hl4, hl5, hl6, hl7, hl9, hl10, hl11, hfpfM, hIdxM, hRootsM⟩
      have hconstM : SlhConstantsOK m := hfpfM.preserve_const hconst (by simp [FULL_SCRATCH_BASE, ADDR_FORS_ROOTS])
      have hsigM : readBytes m sigPtr p.forsSigBytes = sig := by
        rw [← hsigBytes]
        apply readBytes_congr hfpfM.1
        intro k hk1 hk2 p1 p2
        exact hfpfM.2 k (Or.inr (Or.inr (Or.inr (by omega))))
          (disj_of_range hsigDisjIdx hk1 hk2)
          (disj_of_range hsigDisjRoots hk1 hk2)
          (disj_of_range hsigDisjClimb hk1 hk2)
          (by omega) p1 p2
      have hpkM : readBytes m pkSeedPtr p.n = pkSeed := by
        rw [← hpkBytes]
        apply readBytes_congr hfpfM.1
        intro k hk1 hk2 p1 p2
        exact hfpfM.2 k (Or.inr (Or.inr (Or.inr (by omega))))
          (disj_of_range hpkDisjIdx hk1 hk2)
          (disj_of_range hpkDisjRoots hk1 hk2)
          (disj_of_range hpkDisjClimb hk1 hk2)
          (by omega) p1 p2
      let idxVal := indices[i]!
      have hidxLtPow : idxVal < 2 ^ p.a := base2b_getElem!_lt md p.a p.k i hi
      let leaf := i * 2 ^ p.a + idxVal
      have hLeaf32 : leaf < 2 ^ 32 := by
        have h1 : leaf < (i + 1) * 2 ^ p.a := by simp only [leaf]; rw [Nat.succ_mul]; omega
        have h2 : (i + 1) * 2 ^ p.a ≤ p.k * 2 ^ p.a := Nat.mul_le_mul_right _ hi
        omega
      let treeBase := sigPtr + i * (p.a + 1) * p.n
      have hnLeBlock : p.n ≤ (1 + p.a) * p.n := by rw [Nat.add_mul, Nat.one_mul]; omega
      have htreeEndLe : treeBase + (1 + p.a) * p.n ≤ sigPtr + p.forsSigBytes := by
        have h1 : (i + 1) * (1 + p.a) * p.n ≤ p.k * (1 + p.a) * p.n :=
          Nat.mul_le_mul_right p.n (Nat.mul_le_mul_right _ hi)
        have h2 : i * (p.a + 1) * p.n + (1 + p.a) * p.n = (i + 1) * (1 + p.a) * p.n := by
          rw [Nat.add_comm p.a 1, ← Nat.add_mul, Nat.succ_mul]
        simp only [treeBase, hfsDef]; omega
      let skBlk := Spec.block p sig (i * (p.a + 1))
      have hSkBlkBytes : readBytes m treeBase p.n = skBlk := by
        simp only [skBlk]
        rw [← hsigM]
        have h1 : (i * (p.a + 1) + 1) * p.n ≤ p.forsSigBytes := by
          have hle : i * (p.a + 1) + 1 ≤ p.k * (1 + p.a) := by
            have h' : (i + 1) * (1 + p.a) ≤ p.k * (1 + p.a) := Nat.mul_le_mul_right (1 + p.a) hi
            have h'' : i * (p.a + 1) + 1 ≤ (i + 1) * (1 + p.a) := by
              have : i * (p.a + 1) = i * (1 + p.a) := by rw [Nat.add_comm]
              rw [this, Nat.succ_mul]; omega
            omega
          simpa [hfsDef] using Nat.mul_le_mul_right p.n hle
        exact (readBytes_block p m sigPtr p.forsSigBytes (i * (p.a + 1)) h1).symm
      have hSkBlkLen : skBlk.length = p.n := by rw [← hSkBlkBytes, readBytes_len]
      -- Step A: FN_SLH_HASH(treeBase, n) -> ADDR_CLIMB_NODE
      have hClimbFit : ADDR_CLIMB_NODE + p.n ≤ m.size := by
        rw [← hfpfM.1]; simp [ADDR_CLIMB_NODE, IO_END] at hmemIO ⊢; omega
      obtain ⟨mA, hHashLeaf, hfrA, hrbNode⟩ :=
        H.verified pid 0 pkSeedPtr layer tree Spec.FORS_TREE kp 0 leaf treeBase p.n ADDR_CLIMB_NODE
          m pkSeed skBlk
          hpid (Or.inl rfl) hconstM
          hpkBase (by rw [← hfpfM.1]; exact hpkSz) hpk32
          (by simp only [treeBase]; omega) (by rw [← hfpfM.1]; omega) (by omega) (by omega)
          (by simp [ADDR_HASH_OUT, ADDR_CLIMB_NODE]) hClimbFit (by simp [ADDR_CLIMB_NODE]; omega)
          hlayer32 (by decide) hkp32 (by decide) hLeaf32
          hpkLen hpkM
          hSkBlkLen hSkBlkBytes
      have hconstA : SlhConstantsOK mA := hfrA.preserve_const hconstM
      -- Step B: FN_CLIMB(ADDR_CLIMB_NODE, idxVal, leaf, treeBase + n, a, ..., ADDR_FORS_ROOTS + i*n)
      let nodeVal := slhHashSpec p 0 pkSeed layer tree.toNat Spec.FORS_TREE kp 0 leaf skBlk
      let authSlice := (sig.drop ((i * (p.a + 1) + 1) * p.n)).take (p.a * p.n)
      have hAuthBytes : readBytes mA (treeBase + p.n) (p.a * p.n) = authSlice := by
        have hsigA : readBytes mA sigPtr p.forsSigBytes = sig := by
          rw [← hsigM]
          apply readBytes_congr hfrA.1
          intro k hk1 hk2 p1 p2
          exact hashFrame_of_outside hfrA (Or.inr (Or.inr (Or.inr (by omega))))
            (hsigDisjClimb.elim (fun h => Or.inl (by simp [ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE] at h ⊢; omega))
              (fun h => Or.inr (by simp [ADDR_CLIMB_NODE] at h ⊢; omega))) p1 p2
        simp only [authSlice]
        rw [← hsigA]
        have haddr : treeBase + p.n = sigPtr + (i * (p.a + 1) + 1) * p.n := by
          simp only [treeBase, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        have hfit : (i * (p.a + 1) + 1) * p.n + p.a * p.n ≤ p.forsSigBytes := by
          have : (i * (p.a + 1) + 1) * p.n + p.a * p.n = i * (p.a + 1) * p.n + (1 + p.a) * p.n := by
            simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          simp only [treeBase] at htreeEndLe; omega
        rw [haddr, ← readBytes_drop_take mA sigPtr p.forsSigBytes ((i * (p.a + 1) + 1) * p.n) (p.a * p.n) hfit]
      have hAuthLen : authSlice.length = p.a * p.n := by rw [← hAuthBytes, readBytes_len]
      have hpkA : readBytes mA pkSeedPtr p.n = pkSeed := by
        rw [← hpkM]
        apply readBytes_congr hfrA.1
        intro k hk1 hk2 p1 p2
        exact hashFrame_of_outside hfrA (Or.inr (Or.inr (Or.inr (by omega))))
          (hpkDisjClimb.elim (fun h => Or.inl (by simp [ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE] at h ⊢; omega))
            (fun h => Or.inr (by simp [ADDR_CLIMB_NODE] at h ⊢; omega))) p1 p2
      have hleafMod : leaf % 2 ^ p.a = idxVal % 2 ^ p.a := by
        simp only [leaf, Nat.mul_add_mod_self_right]
      have hRootFit : ADDR_FORS_ROOTS + i * p.n + p.n ≤ mA.size := by
        have h1 : (i + 1) * p.n ≤ p.k * p.n := Nat.mul_le_mul_right p.n hi
        rw [Nat.succ_mul] at h1
        rw [← hfrA.1, ← hfpfM.1]; simp [ADDR_FORS_ROOTS, IO_END] at hmemIO ⊢; omega
      obtain ⟨mB, hClimbCall, _, hcfB, hrbRoot⟩ :=
        fnClimb_verified H pid ADDR_CLIMB_NODE idxVal leaf (treeBase + p.n) p.a pkSeedPtr
          layer tree Spec.FORS_TREE kp (ADDR_FORS_ROOTS + i * p.n)
          hpid (by omega) (by omega) hLeaf32 hleafMod hlayer32 (by decide) hkp32
          mA nodeVal authSlice pkSeed hconstA
          (slhHashSpec_len hv) hrbNode (by rw [← hfrA.1]; exact hClimbFit) (by simp [ADDR_CLIMB_NODE]; omega)
          hAuthLen hAuthBytes (by simp only [treeBase]; omega)
          (by rw [← hfrA.1, ← hfpfM.1, hpn_eq]; have htb : treeBase + p.n + p.a * p.n = treeBase + (1 + p.a) * p.n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
              omega)
          (by rw [hpn_eq]; have htb : treeBase + p.n + p.a * p.n = treeBase + (1 + p.a) * p.n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
              omega)
          (by rw [hpn_eq]; rcases hsigDisjClimb with h | h
              · left; have htb : treeBase + p.n + p.a * p.n = treeBase + (1 + p.a) * p.n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
                simp only [treeBase] at htreeEndLe htb ⊢; omega
              · right; simp only [treeBase]; omega)
          hpkLen hpkA hpkBase (by rw [← hfrA.1, ← hfpfM.1]; exact hpkSz) hpk32 hpkDisjClimb
          (by simp [FULL_SCRATCH_BASE, ADDR_FORS_ROOTS]; omega) hRootFit
          (by have hrootLe : (i + 1) * p.n ≤ p.k * p.n := Nat.mul_le_mul_right p.n hi
              rw [Nat.succ_mul] at hrootLe; simp [ADDR_FORS_ROOTS]; omega)
      -- Execute body
      let ls' := ((ls.set! 13 (.i32 (BitVec.ofNat 32 idxVal))).set! 14 (.i32 (BitVec.ofNat 32 leaf))).set! 15 (.i32 (BitVec.ofNat 32 treeBase))
      have hls'Sz : ls'.size = 16 := by simp [ls', hlsSz]
      have hStep1 : Steps slhDsaModule { stack := [], locals := ls, mem := m }
          [u32 ADDR_FORS_IDX, .localGet 12, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet 13,
           .localGet 12, .localGet 10, .i32Shl, .localGet 13, .i32Add, .localSet 14,
           .localGet 1, .localGet 12, .localGet 10, u32 1, .i32Add, .i32Mul, .localGet 9, .i32Mul, .i32Add, .localSet 15,
           .localGet 0, u32 0, .localGet 3, .localGet 4, .localGet 5, u32 Spec.FORS_TREE, .localGet 6,
           u32 0, .localGet 14, .localGet 15, .localGet 9, u32 ADDR_CLIMB_NODE, .call FN_SLH_HASH]
          .normal { stack := [], locals := ls', mem := mA }
          ([.load (ADDR_FORS_IDX + 4 * i) 4] ++ H.trace pid 0 pkSeedPtr treeBase p.n ADDR_CLIMB_NODE) := by
        apply step_u32; apply step_localGet hli; apply step_u32; apply step_i32Mul; rw [bv32_mul]
        apply step_i32Add; rw [bv32_add, show i * 4 = 4 * i by omega]
        apply step_i32Load0 (by simp [ADDR_FORS_IDX]; omega) (hIdxM i hi)
        apply step_localSet (by omega)
        apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact hli)
        apply step_localGet (by rw [getElem?_set!_ne (by decide)]; exact hl10)
        apply step_i32Shl; rw [bv32_shl_nat (by simp only [leaf] at hLeaf32; omega) (by omega)]
        apply step_localGet (by rw [getElem?_set!_eq (by omega)])
        apply step_i32Add; rw [bv32_add]
        apply step_localSet (by simp [hlsSz])
        apply step_localGet (by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl1)
        apply step_localGet (by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hli)
        apply step_localGet (by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl10)
        apply step_u32; apply step_i32Add; rw [bv32_add]
        apply step_i32Mul; rw [bv32_mul]
        apply step_localGet (by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl9)
        apply step_i32Mul; rw [bv32_mul]
        apply step_i32Add; rw [bv32_add]
        apply step_localSet (by simp [hlsSz])
        apply step_localGet (by simp [hl0]; rfl)
        apply step_u32
        apply step_localGet (by simp [hl3]; rfl)
        apply step_localGet (by simp [hl4]; rfl)
        apply step_localGet (by simp [hl5]; rfl)
        apply step_u32
        apply step_localGet (by simp [hl6]; rfl)
        apply step_u32
        apply step_localGet (by rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [hlsSz])])
        apply step_localGet (by rw [getElem?_set!_eq (by simp [hlsSz])])
        apply step_localGet (by simp [hl9]; rfl)
        apply step_u32
        exact hHashLeaf [] ls'
      have hStep2 : Steps slhDsaModule { stack := [], locals := ls', mem := mA }
          [.localGet 0, u32 ADDR_CLIMB_NODE, .localGet 13, .localGet 14,
           .localGet 15, .localGet 9, .i32Add, .localGet 10,
           .localGet 3, .localGet 4, .localGet 5, u32 Spec.FORS_TREE, .localGet 6,
           u32 ADDR_FORS_ROOTS, .localGet 12, .localGet 9, .i32Mul, .i32Add,
           .call FN_CLIMB]
          .normal { stack := [], locals := ls', mem := mB }
          (climbTrace H pid ADDR_CLIMB_NODE (treeBase + p.n) p.a pkSeedPtr (ADDR_FORS_ROOTS + i * p.n)) := by
        apply step_localGet (by simp [ls', hl0]; rfl)
        apply step_u32
        apply step_localGet (by simp [ls', hlsSz]; rfl)
        apply step_localGet (by simp [ls', hlsSz]; rfl)
        apply step_localGet (by simp [ls', hlsSz]; rfl)
        apply step_localGet (by simp [ls', hl9]; rfl)
        apply step_i32Add; rw [bv32_add]
        apply step_localGet (by simp [ls', hl10]; rfl)
        apply step_localGet (by simp [ls', hl3]; rfl)
        apply step_localGet (by simp [ls', hl4]; rfl)
        apply step_localGet (by simp [ls', hl5]; rfl)
        apply step_u32
        apply step_localGet (by simp [ls', hl6]; rfl)
        apply step_u32
        apply step_localGet (by simp [ls', hli]; rfl)
        apply step_localGet (by simp [ls', hl9]; rfl)
        apply step_i32Mul; rw [bv32_mul]
        apply step_i32Add; rw [bv32_add]
        exact hClimbCall [] ls'
      -- Frame & invariant maintenance
      have hfpfB : ForsPkFromSigFrame mem mB ADDR_FORS_ROOTS 0 := by
        refine ⟨hfpfM.1.trans (hfrA.1.trans hcfB.1), fun k hk hidx hroots hclimb ho p1 p4 => ?_⟩
        have p2 : k < m.size := by rw [← hfpfM.1]; exact p1
        have p3 : k < mA.size := by rw [← hfrA.1]; exact p2
        rw [hfpfM.2 k hk hidx hroots hclimb ho p1 p2]
        rw [hashFrame_of_outside hfrA hk (hclimb.elim (fun h => Or.inl (by simp [ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE] at h ⊢; omega)) (fun h => Or.inr (by simp [ADDR_CLIMB_NODE] at h ⊢; omega))) p2 p3]
        have h1 : (i + 1) * p.n ≤ 1152 := by
          have : (i + 1) * p.n ≤ p.k * p.n := Nat.mul_le_mul_right p.n hi; omega
        rw [Nat.succ_mul] at h1
        exact hcfB.2 k hk hclimb (by exact (hroots).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) p3 p4
      have hIdxB : ∀ t, t < p.k → memLoad32LE mB (ADDR_FORS_IDX + 4 * t) = .ok (BitVec.ofNat 32 indices[t]!) := by
        intro t ht
        rw [← hIdxM t ht]
        apply memLoad32LE_congr (hfrA.1.trans hcfB.1)
        intro k hk1 hk2 p1 p3
        have p2 : k < mA.size := by rw [← hfrA.1]; exact p1
        rw [hashFrame_of_outside hfrA (Or.inr (Or.inr (Or.inr (by simp [ADDR_HASH_OUT, ADDR_FORS_IDX] at hk1 ⊢; omega))))
              (Or.inl (by simp [ADDR_FORS_IDX, ADDR_CLIMB_NODE] at hk2 ⊢; omega)) p1 p2]
        exact hcfB.2 k (Or.inr (Or.inr (Or.inr (by simp [ADDR_HASH_OUT, ADDR_FORS_IDX] at hk1 ⊢; omega))))
          (Or.inl (by simp [ADDR_FORS_IDX, ADDR_CLIMB_PAIR] at hk2 ⊢; omega))
          (Or.inl (by simp [ADDR_FORS_IDX, ADDR_FORS_ROOTS] at hk2 ⊢; omega)) p2 p3
      have hRootsB : ∀ t, t < i + 1 → readBytes mB (ADDR_FORS_ROOTS + t * p.n) p.n = treeRoot t := by
        intro t ht
        by_cases hti : t = i
        · subst hti
          simpa [treeRoot, nodeVal, skBlk, authSlice, idxVal, leaf, adrs, slhHashSpec, p] using hrbRoot
        · have htlt : t < i := by omega
          rw [← hRootsM t htlt]
          apply readBytes_congr (hfrA.1.trans hcfB.1)
          intro k hk1 hk2 p1 p3
          have p2 : k < mA.size := by rw [← hfrA.1]; exact p1
          have hle : (t + 1) * p.n ≤ i * p.n := Nat.mul_le_mul_right p.n htlt
          have h1152 : i * p.n ≤ 1152 := Nat.le_trans (Nat.mul_le_mul_right p.n (Nat.le_of_lt hi)) hkn1152
          rw [hashFrame_of_outside hfrA (Or.inr (Or.inr (Or.inr (by simp [ADDR_HASH_OUT, ADDR_FORS_ROOTS] at hk1 ⊢; omega))))
                (Or.inl (by rw [Nat.succ_mul] at hle; simp [ADDR_FORS_ROOTS, ADDR_CLIMB_NODE] at hk2 ⊢; omega)) p1 p2]
          exact hcfB.2 k (Or.inr (Or.inr (Or.inr (by simp [ADDR_HASH_OUT, ADDR_FORS_ROOTS] at hk1 ⊢; omega))))
            (Or.inl (by rw [Nat.succ_mul] at hle; simp [ADDR_FORS_ROOTS, ADDR_CLIMB_PAIR] at hk2 ⊢; omega))
            (Or.inl (by rw [Nat.succ_mul] at hle; omega)) p2 p3
      refine ⟨ls', mB, by simpa [List.append_assoc, loopTr, treeBase] using steps_append hStep1 hStep2,
              hls'Sz, by simp [ls', hli], ?_⟩
      exact ⟨by simp [ls', hl0], by simp [ls', hl1],
             by simp [ls', hl3], by simp [ls', hl4],
             by simp [ls', hl5], by simp [ls', hl6],
             by simp [ls', hl7], by simp [ls', hl9],
             by simp [ls', hl10], by simp [ls', hl11],
             hfpfB, hIdxB, hRootsB⟩
    · exact hlocs4Sz
    · refine ⟨by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, locs0, args],
              by simp [locs4, locs3, locs2, locs1, hlocs0Sz],
              by simp [locs4, locs3, locs2, locs1, hlocs0Sz],
              by simp [locs4, locs3, locs2, locs1, hlocs0Sz],
              hfpf1, hIdxMem, fun t ht => by omega⟩
  obtain ⟨locsF, memF, hLoopSteps, _, _, hLoopInv⟩ := hLoop
  rcases hLoopInv with ⟨fl0, _, fl3, fl4, fl5, fl6, fl7, fl9, _, fl11, hfpfF, _, hRootsF⟩
  have hconstF : SlhConstantsOK memF := hfpfF.preserve_const hconst (by simp [FULL_SCRATCH_BASE, ADDR_FORS_ROOTS])
  have hpkF : readBytes memF pkSeedPtr p.n = pkSeed := by
    rw [← hpkBytes]
    apply readBytes_congr hfpfF.1
    intro k hk1 hk2 p1 p2
    exact hfpfF.2 k (Or.inr (Or.inr (Or.inr (by omega))))
      (disj_of_range hpkDisjIdx hk1 hk2)
      (disj_of_range hpkDisjRoots hk1 hk2)
      (disj_of_range hpkDisjClimb hk1 hk2)
      (by omega) p1 p2
  let roots := (List.range p.k).flatMap treeRoot
  have hRootsBytes : readBytes memF ADDR_FORS_ROOTS (p.k * p.n) = roots :=
    readBytes_eq_of_blocks memF ADDR_FORS_ROOTS p.n treeRoot p.k hRootsF
  have hRootsLen : roots.length = p.k * p.n := by rw [← hRootsBytes, readBytes_len]
  -- Final hash: T(FORS_ROOTS, roots) -> outPtr
  obtain ⟨mem', hHashFinal, hfrFinal, hrbOut⟩ :=
    H.verified pid 1 pkSeedPtr layer tree Spec.FORS_ROOTS kp 0 0 ADDR_FORS_ROOTS (p.k * p.n) outPtr
      memF pkSeed roots
      hpid (Or.inr rfl) hconstF
      hpkBase (by rw [← hfpfF.1]; exact hpkSz) hpk32
      (by simp [ADDR_HASH_OUT, ADDR_FORS_ROOTS])
      (by rw [← hfpfF.1]; simp [ADDR_FORS_ROOTS, IO_END] at hmemIO ⊢; omega)
      (by simp [ADDR_FORS_ROOTS]; omega) (by omega)
      houtBase (by rw [← hfpfF.1]; exact houtSz) hout32
      hlayer32 (by decide) hkp32 (by decide) (by decide)
      hpkLen hpkF
      hRootsLen hRootsBytes
  have hconst' : SlhConstantsOK mem' := hfrFinal.preserve_const hconstF
  have hfpfFinal : ForsPkFromSigFrame mem mem' outPtr p.n := by
    refine ⟨hfpfF.1.trans hfrFinal.1, fun k hk hidx hroots hclimb ho p1 p3 => ?_⟩
    have p2 : k < memF.size := by rw [← hfpfF.1]; exact p1
    rw [hfpfF.2 k hk hidx hroots hclimb (by rw [Nat.add_zero]; exact Nat.lt_or_ge k ADDR_FORS_ROOTS) p1 p2]
    exact hashFrame_of_outside hfrFinal hk ho p2 p3
  -- Assemble body steps
  have hBody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem } fnForsPkFromSig.body .normal
      { stack := [], locals := locsF, mem := mem' }
      (forsPkFromSigTrace H pid sigPtr mdPtr pkSeedPtr outPtr) := by
    have hs1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 8) .normal { stack := [], locals := locs1, mem := mem } [] :=
      steps_setParamBase (by simp [locs0, args]) (by omega)
    have hs2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
        (loadParam32 8 P_OFF_N ++ [.localSet 9]) .normal { stack := [], locals := locs2, mem := mem }
        [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4] :=
      step_loadParam32 (by simp [locs1, hlocs0Sz]) hpid (hconst.2.2 pid hpid).2.1 (by simp [locs1, hlocs0Sz])
    have hs3 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
        (loadParam32 8 P_OFF_A ++ [.localSet 10]) .normal { stack := [], locals := locs3, mem := mem }
        [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_A) 4] :=
      step_loadParam32 (by simp [locs2, locs1, hlocs0Sz]) hpid
        (hconst.2.2 pid hpid).2.2.2.2.2.1 (by simp [locs2, locs1, hlocs0Sz])
    have hs4 : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        (loadParam32 8 P_OFF_K ++ [.localSet 11]) .normal { stack := [], locals := locs4, mem := mem }
        [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_K) 4] :=
      step_loadParam32 (by simp [locs3, locs2, locs1, hlocs0Sz]) hpid
        (hconst.2.2 pid hpid).2.2.2.2.2.2.1 (by simp [locs3, locs2, locs1, hlocs0Sz])
    have hs5 : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
        [.localGet 2, .localGet 10, .localGet 11, u32 ADDR_FORS_IDX, .call FN_BASE2B]
        .normal { stack := [], locals := locs4, mem := m1 }
        (base2bTrace mdPtr p.a p.k ADDR_FORS_IDX) := by
      apply step_localGet (by simp [locs4, locs3, locs2, locs1, locs0, args]; rfl)
      apply step_localGet (by simp [locs4, locs3, locs2, locs1, hlocs0Sz]; rfl)
      apply step_localGet (by simp [locs4, locs3, locs2, locs1, hlocs0Sz]; rfl)
      apply step_u32
      exact hB2b [] locs4
    have hs7 : Steps slhDsaModule { stack := [], locals := locsF, mem := memF }
        [.localGet 0, u32 1, .localGet 3, .localGet 4, .localGet 5, u32 Spec.FORS_ROOTS, .localGet 6,
         u32 0, u32 0, u32 ADDR_FORS_ROOTS, .localGet 11, .localGet 9, .i32Mul, .localGet 7, .call FN_SLH_HASH]
        .normal { stack := [], locals := locsF, mem := mem' }
        (H.trace pid 1 pkSeedPtr ADDR_FORS_ROOTS (p.k * p.n) outPtr) := by
      apply step_localGet fl0; apply step_u32; apply step_localGet fl3; apply step_localGet fl4
      apply step_localGet fl5; apply step_u32; apply step_localGet fl6; apply step_u32; apply step_u32
      apply step_u32; apply step_localGet fl11; apply step_localGet fl9; apply step_i32Mul; rw [bv32_mul]
      apply step_localGet fl7
      exact hHashFinal [] locsF
    have hAll := steps_append0 hs1 (steps_append hs2 (steps_append hs3 (steps_append hs4 (steps_append hs5 (steps_append hLoopSteps hs7)))))
    simpa [fnForsPkFromSig, forsPkFromSigTrace, loopTr, p, List.append_assoc] using hAll
  refine ⟨mem', fun stk locs => ?_, hconst', hfpfFinal, ?_⟩
  · exact steps_call_void (fIdx := FN_FORS_PK_FROM_SIG) (fn := fnForsPkFromSig) (args := args)
      rfl rfl rfl rfl (Or.inl rfl) hBody
  · simpa [Spec.forsPkFromSig, Spec.Adrs.setTypeAndClear, slhHashSpec, roots, treeRoot, indices, adrs, p] using hrbOut

end Wasm.ProofSlhFors
