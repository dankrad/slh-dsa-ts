import Wasm.ProofSlhBase

/-!
# Verified WOTS+ Functions in `slhDsaModule` (`Wasm.ProofSlhWots`)

Proves functional correctness, memory framing, constant preservation, and
leakage traces (universal constant-time for `wots_pk_gen` and branchless
`wots_sign_and_pk`) for all three WOTS+ functions (`FN 23..25`), parameterized
over `H : SlhHashContract`:
- `fnWotsPkGen_verified` (`FN_WOTS_PK_GEN`)
- `fnWotsSignAndPk_verified` (`FN_WOTS_SIGN_AND_PK`)
- `fnWotsPkFromSig_verified` (`FN_WOTS_PK_FROM_SIG`)
-/

namespace Wasm.ProofSlhWots

open Wasm
open Wasm.Rules
open Wasm.ProofHelpers
open Wasm.PrimitivesModule
open Wasm.SlhDsaModule
open Wasm.SlhRules
open Wasm.ProofSlhBase

/-! ## 1. WOTS Scratch Bounds, `MemEqOutside3`, and Memory Helpers -/

/-- Upper bound (exclusive) of all hash + WOTS scratch memory: `[4096 .. 27328)`. -/
def WOTS_SCRATCH_END : Nat := ADDR_WOTS_CHAIN + 64

/-- Memory equality outside three half-open intervals `[lo1, hi1)`, `[lo2, hi2)`, `[lo3, hi3)`. -/
structure MemEqOutside3 (m1 m2 : Mem) (lo1 hi1 lo2 hi2 lo3 hi3 : Nat) : Prop where
  size_eq : m1.size = m2.size
  eq_out : ∀ i, (i < lo1 ∨ hi1 ≤ i) → (i < lo2 ∨ hi2 ≤ i) → (i < lo3 ∨ hi3 ≤ i) →
    ∀ (h1 : i < m1.size) (h2 : i < m2.size), m1[i]'h1 = m2[i]'h2

theorem memEqOutside3_refl (m : Mem) (lo1 hi1 lo2 hi2 lo3 hi3 : Nat) :
    MemEqOutside3 m m lo1 hi1 lo2 hi2 lo3 hi3 :=
  ⟨rfl, fun _ _ _ _ _ _ => rfl⟩

theorem memEqOutside3_trans {m1 m2 m3 lo1 hi1 lo2 hi2 lo3 hi3}
    (h12 : MemEqOutside3 m1 m2 lo1 hi1 lo2 hi2 lo3 hi3)
    (h23 : MemEqOutside3 m2 m3 lo1 hi1 lo2 hi2 lo3 hi3) :
    MemEqOutside3 m1 m3 lo1 hi1 lo2 hi2 lo3 hi3 :=
  ⟨h12.size_eq.trans h23.size_eq, fun i o1 o2 o3 hi1 hi3 =>
    (h12.eq_out i o1 o2 o3 hi1 (h12.size_eq ▸ hi1)).trans
      (h23.eq_out i o1 o2 o3 (h12.size_eq ▸ hi1) hi3)⟩

theorem memEqOutside_to_3_1 {m1 m2 lo1 hi1 lo2 hi2 lo3 hi3}
    (h : MemEqOutside m1 m2 lo1 hi1) : MemEqOutside3 m1 m2 lo1 hi1 lo2 hi2 lo3 hi3 :=
  ⟨h.size_eq, fun i o1 _ _ hi1 hi2 => h.eq_out i o1 hi1 hi2⟩

theorem memEqOutside_to_3_2 {m1 m2 lo1 hi1 lo2 hi2 lo3 hi3}
    (h : MemEqOutside m1 m2 lo2 hi2) : MemEqOutside3 m1 m2 lo1 hi1 lo2 hi2 lo3 hi3 :=
  ⟨h.size_eq, fun i _ o2 _ hi1 hi2 => h.eq_out i o2 hi1 hi2⟩

theorem memEqOutside_to_3_3 {m1 m2 lo1 hi1 lo2 hi2 lo3 hi3}
    (h : MemEqOutside m1 m2 lo3 hi3) : MemEqOutside3 m1 m2 lo1 hi1 lo2 hi2 lo3 hi3 :=
  ⟨h.size_eq, fun i _ _ o3 hi1 hi2 => h.eq_out i o3 hi1 hi2⟩

theorem readBytes_frame3 {m1 m2 lo1 hi1 lo2 hi2 lo3 hi3 src len}
    (hf : MemEqOutside3 m1 m2 lo1 hi1 lo2 hi2 lo3 hi3)
    (h1 : src + len ≤ lo1 ∨ hi1 ≤ src)
    (h2 : src + len ≤ lo2 ∨ hi2 ≤ src)
    (h3 : src + len ≤ lo3 ∨ hi3 ≤ src) :
    readBytes m2 src len = readBytes m1 src len := by
  simp only [readBytes, List.map_inj_left, List.mem_range]
  intro i hi
  by_cases h : src + i < m1.size
  · have h' : src + i < m2.size := hf.size_eq ▸ h
    simp only [h, h', ↓reduceDIte]
    exact (hf.eq_out (src + i) (by omega) (by omega) (by omega) h h').symm
  · have h' : ¬(src + i < m2.size) := hf.size_eq ▸ h
    simp only [h, h', ↓reduceDIte]

theorem SlhConstantsOK.preserve3 {m m' : Mem} {lo1 hi1 lo2 hi2 lo3 hi3 : Nat}
    (hc : SlhConstantsOK m) (hfr : MemEqOutside3 m m' lo1 hi1 lo2 hi2 lo3 hi3)
    (h1 : FULL_SCRATCH_BASE ≤ lo1) (h2 : FULL_SCRATCH_BASE ≤ lo2) (h3 : FULL_SCRATCH_BASE ≤ lo3) :
    SlhConstantsOK m' := by
  have hfr' : MemEqOutside m m' FULL_SCRATCH_BASE m.size := by
    refine ⟨hfr.size_eq, fun k hk => ?_⟩
    rcases hk with hlt | hge
    · exact hfr.eq_out k (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    · intro hlt1; omega
  exact hc.preserve hfr' (Nat.le_refl _)

theorem hashFrame_to_memEqOutside_wots {m m' : Mem} {outPtr n : Nat}
    (hf : HashFrame m m' outPtr n) (hhi : outPtr + n ≤ WOTS_SCRATCH_END) :
    MemEqOutside m m' FULL_SCRATCH_BASE WOTS_SCRATCH_END := by
  refine ⟨hf.1, fun k hk h1 h2 => ?_⟩
  rcases hk with hlt | hge
  · exact hf.2 k (Or.inl hlt) h1 h2
  · exact hf.2 k (Or.inr (Or.inr (Or.inr ⟨by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hge ⊢; omega, Or.inr (by omega)⟩))) h1 h2

theorem hashFrame_to_memEqOutside2_wots {m m' : Mem} {outPtr n : Nat}
    (hf : HashFrame m m' outPtr n) :
    MemEqOutside2 m m' FULL_SCRATCH_BASE WOTS_SCRATCH_END outPtr (outPtr + n) := by
  refine ⟨hf.1, fun k hk1 hk2 h1 h2 => ?_⟩
  rcases hk1 with hlt | hge
  · exact hf.2 k (Or.inl hlt) h1 h2
  · exact hf.2 k (Or.inr (Or.inr (Or.inr ⟨by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hge ⊢; omega, hk2⟩))) h1 h2

theorem readBytes_append (m : Mem) (base l1 l2 : Nat) :
    readBytes m base (l1 + l2) = readBytes m base l1 ++ readBytes m (base + l1) l2 := by
  apply List.ext_getElem
  · simp [readBytes]
  · intro j h1 h2
    simp only [readBytes, List.length_map, List.length_range] at h1
    by_cases hj : j < l1
    · rw [List.getElem_append_left (by simp [readBytes]; exact hj)]
      simp [readBytes]
    · rw [List.getElem_append_right (by simp [readBytes]; omega)]
      simp only [readBytes, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      have heq : base + l1 + (j - l1) = base + j := by omega
      simp [heq]

theorem readBytes_block {m : Mem} {base : Nat} {p : Spec.Params} {s : Spec.Bytes} {i : Nat}
    (hs : readBytes m base (p.len * p.n) = s) (hi : i < p.len) :
    readBytes m (base + i * p.n) p.n = Spec.block p s i := by
  rw [← hs]
  unfold Spec.block
  have hle : i * p.n + p.n ≤ p.len * p.n := by
    calc i * p.n + p.n = (i + 1) * p.n := by rw [Nat.succ_mul]
      _ ≤ p.len * p.n := Nat.mul_le_mul_right p.n hi
  apply List.ext_getElem
  · simp [readBytes]; omega
  · intro j h1 h2
    simp only [readBytes, List.length_map, List.length_range] at h1
    simp only [readBytes, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
      Nat.add_assoc]

theorem block_len {p : Spec.Params} {s : Spec.Bytes} {i : Nat}
    (hs : s.length = p.len * p.n) (hi : i < p.len) :
    (Spec.block p s i).length = p.n := by
  unfold Spec.block
  have hle : i * p.n + p.n ≤ p.len * p.n := by
    calc i * p.n + p.n = (i + 1) * p.n := by rw [Nat.succ_mul]
      _ ≤ p.len * p.n := Nat.mul_le_mul_right p.n hi
  simp [hs]; omega

private theorem step_memoryCopy_nat {mod dst src len stk locs mem mem' rest out st' tr}
    (hd : dst < 2 ^ 32) (hs : src < 2 ^ 32) (hl : len < 2 ^ 32)
    (hc : memCopy mem dst src len = .ok mem')
    (h : Steps mod { stack := stk, locals := locs, mem := mem' } rest out st' tr) :
    Steps mod { stack := .i32 (BitVec.ofNat 32 len) :: .i32 (BitVec.ofNat 32 src) :: .i32 (BitVec.ofNat 32 dst) :: stk,
                locals := locs, mem := mem }
      (.memoryCopy :: rest) out st' (.copy dst src len :: tr) := by
  have hc' : memCopy mem (BitVec.ofNat 32 dst).toNat (BitVec.ofNat 32 src).toNat (BitVec.ofNat 32 len).toNat = .ok mem' := by
    rw [bv32_toNat_lt hd, bv32_toNat_lt hs, bv32_toNat_lt hl]; exact hc
  simpa [bv32_toNat_lt hd, bv32_toNat_lt hs, bv32_toNat_lt hl] using step_memoryCopy hc' h

/-! ## 2. WOTS+ Specification Lemmas & Branchless Select Algebra -/

/-- Canonical WOTS+ address for `(layer, tree, keypair)` with `typ = WOTS_HASH`. -/
def wotsAdrs (layer tree kp : Nat) : Spec.Adrs :=
  { layer := layer, tree := tree, typ := Spec.WOTS_HASH, keypair := kp, word2 := 0, word3 := 0 }

private theorem paramOfId_wots_props {pid : Nat} (hpid : pid < 12) :
    (paramOfId pid).Valid ∧
    (paramOfId pid).lgw = 4 ∧
    (paramOfId pid).w = 16 ∧
    (paramOfId pid).len2 = 3 ∧
    (paramOfId pid).len1 = 2 * (paramOfId pid).n ∧
    (paramOfId pid).len = (paramOfId pid).len1 + 3 ∧
    16 ≤ (paramOfId pid).n ∧
    (paramOfId pid).n ≤ 32 ∧
    (paramOfId pid).len ≤ 67 ∧
    (paramOfId pid).len * (paramOfId pid).n ≤ 2144 := by
  have hv := paramOfId_valid hpid
  have hn : 16 ≤ (paramOfId pid).n ∧ (paramOfId pid).n ≤ 32 := by
    rcases hv.n_cases with h | h | h <;> omega
  have hlen2 : (paramOfId pid).len2 = 3 := by
    match pid with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
    | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
    | n + 12 => omega
  have hlgw : (paramOfId pid).lgw = 4 := hv.lgw_eq
  have hw : (paramOfId pid).w = 16 := by simp [Spec.Params.w, hlgw]
  have hlen1 : (paramOfId pid).len1 = 2 * (paramOfId pid).n := by
    simp [Spec.Params.len1, hlgw]; omega
  have hlen : (paramOfId pid).len = (paramOfId pid).len1 + 3 := by
    simp [Spec.Params.len, hlen2]
  have hlen67 : (paramOfId pid).len ≤ 67 := by omega
  have hprod : (paramOfId pid).len * (paramOfId pid).n ≤ 2144 := by
    calc (paramOfId pid).len * (paramOfId pid).n ≤ 67 * 32 := Nat.mul_le_mul hlen67 hn.2
      _ = 2144 := by decide
  exact ⟨hv, hlgw, hw, hlen2, hlen1, hlen, hn.1, hn.2, hlen67, hprod⟩

private theorem prf_eq_f (p : Spec.Params) (pkSeed skSeed : Spec.Bytes) (adrs : Spec.Adrs) :
    Spec.PRF p pkSeed skSeed adrs = Spec.F p pkSeed adrs skSeed := by
  unfold Spec.PRF Spec.F; cases p.family <;> rfl

private theorem slhHashSpec_zero_eq_F (p : Spec.Params) (pkSeed : Spec.Bytes)
    (layer tree typ kp w2 w3 : Nat) (msg : Spec.Bytes) :
    slhHashSpec p 0 pkSeed layer tree typ kp w2 w3 msg =
      Spec.F p pkSeed { layer, tree, typ, keypair := kp, word2 := w2, word3 := w3 } msg := rfl

private theorem slhHashSpec_one_eq_T (p : Spec.Params) (pkSeed : Spec.Bytes)
    (layer tree typ kp w2 w3 : Nat) (msg : Spec.Bytes) :
    slhHashSpec p 1 pkSeed layer tree typ kp w2 w3 msg =
      Spec.T p pkSeed { layer, tree, typ, keypair := kp, word2 := w2, word3 := w3 } msg := rfl

private theorem chain_zero (p : Spec.Params) (x : Spec.Bytes) (start : Nat)
    (pkSeed : Spec.Bytes) (adrs : Spec.Adrs) :
    Spec.chain p x start 0 pkSeed adrs = x := rfl

private theorem chain_succ (p : Spec.Params) (x : Spec.Bytes) (start s : Nat)
    (pkSeed : Spec.Bytes) (adrs : Spec.Adrs) :
    Spec.chain p x start (s + 1) pkSeed adrs =
      Spec.F p pkSeed { adrs with word3 := start + s } (Spec.chain p x start s pkSeed adrs) := by
  simp only [Spec.chain, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem f_len {p : Spec.Params} (hp : p.Valid) (pkSeed : Spec.Bytes)
    (adrs : Spec.Adrs) (msg : Spec.Bytes) :
    (Spec.F p pkSeed adrs msg).length = p.n := by
  have h := slhHashSpec_len (p := p) (isHT := 0) (layer := adrs.layer) (tree := adrs.tree)
    (typ := adrs.typ) (kp := adrs.keypair) (w2 := adrs.word2) (w3 := adrs.word3)
    (pkSeed := pkSeed) (msg := msg) hp
  simpa [slhHashSpec] using h

private theorem chain_len {p : Spec.Params} (hp : p.Valid) (x : Spec.Bytes) (hx : x.length = p.n)
    (start s : Nat) (pkSeed : Spec.Bytes) (adrs : Spec.Adrs) :
    (Spec.chain p x start s pkSeed adrs).length = p.n := by
  induction s with
  | zero => exact hx
  | succ s _ => rw [chain_succ]; exact f_len hp _ _ _

theorem wotsDigits_getElem_lt {pid : Nat} (hpid : pid < 12) (msg : Spec.Bytes)
    (k : Nat) (hk : k < (paramOfId pid).len) :
    (Spec.wotsDigits (paramOfId pid) msg)[k]'(by rw [wotsDigits_len hpid]; exact hk) < 16 := by
  have hwp := paramOfId_wots_props hpid
  have hlgw : (paramOfId pid).lgw = 4 := hwp.2.1
  have hlen2 : (paramOfId pid).len2 = 3 := hwp.2.2.2.1
  have hlen : (paramOfId pid).len = (paramOfId pid).len1 + 3 := hwp.2.2.2.2.2.1
  unfold Spec.wotsDigits
  simp only [hlgw, hlen2]
  by_cases hk1 : k < (paramOfId pid).len1
  · rw [List.getElem_append_left (by rw [base2b_len]; exact hk1)]
    rw [base2b_getElem msg 4 (paramOfId pid).len1 k hk1]
    exact Nat.mod_lt _ (by decide)
  · rw [List.getElem_append_right (by rw [base2b_len]; omega)]
    have hk2 : k - (Spec.base2b msg 4 (paramOfId pid).len1).length < 3 := by rw [base2b_len]; omega
    rw [base2b_getElem _ 4 3 _ hk2]
    exact Nat.mod_lt _ (by decide)

theorem wotsDigits_getElem!_lt {pid : Nat} (hpid : pid < 12) (msg : Spec.Bytes)
    (k : Nat) (hk : k < (paramOfId pid).len) :
    (Spec.wotsDigits (paramOfId pid) msg)[k]! < 16 := by
  have hlt : k < (Spec.wotsDigits (paramOfId pid) msg).length := by rw [wotsDigits_len hpid]; exact hk
  rw [getElem!_pos (Spec.wotsDigits (paramOfId pid) msg) k hlt]
  exact wotsDigits_getElem_lt hpid msg k hk

private theorem masked_select_zero (sb cb : BitVec 8) :
    (sb.zeroExtend 32 ^^^ ((sb.zeroExtend 32 ^^^ cb.zeroExtend 32) &&& 0#32)).truncate 8 = sb := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [hj]

private theorem masked_select_ones (sb cb : BitVec 8) :
    (sb.zeroExtend 32 ^^^ ((sb.zeroExtend 32 ^^^ cb.zeroExtend 32) &&& (0#32 - 1#32))).truncate 8 = cb := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have h1 : (0#32 - 1#32 : BitVec 32) = BitVec.allOnes 32 := by decide
  rw [h1]
  simp only [getLsbD_truncate', hj, decide_true, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_allOnes, show j < 32 by omega, Bool.and_true]
  cases sb.getLsbD j <;> cases cb.getLsbD j <;> rfl

/-! ## 3. Shared WOTS Preamble & Branchless Masked Copy -/

private def wotsPreambleTrace (pid : Nat) : List WasmLeak :=
  [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4,
   .load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_LEN) 4]

private theorem steps_wots_preamble {pid pBaseLoc nLoc lenLoc : Nat} {locs : Array Val} {mem : Mem}
    (hpid : pid < 12) (hconst : SlhConstantsOK mem)
    (hp0 : locs[0]? = some (.i32 (BitVec.ofNat 32 pid)))
    (hpBase : pBaseLoc < locs.size) (hnLoc : nLoc < locs.size) (hlenLoc : lenLoc < locs.size)
    (hne1 : nLoc ≠ pBaseLoc) :
    let p := paramOfId pid
    let locs1 := locs.set! pBaseLoc (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))
    let locs2 := locs1.set! nLoc (.i32 (BitVec.ofNat 32 p.n))
    let locs' := locs2.set! lenLoc (.i32 (BitVec.ofNat 32 p.len))
    Steps slhDsaModule { stack := [], locals := locs, mem := mem }
      (setParamBase 0 pBaseLoc ++ loadParam32 pBaseLoc P_OFF_N ++ [.localSet nLoc] ++
       loadParam32 pBaseLoc P_OFF_LEN ++ [.localSet lenLoc])
      .normal { stack := [], locals := locs', mem := mem }
      (wotsPreambleTrace pid) := by
  have hpRow := hconst.2.2 pid hpid
  have hnLoad : memLoad32LE mem (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) =
      .ok (BitVec.ofNat 32 (paramOfId pid).n) := hpRow.2.1
  have hlenLoad : memLoad32LE mem (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_LEN) =
      .ok (BitVec.ofNat 32 (paramOfId pid).len) := hpRow.2.2.2.2.2.2.2.2.2.1
  have hbase32 : ADDR_PARAMS + pid * PARAM_STRIDE < 2 ^ 32 := by
    simp [ADDR_PARAMS, PARAM_STRIDE]; omega
  have hs1 := steps_setParamBase (mod := slhDsaModule) (paramIdLoc := 0) (pBaseLoc := pBaseLoc)
    (pid := pid) (stk := []) (locs := locs) (mem := mem) hp0 hpBase
  let locs1 := locs.set! pBaseLoc (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))
  let locs2 := locs1.set! nLoc (.i32 (BitVec.ofNat 32 (paramOfId pid).n))
  let locs3 := locs2.set! lenLoc (.i32 (BitVec.ofNat 32 (paramOfId pid).len))
  have hs2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
      (loadParam32 pBaseLoc P_OFF_N ++ [.localSet nLoc]) .normal
      { stack := [], locals := locs2, mem := mem }
      [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4] := by
    unfold loadParam32; simp only [List.cons_append, List.nil_append]
    apply step_localGet (by simp only [locs1]; rw [getElem?_set!_eq hpBase])
    apply step_i32Load_off hbase32 hnLoad
    exact step_localSet (by simp [locs1, hnLoc]) (steps_nil _ _)
  have hs3 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
      (loadParam32 pBaseLoc P_OFF_LEN ++ [.localSet lenLoc]) .normal
      { stack := [], locals := locs3, mem := mem }
      [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_LEN) 4] := by
    unfold loadParam32; simp only [List.cons_append, List.nil_append]
    apply step_localGet (by simp only [locs2, locs1]; rw [getElem?_set!_ne hne1, getElem?_set!_eq hpBase])
    apply step_i32Load_off hbase32 hlenLoad
    exact step_localSet (by simp [locs2, locs1, hlenLoc]) (steps_nil _ _)
  have h12 := steps_append0 hs1 hs2
  have h123 := steps_append h12 hs3
  simpa [wotsPreambleTrace, List.append_assoc, locs3, locs2, locs1] using h123

private def wotsMaskedCopyTrace (n : Nat) : List WasmLeak :=
  wasmForTrace n (fun b =>
    [.load (ADDR_WOTS_CHAIN + 32 + b) 1,
     .load (ADDR_WOTS_CHAIN + b) 1,
     .store (ADDR_WOTS_CHAIN + 32 + b) 1])

private theorem steps_wots_masked_copy {n : Nat} {cond : Bool} {locs : Array Val} {mem : Mem}
    {curBytes slotBytes : Spec.Bytes}
    (hn : n ≤ 32)
    (hszm : WOTS_SCRATCH_END ≤ mem.size)
    (hcurLen : curBytes.length = n) (hcur : readBytes mem ADDR_WOTS_CHAIN n = curBytes)
    (hslotLen : slotBytes.length = n) (hslot : readBytes mem (ADDR_WOTS_CHAIN + 32) n = slotBytes)
    (hsz : locs.size = 18)
    (l10 : locs[10]? = some (.i32 (BitVec.ofNat 32 n)))
    (l15 : locs[15]? = some (.i32 (if cond then 0#32 - 1#32 else 0#32))) :
    ∃ locs' mem',
      Steps slhDsaModule { stack := [], locals := locs, mem := mem }
        (wasmFor 16 [.localGet 10] [
          u32 (ADDR_WOTS_CHAIN + 32), .localGet 16, .i32Add, .i32Load8U 0, .localSet 17,
          u32 (ADDR_WOTS_CHAIN + 32), .localGet 16, .i32Add,
          .localGet 17,
          .localGet 17, u32 ADDR_WOTS_CHAIN, .localGet 16, .i32Add, .i32Load8U 0, .i32Xor,
          .localGet 15, .i32And, .i32Xor,
          .i32Store8 0
        ])
        .normal { stack := [], locals := locs', mem := mem' }
        (wotsMaskedCopyTrace n) ∧
      locs'.size = 18 ∧
      (∀ idx, idx < 16 → locs'[idx]? = locs[idx]?) ∧
      MemEqOutside mem mem' (ADDR_WOTS_CHAIN + 32) (ADDR_WOTS_CHAIN + 32 + n) ∧
      readBytes mem' (ADDR_WOTS_CHAIN + 32) n = (if cond then curBytes else slotBytes) := by
  let target : Spec.Bytes := if cond then curBytes else slotBytes
  have htargetLen : target.length = n := by cases cond <;> simp [target, hcurLen, hslotLen]
  let Inv : Nat → Array Val → Mem → Prop := fun k lc m =>
    (∀ idx, idx < 16 → lc[idx]? = locs[idx]?) ∧
    MemEqOutside mem m (ADDR_WOTS_CHAIN + 32) (ADDR_WOTS_CHAIN + 32 + n) ∧
    (∀ j, (hj : j < n) →
      memLoad8 m (ADDR_WOTS_CHAIN + 32 + j) =
        .ok (if j < k then target[j]'(by omega) else slotBytes[j]'(by omega)))
  obtain ⟨locs', mem', hloop, hsz', _, hinv'⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 16) (n := n) (nLocals := 18) (stk := [])
      (by omega) (by omega)
      (fun b => [.load (ADDR_WOTS_CHAIN + 32 + b) 1,
                 .load (ADDR_WOTS_CHAIN + b) 1,
                 .store (ADDR_WOTS_CHAIN + 32 + b) 1])
      Inv
      (fun _ _ lc _ hinv _ => by
        apply step_localGet (by rw [hinv.1 10 (by omega)]; exact l10)
        exact steps_nil _ _)
      (fun b hb lc m hinv hszlc l16 => by
        rcases hinv with ⟨hlocs, hfr, hbytes⟩
        have hmsz : m.size = mem.size := hfr.size_eq.symm
        have hloadSb : memLoad8 m (ADDR_WOTS_CHAIN + 32 + b) = .ok (slotBytes[b]'(by omega)) := by
          have h1 := hbytes b hb
          simp only [Nat.lt_irrefl, ↓reduceIte] at h1
          exact h1
        have hloadCb : memLoad8 m (ADDR_WOTS_CHAIN + b) = .ok (curBytes[b]'(by omega)) := by
          rw [memLoad8_frame hfr (Or.inl (by omega))]
          have h1 := memLoad8_of_readBytes (m := mem) (src := ADDR_WOTS_CHAIN) (bs := curBytes)
            (by rw [hcurLen]; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hszm ⊢; omega)
            (by rw [hcurLen]; exact hcur) (i := b) (by omega)
          exact h1
        let sb8 := slotBytes[b]'(by omega)
        let cb8 := curBytes[b]'(by omega)
        let maskVal : BitVec 32 := if cond then 0#32 - 1#32 else 0#32
        let resWord : BitVec 32 :=
          sb8.zeroExtend 32 ^^^ ((sb8.zeroExtend 32 ^^^ cb8.zeroExtend 32) &&& maskVal)
        have htrunc : resWord.truncate 8 = target[b]'(by omega) := by
          cases cond
          · simp only [resWord, maskVal, target, Bool.false_eq_true, ↓reduceIte]
            exact masked_select_zero sb8 cb8
          · simp only [resWord, maskVal, target, ↓reduceIte]
            exact masked_select_ones sb8 cb8
        obtain ⟨m', hst, hmsz', hfr1, hld1⟩ := memStore8_ok (m := m) (addr := ADDR_WOTS_CHAIN + 32 + b)
          (b := resWord.truncate 8) (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hszm ⊢; omega)
        have haSlot : ADDR_WOTS_CHAIN + 32 + b < 2 ^ 32 := by simp [ADDR_WOTS_CHAIN]; omega
        have haCur : ADDR_WOTS_CHAIN + b < 2 ^ 32 := by simp [ADDR_WOTS_CHAIN]; omega
        let lc1 := lc.set! 17 (.i32 (sb8.zeroExtend 32))
        have hstep : Steps slhDsaModule { stack := [], locals := lc, mem := m }
            [u32 (ADDR_WOTS_CHAIN + 32), .localGet 16, .i32Add, .i32Load8U 0, .localSet 17,
             u32 (ADDR_WOTS_CHAIN + 32), .localGet 16, .i32Add,
             .localGet 17,
             .localGet 17, u32 ADDR_WOTS_CHAIN, .localGet 16, .i32Add, .i32Load8U 0, .i32Xor,
             .localGet 15, .i32And, .i32Xor,
             .i32Store8 0]
            .normal { stack := [], locals := lc1, mem := m' }
            [.load (ADDR_WOTS_CHAIN + 32 + b) 1,
             .load (ADDR_WOTS_CHAIN + b) 1,
             .store (ADDR_WOTS_CHAIN + 32 + b) 1] := by
          apply step_u32; apply step_localGet l16; apply step_i32Add; rw [bv32_add]
          apply step_i32Load8U0 haSlot hloadSb
          apply step_localSet (by omega)
          apply step_u32
          apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact l16)
          apply step_i32Add; rw [bv32_add]
          apply step_localGet (by rw [getElem?_set!_eq (by omega)])
          apply step_localGet (by rw [getElem?_set!_eq (by omega)])
          apply step_u32
          apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact l16)
          apply step_i32Add; rw [bv32_add]
          apply step_i32Load8U0 haCur hloadCb
          apply step_i32Xor
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hlocs 15 (by omega)]; exact l15)
          apply step_i32And; apply step_i32Xor
          exact step_i32Store80 haSlot hst (steps_nil _ _)
        refine ⟨lc1, m', hstep, by simp [lc1, hszlc],
          by simp only [lc1]; rw [getElem?_set!_ne (by omega)]; exact l16, ?_, ?_, ?_⟩
        · intro idx hidx
          rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]
          exact hlocs idx hidx
        · exact memEqOutside_trans hfr (memEqOutside_mono (by omega) (by omega) hfr1)
        · intro j hj
          by_cases hjb : j = b
          · subst hjb
            simp only [Nat.lt_succ_self, ↓reduceIte]
            rw [← htrunc]; exact hld1
          · rw [memLoad8_frame hfr1 (by omega)]
            have h1 := hbytes j hj
            by_cases hjlt : j < b
            · simp [hjlt, show j < b + 1 by omega] at h1 ⊢; exact h1
            · simp [hjlt, show ¬(j < b + 1) by omega] at h1 ⊢; exact h1)
      (locs := locs) (mem := mem) hsz
      ⟨fun idx hidx => by rw [getElem?_set!_ne (by omega)],
       memEqOutside_refl mem _ _,
       fun j hj => by
         simp only [Nat.not_lt_zero, ↓reduceIte]
         exact memLoad8_of_readBytes (m := mem) (src := ADDR_WOTS_CHAIN + 32) (bs := slotBytes)
           (by rw [hslotLen]; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hszm ⊢; omega)
           (by rw [hslotLen]; exact hslot) (i := j) (by omega)⟩
  refine ⟨locs', mem', hloop, hsz', hinv'.1, hinv'.2.1, ?_⟩
  rw [← htargetLen]
  apply readBytes_eq_of_memLoad8
  intro j hj
  have h1 := hinv'.2.2 j (by omega)
  simp only [show j < n by omega, ↓reduceIte] at h1
  exact h1

/-! ## 4. Proof of `FN_WOTS_PK_GEN` (`wots_pk_gen`) -/

/-- Public constant-time leakage trace of `FN_WOTS_PK_GEN`. -/
def wotsPkGenTrace (H : SlhHashContract) (pid skSeedPtr pkSeedPtr outPtr : Nat) : List WasmLeak :=
  let p := paramOfId pid
  wotsPreambleTrace pid ++
  wasmForTrace p.len (fun i =>
    H.trace pid 0 pkSeedPtr skSeedPtr p.n ADDR_WOTS_CHAIN ++
    wasmForTrace 15 (fun _ =>
      H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN) ++
    [.copy (ADDR_WOTS_TMP + i * p.n) ADDR_WOTS_CHAIN p.n]) ++
  H.trace pid 1 pkSeedPtr ADDR_WOTS_TMP (p.len * p.n) outPtr

theorem fnWotsPkGen_verified (H : SlhHashContract)
    (pid skSeedPtr pkSeedPtr layer : Nat) (tree : BitVec 64) (kp outPtr : Nat)
    (mem : Mem) (skSeed pkSeed : Spec.Bytes)
    (hpid : pid < 12)
    (hconst : SlhConstantsOK mem)
    (hskBase : WOTS_SCRATCH_END ≤ skSeedPtr)
    (hskBound : skSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hsk32 : skSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hpkBase : WOTS_SCRATCH_END ≤ pkSeedPtr)
    (hpkBound : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (houtBase : WOTS_SCRATCH_END ≤ outPtr)
    (houtBound : outPtr + (paramOfId pid).n ≤ mem.size)
    (hout32 : outPtr + (paramOfId pid).n < 2 ^ 32)
    (hlayer : layer < 2 ^ 32) (hkp : kp < 2 ^ 32)
    (hskLen : skSeed.length = (paramOfId pid).n)
    (hskBytes : readBytes mem skSeedPtr (paramOfId pid).n = skSeed)
    (hpkLen : pkSeed.length = (paramOfId pid).n)
    (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 kp) ::
                   .i64 tree :: .i32 (BitVec.ofNat 32 layer) ::
                   .i32 (BitVec.ofNat 32 pkSeedPtr) :: .i32 (BitVec.ofNat 32 skSeedPtr) ::
                   .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_WOTS_PK_GEN] .normal { stack := stk, locals := locs, mem := mem' }
        (wotsPkGenTrace H pid skSeedPtr pkSeedPtr outPtr)) ∧
      SlhConstantsOK mem' ∧
      MemEqOutside2 mem mem' FULL_SCRATCH_BASE WOTS_SCRATCH_END outPtr (outPtr + (paramOfId pid).n) ∧
      readBytes mem' outPtr (paramOfId pid).n =
        Spec.wotsPkGen (paramOfId pid) skSeed pkSeed (wotsAdrs layer tree.toNat kp) := by
  have hfn : slhDsaModule.funcs[FN_WOTS_PK_GEN]? = some fnWotsPkGen := rfl
  have hwp := paramOfId_wots_props hpid
  let p := paramOfId pid
  have hpn_eq : p.n = (paramOfId pid).n := rfl
  have hplen_eq : p.len = (paramOfId pid).len := rfl
  have hprod_eq : p.len * p.n = (paramOfId pid).len * (paramOfId pid).n := rfl
  have hpv : p.Valid := hwp.1
  have hpw : p.w = 16 := hwp.2.2.1
  have hpn32 : p.n ≤ 32 := hwp.2.2.2.2.2.2.2.1
  have hplen67 : p.len ≤ 67 := hwp.2.2.2.2.2.2.2.2.1
  have hprod : p.len * p.n ≤ 2144 := hwp.2.2.2.2.2.2.2.2.2
  have hmsz0 : WOTS_SCRATCH_END ≤ mem.size := by
    have := hconst.2.1; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, IO_END] at this ⊢; omega
  let adrs := wotsAdrs layer tree.toNat kp
  let chainEnd (i : Nat) : Spec.Bytes :=
    let sk := Spec.PRF p pkSeed skSeed { Spec.wotsSkAdrs adrs with word2 := i }
    Spec.chain p sk 0 15 pkSeed { adrs with word2 := i }
  let initLocs : Array Val :=
    ([Val.i32 (BitVec.ofNat 32 pid), Val.i32 (BitVec.ofNat 32 skSeedPtr),
      Val.i32 (BitVec.ofNat 32 pkSeedPtr), Val.i32 (BitVec.ofNat 32 layer),
      Val.i64 tree, Val.i32 (BitVec.ofNat 32 kp), Val.i32 (BitVec.ofNat 32 outPtr)] ++
     fnWotsPkGen.locals.map defaultVal).toArray
  have hsz0 : initLocs.size = 12 := rfl
  have hpre := steps_wots_preamble (pid := pid) (pBaseLoc := 7) (nLoc := 8) (lenLoc := 9)
    (locs := initLocs) (mem := mem) hpid hconst rfl (by omega) (by omega) (by omega) (by omega)
  let locs1a := initLocs.set! 7 (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))
  let locs1b := locs1a.set! 8 (.i32 (BitVec.ofNat 32 p.n))
  let locs1 := locs1b.set! 9 (.i32 (BitVec.ofNat 32 p.len))
  have hsz1 : locs1.size = 12 := by simp [locs1, locs1b, locs1a, hsz0]
  -- Outer loop over i in [0 .. p.len)
  let Inv : Nat → Array Val → Mem → Prop := fun i lc m =>
    (∀ idx, idx < 10 → lc[idx]? = locs1[idx]?) ∧
    SlhConstantsOK m ∧
    MemEqOutside mem m FULL_SCRATCH_BASE WOTS_SCRATCH_END ∧
    readBytes m ADDR_WOTS_TMP (i * p.n) = (List.range i).flatMap chainEnd
  have l1_0 : locs1[0]? = some (.i32 (BitVec.ofNat 32 pid)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_1 : locs1[1]? = some (.i32 (BitVec.ofNat 32 skSeedPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_2 : locs1[2]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_3 : locs1[3]? = some (.i32 (BitVec.ofNat 32 layer)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_4 : locs1[4]? = some (.i64 tree) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_5 : locs1[5]? = some (.i32 (BitVec.ofNat 32 kp)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_6 : locs1[6]? = some (.i32 (BitVec.ofNat 32 outPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_8 : locs1[8]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
    simp only [locs1, locs1b, locs1a]; rw [getElem?_set!_ne (by omega), getElem?_set!_eq (by simp [hsz0])]
  have l1_9 : locs1[9]? = some (.i32 (BitVec.ofNat 32 p.len)) := by
    simp only [locs1, locs1b, locs1a]; rw [getElem?_set!_eq (by simp [hsz0])]
  obtain ⟨locs2, m2, hloop, hsz2, _, hinv2⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 10) (n := p.len) (nLocals := 12) (stk := [])
      (by omega) (by omega)
      (fun i =>
        H.trace pid 0 pkSeedPtr skSeedPtr p.n ADDR_WOTS_CHAIN ++
        wasmForTrace 15 (fun _ => H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN) ++
        [.copy (ADDR_WOTS_TMP + i * p.n) ADDR_WOTS_CHAIN p.n])
      Inv
      (fun _ _ lc _ hinv _ => by
        apply step_localGet (by rw [hinv.1 9 (by omega)]; exact l1_9)
        exact steps_nil _ _)
      (fun i hi lc m hinv hszlc l10 => by
        rcases hinv with ⟨hlocs, hc, hfr, htmp⟩
        have hmsz : m.size = mem.size := hfr.size_eq.symm
        have hsk_m : readBytes m skSeedPtr p.n = skSeed := by
          rw [readBytes_frame hfr (Or.inr hskBase), hskBytes]
        have hpk_m : readBytes m pkSeedPtr p.n = pkSeed := by
          rw [readBytes_frame hfr (Or.inr hpkBase), hpkBytes]
        -- 1. Call FN_SLH_HASH for WOTS_PRF -> sk into ADDR_WOTS_CHAIN
        let sk := Spec.PRF p pkSeed skSeed { Spec.wotsSkAdrs adrs with word2 := i }
        obtain ⟨mA, hcallA, hhfA, hrbA⟩ := H.verified pid 0 pkSeedPtr layer tree Spec.WOTS_PRF kp i 0
          skSeedPtr p.n ADDR_WOTS_CHAIN m pkSeed skSeed
          hpid (Or.inl rfl) hc
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hpkBase ⊢; omega)
          (by omega) hpk32
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hskBase ⊢; omega)
          (by omega) hsk32 (by omega)
          (by simp [ADDR_WOTS_CHAIN, ADDR_HASH_OUT])
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hmsz ⊢; omega)
          (by simp [ADDR_WOTS_CHAIN]; omega)
          hlayer (by decide) hkp (by omega) (by omega)
          hpkLen hpk_m hskLen hsk_m
        have hrbA_sk : readBytes mA ADDR_WOTS_CHAIN p.n = sk := by
          rw [hrbA, slhHashSpec_zero_eq_F, ← prf_eq_f]; rfl
        have hsk_len : sk.length = p.n := by
          have := slhHashSpec_len (p := p) (isHT := 0) (layer := layer) (tree := tree.toNat)
            (typ := Spec.WOTS_PRF) (kp := kp) (w2 := i) (w3 := 0) (pkSeed := pkSeed) (msg := skSeed) hpv
          rw [slhHashSpec_zero_eq_F, ← prf_eq_f] at this; exact this
        have hcA : SlhConstantsOK mA := hhfA.preserve_const hc
        have hfrA : MemEqOutside m mA FULL_SCRATCH_BASE WOTS_SCRATCH_END :=
          hashFrame_to_memEqOutside_wots hhfA (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN]; omega)
        have hstep1 : Steps slhDsaModule { stack := [], locals := lc, mem := m }
            [.localGet 0, u32 0, .localGet 2, .localGet 3, .localGet 4,
             u32 Spec.WOTS_PRF, .localGet 5, .localGet 10, u32 0,
             .localGet 1, .localGet 8, u32 ADDR_WOTS_CHAIN, .call FN_SLH_HASH]
            .normal { stack := [], locals := lc, mem := mA }
            (H.trace pid 0 pkSeedPtr skSeedPtr p.n ADDR_WOTS_CHAIN) := by
          apply step_localGet (by rw [hlocs 0 (by omega)]; exact l1_0)
          apply step_u32
          apply step_localGet (by rw [hlocs 2 (by omega)]; exact l1_2)
          apply step_localGet (by rw [hlocs 3 (by omega)]; exact l1_3)
          apply step_localGet (by rw [hlocs 4 (by omega)]; exact l1_4)
          apply step_u32
          apply step_localGet (by rw [hlocs 5 (by omega)]; exact l1_5)
          apply step_localGet l10
          apply step_u32
          apply step_localGet (by rw [hlocs 1 (by omega)]; exact l1_1)
          apply step_localGet (by rw [hlocs 8 (by omega)]; exact l1_8)
          apply step_u32
          exact hcallA [] lc
        -- 2. Inner loop s in [0 .. 15): 15 chain steps
        let InvS : Nat → Array Val → Mem → Prop := fun s lcs ms =>
          (∀ idx, idx < 11 → lcs[idx]? = lc[idx]?) ∧
          SlhConstantsOK ms ∧
          MemEqOutside mA ms FULL_SCRATCH_BASE WOTS_SCRATCH_END ∧
          (∀ k, ADDR_WOTS_TMP ≤ k → k < ADDR_WOTS_TMP + p.len * p.n →
            ∀ (h1 : k < mA.size) (h2 : k < ms.size), mA[k]'h1 = ms[k]'h2) ∧
          readBytes ms ADDR_WOTS_CHAIN p.n = Spec.chain p sk 0 s pkSeed { adrs with word2 := i }
        obtain ⟨lcB, mB, hloopS, hszB, _, hinvB⟩ :=
          steps_wasmFor_explicit (mod := slhDsaModule) (idx := 11) (n := 15) (nLocals := 12) (stk := [])
            (by decide) (by omega)
            (fun _ => H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN)
            InvS
            (fun _ _ _ _ _ _ => steps_bound_const _ _ _ _ _)
            (fun s hs lcs ms hinvs hszs l11 => by
              rcases hinvs with ⟨hlcs, hcs, hfrs, htmps, hch⟩
              have hms_sz : ms.size = mem.size := by rw [← hfrs.size_eq, ← hfrA.size_eq, hmsz]
              have hpk_ms : readBytes ms pkSeedPtr p.n = pkSeed := by
                rw [readBytes_frame (memEqOutside_trans hfr (memEqOutside_trans hfrA hfrs)) (Or.inr hpkBase), hpkBytes]
              let curCh := Spec.chain p sk 0 s pkSeed { adrs with word2 := i }
              have hcurLen : curCh.length = p.n := chain_len hpv sk hsk_len 0 s pkSeed { adrs with word2 := i }
              obtain ⟨ms', hcallS, hhfS, hrbS⟩ := H.verified pid 0 pkSeedPtr layer tree Spec.WOTS_HASH kp i s
                ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN ms pkSeed curCh
                hpid (Or.inl rfl) hcs
                (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hpkBase ⊢; omega)
                (by omega) hpk32
                (by simp [ADDR_WOTS_CHAIN, ADDR_HASH_OUT])
                (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hms_sz ⊢; omega)
                (by simp [ADDR_WOTS_CHAIN]; omega) (by omega)
                (by simp [ADDR_WOTS_CHAIN, ADDR_HASH_OUT])
                (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hms_sz ⊢; omega)
                (by simp [ADDR_WOTS_CHAIN]; omega)
                hlayer (by decide) hkp (by omega) (by omega)
                hpkLen hpk_ms hcurLen hch
              have hstepS : Steps slhDsaModule { stack := [], locals := lcs, mem := ms }
                  [.localGet 0, u32 0, .localGet 2, .localGet 3, .localGet 4,
                   u32 Spec.WOTS_HASH, .localGet 5, .localGet 10, .localGet 11,
                   u32 ADDR_WOTS_CHAIN, .localGet 8, u32 ADDR_WOTS_CHAIN, .call FN_SLH_HASH]
                  .normal { stack := [], locals := lcs, mem := ms' }
                  (H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN) := by
                apply step_localGet (by rw [hlcs 0 (by omega), hlocs 0 (by omega)]; exact l1_0)
                apply step_u32
                apply step_localGet (by rw [hlcs 2 (by omega), hlocs 2 (by omega)]; exact l1_2)
                apply step_localGet (by rw [hlcs 3 (by omega), hlocs 3 (by omega)]; exact l1_3)
                apply step_localGet (by rw [hlcs 4 (by omega), hlocs 4 (by omega)]; exact l1_4)
                apply step_u32
                apply step_localGet (by rw [hlcs 5 (by omega), hlocs 5 (by omega)]; exact l1_5)
                apply step_localGet (by rw [hlcs 10 (by omega)]; exact l10)
                apply step_localGet l11
                apply step_u32
                apply step_localGet (by rw [hlcs 8 (by omega), hlocs 8 (by omega)]; exact l1_8)
                apply step_u32
                exact hcallS [] lcs
              refine ⟨lcs, ms', hstepS, hszs, l11, ?_, hhfS.preserve_const hcs,
                memEqOutside_trans hfrs (hashFrame_to_memEqOutside_wots hhfS (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN]; omega)),
                ?_, ?_⟩
              · intro idx hidx; rw [getElem?_set!_ne (by omega)]; exact hlcs idx hidx
              · intro k hk1 hk2 h1 h2
                have e1 := htmps k hk1 hk2 h1 (by rw [← hhfS.1] at h2; exact h2)
                have e2 := hhfS.2 k (Or.inr (Or.inr (Or.inr ⟨by simp [ADDR_WOTS_TMP, ADDR_HASH_OUT] at hk1 ⊢; omega,
                  Or.inl (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hk2 ⊢; omega)⟩))) (by rw [← hhfS.1] at h2; exact h2) h2
                exact e1.trans e2
              · rw [hrbS, slhHashSpec_zero_eq_F, chain_succ]
                simp only [curCh, adrs, wotsAdrs, Nat.zero_add, p])
            (locs := lc) (mem := mA) hszlc
            ⟨fun idx hidx => by rw [getElem?_set!_ne (by omega)],
             hcA, memEqOutside_refl mA _ _, fun _ _ _ _ _ => rfl, hrbA_sk⟩
        rcases hinvB with ⟨hlcB, hcB, hfrB, htmpB, hchB⟩
        have hmB_sz : mB.size = mem.size := by rw [← hfrB.size_eq, ← hfrA.size_eq, hmsz]
        -- 3. Copy ADDR_WOTS_CHAIN -> ADDR_WOTS_TMP + i * n
        obtain ⟨mC, hcp, hmC_sz, hfrC, hrbC⟩ := memCopy_ok (m := mB)
          (dst := ADDR_WOTS_TMP + i * p.n) (src := ADDR_WOTS_CHAIN) (len := p.n)
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hmB_sz ⊢; omega)
          (by have : i * p.n + p.n ≤ p.len * p.n := by
                calc i * p.n + p.n = (i + 1) * p.n := by rw [Nat.succ_mul]
                  _ ≤ p.len * p.n := Nat.mul_le_mul_right p.n hi
              simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hmsz0 hmB_sz ⊢; omega)
        have hdst_le : ADDR_WOTS_TMP + i * p.n + p.n ≤ ADDR_WOTS_CHAIN := by
          have : i * p.n + p.n ≤ p.len * p.n := by
            calc i * p.n + p.n = (i + 1) * p.n := by rw [Nat.succ_mul]
              _ ≤ p.len * p.n := Nat.mul_le_mul_right p.n hi
          simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN]; omega
        have hstep3 : Steps slhDsaModule { stack := [], locals := lcB, mem := mB }
            [u32 ADDR_WOTS_TMP, .localGet 10, .localGet 8, .i32Mul, .i32Add,
             u32 ADDR_WOTS_CHAIN, .localGet 8, .memoryCopy]
            .normal { stack := [], locals := lcB, mem := mC }
            [.copy (ADDR_WOTS_TMP + i * p.n) ADDR_WOTS_CHAIN p.n] := by
          apply step_u32
          apply step_localGet (by rw [hlcB 10 (by omega)]; exact l10)
          apply step_localGet (by rw [hlcB 8 (by omega), hlocs 8 (by omega)]; exact l1_8)
          apply step_i32Mul; rw [bv32_mul]
          apply step_i32Add; rw [bv32_add]
          apply step_u32
          apply step_localGet (by rw [hlcB 8 (by omega), hlocs 8 (by omega)]; exact l1_8)
          exact step_memoryCopy_nat (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdst_le ⊢; omega) (by simp [ADDR_WOTS_CHAIN]) (by omega) hcp (steps_nil _ _)
        have hbody := steps_append (steps_append hstep1 hloopS) hstep3
        have hfrC_wots : MemEqOutside mB mC FULL_SCRATCH_BASE WOTS_SCRATCH_END :=
          memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_WOTS_TMP]; omega) (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hdst_le ⊢; omega) hfrC
        have htmp_mB : readBytes mB ADDR_WOTS_TMP (i * p.n) = (List.range i).flatMap chainEnd := by
          have hmA_tmp : readBytes mA ADDR_WOTS_TMP (i * p.n) = readBytes m ADDR_WOTS_TMP (i * p.n) :=
            hhfA.readBytes_eq (Or.inr (Or.inr (Or.inr ⟨by simp [ADDR_WOTS_TMP, ADDR_HASH_OUT],
              Or.inl (by have : i * p.n ≤ p.len * p.n := Nat.mul_le_mul_right p.n (by omega)
                         simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN]; omega)⟩)))
          have hmB_mA : readBytes mB ADDR_WOTS_TMP (i * p.n) = readBytes mA ADDR_WOTS_TMP (i * p.n) := by
            unfold readBytes; apply List.map_congr_left; intro j hj
            simp only [List.mem_range] at hj
            have hle : i * p.n ≤ p.len * p.n := Nat.mul_le_mul_right p.n (by omega)
            have hlt1 : ADDR_WOTS_TMP + j < mA.size := by
              rw [← hfrA.size_eq, hmsz]; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hmsz0 ⊢; omega
            have hlt2 : ADDR_WOTS_TMP + j < mB.size := by rw [← hfrB.size_eq]; exact hlt1
            simp only [hlt1, hlt2, ↓reduceDIte]
            exact (htmpB (ADDR_WOTS_TMP + j) (by omega) (by omega) hlt1 hlt2).symm
          rw [hmB_mA, hmA_tmp, htmp]
        have htmp_next : readBytes mC ADDR_WOTS_TMP ((i + 1) * p.n) = (List.range (i + 1)).flatMap chainEnd := by
          rw [Nat.succ_mul, readBytes_append, readBytes_frame hfrC (Or.inl (Nat.le_refl _)), htmp_mB,
              hrbC, hchB, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        refine ⟨lcB, mC, by simpa [List.append_assoc] using hbody, hszB, by rw [hlcB 10 (by omega)]; exact l10,
          ?_, hcB.preserve hfrC_wots (Nat.le_refl _),
          memEqOutside_trans hfr (memEqOutside_trans hfrA (memEqOutside_trans hfrB hfrC_wots)),
          htmp_next⟩
        intro idx hidx
        rw [getElem?_set!_ne (by omega), hlcB idx (by omega)]
        exact hlocs idx hidx)
      (locs := locs1) (mem := mem) hsz1
      ⟨fun idx hidx => by rw [getElem?_set!_ne (by omega)],
       hconst, memEqOutside_refl mem _ _, by simp [readBytes]⟩
  rcases hinv2 with ⟨hlc2, hc2, hfr2, htmp2⟩
  have hm2_sz : m2.size = mem.size := hfr2.size_eq.symm
  have hpk_m2 : readBytes m2 pkSeedPtr p.n = pkSeed := by
    rw [readBytes_frame hfr2 (Or.inr hpkBase), hpkBytes]
  -- Final FN_SLH_HASH(WOTS_PK) -> outPtr
  let allTmp := (List.range p.len).flatMap chainEnd
  have hallLen : allTmp.length = p.len * p.n := by
    have hce : ∀ j, (chainEnd j).length = p.n := fun j => by
      apply chain_len hpv _ _ 0 15 pkSeed
      have := f_len hpv pkSeed { Spec.wotsSkAdrs adrs with word2 := j } skSeed
      rw [← prf_eq_f] at this; exact this
    have hfm : ∀ xs : List Nat, (xs.flatMap chainEnd).length = xs.length * p.n := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, hce x, ih, Nat.succ_mul, Nat.add_comm]
    rw [hfm, List.length_range]
  obtain ⟨m3, hcallFin, hhfFin, hrbFin⟩ := H.verified pid 1 pkSeedPtr layer tree Spec.WOTS_PK kp 0 0
    ADDR_WOTS_TMP (p.len * p.n) outPtr m2 pkSeed allTmp
    hpid (Or.inr rfl) hc2
    (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hpkBase ⊢; omega)
    (by omega) hpk32
    (by simp [ADDR_WOTS_TMP, ADDR_HASH_OUT])
    (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hmsz0 hm2_sz ⊢; omega)
    (by simp [ADDR_WOTS_TMP]; omega) (by omega)
    (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at houtBase ⊢; omega)
    (by omega) hout32
    hlayer (by decide) hkp (by decide) (by decide)
    hpkLen hpk_m2 hallLen htmp2
  have htail : Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
      [.localGet 0, u32 1, .localGet 2, .localGet 3, .localGet 4,
       u32 Spec.WOTS_PK, .localGet 5, u32 0, u32 0,
       u32 ADDR_WOTS_TMP, .localGet 9, .localGet 8, .i32Mul, .localGet 6, .call FN_SLH_HASH]
      .normal { stack := [], locals := locs2, mem := m3 }
      (H.trace pid 1 pkSeedPtr ADDR_WOTS_TMP (p.len * p.n) outPtr) := by
    apply step_localGet (by rw [hlc2 0 (by omega)]; exact l1_0)
    apply step_u32
    apply step_localGet (by rw [hlc2 2 (by omega)]; exact l1_2)
    apply step_localGet (by rw [hlc2 3 (by omega)]; exact l1_3)
    apply step_localGet (by rw [hlc2 4 (by omega)]; exact l1_4)
    apply step_u32
    apply step_localGet (by rw [hlc2 5 (by omega)]; exact l1_5)
    apply step_u32; apply step_u32; apply step_u32
    apply step_localGet (by rw [hlc2 9 (by omega)]; exact l1_9)
    apply step_localGet (by rw [hlc2 8 (by omega)]; exact l1_8)
    apply step_i32Mul; rw [bv32_mul]
    apply step_localGet (by rw [hlc2 6 (by omega)]; exact l1_6)
    exact hcallFin [] locs2
  have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem } fnWotsPkGen.body
      .normal { stack := [], locals := locs2, mem := m3 }
      (wotsPkGenTrace H pid skSeedPtr pkSeedPtr outPtr) := by
    have h12 := steps_append hpre hloop
    have h123 := steps_append h12 htail
    simpa [fnWotsPkGen, wotsPkGenTrace, p, List.append_assoc] using h123
  have hfrAll : MemEqOutside2 mem m3 FULL_SCRATCH_BASE WOTS_SCRATCH_END outPtr (outPtr + p.n) :=
    memEqOutside2_trans (memEqOutside_to_2_left hfr2) (hashFrame_to_memEqOutside2_wots hhfFin)
  refine ⟨m3, fun stk locs => steps_call_void (mod := slhDsaModule) (fIdx := FN_WOTS_PK_GEN) (fn := fnWotsPkGen)
    (args := [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 skSeedPtr),
              .i32 (BitVec.ofNat 32 pkSeedPtr), .i32 (BitVec.ofNat 32 layer),
              .i64 tree, .i32 (BitVec.ofNat 32 kp), .i32 (BitVec.ofNat 32 outPtr)])
    hfn (by rfl) (by rfl) (by rfl) (Or.inl rfl) hbody,
    hhfFin.preserve_const hc2, hfrAll, ?_⟩
  rw [hrbFin, slhHashSpec_one_eq_T]
  unfold Spec.wotsPkGen
  have hw15 : (paramOfId pid).w - 1 = 15 := by omega
  simp only [hw15, allTmp, chainEnd, Spec.wotsPkAdrs, Spec.Adrs.setTypeAndClear, adrs, wotsAdrs, p]

/-! ## 5. Proof of `FN_WOTS_SIGN_AND_PK` (`wots_sign_and_pk`) -/

/-- Universal constant-time leakage trace of branchless `FN_WOTS_SIGN_AND_PK`,
completely independent of `msg`, `skSeed`, `pkSeed`, and WOTS digits. -/
def wotsSignAndPkTrace (H : SlhHashContract)
    (pid msgPtr skSeedPtr pkSeedPtr sigOutPtr pkOutPtr : Nat) : List WasmLeak :=
  let p := paramOfId pid
  wotsPreambleTrace pid ++
  wotsDigitsTrace pid msgPtr ADDR_WOTS_DIG ++
  wasmForTrace p.len (fun i =>
    [.load (ADDR_WOTS_DIG + 4 * i) 4] ++
    H.trace pid 0 pkSeedPtr skSeedPtr p.n ADDR_WOTS_CHAIN ++
    [.copy (ADDR_WOTS_CHAIN + 32) ADDR_WOTS_CHAIN p.n] ++
    wasmForTrace 15 (fun _ =>
      H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN ++
      wotsMaskedCopyTrace p.n) ++
    [.copy (sigOutPtr + i * p.n) (ADDR_WOTS_CHAIN + 32) p.n,
     .copy (ADDR_WOTS_TMP + i * p.n) ADDR_WOTS_CHAIN p.n]) ++
  H.trace pid 1 pkSeedPtr ADDR_WOTS_TMP (p.len * p.n) pkOutPtr

theorem fnWotsSignAndPk_verified (H : SlhHashContract)
    (pid msgPtr skSeedPtr pkSeedPtr layer : Nat) (tree : BitVec 64)
    (kp sigOutPtr pkOutPtr : Nat)
    (mem : Mem) (msg skSeed pkSeed : Spec.Bytes)
    (hpid : pid < 12)
    (hconst : SlhConstantsOK mem)
    (hmsgBase : WOTS_SCRATCH_END ≤ msgPtr)
    (hmsgBound : msgPtr + (paramOfId pid).n ≤ mem.size)
    (hmsg32 : msgPtr + (paramOfId pid).n < 2 ^ 32)
    (hskBase : WOTS_SCRATCH_END ≤ skSeedPtr)
    (hskBound : skSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hsk32 : skSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hpkBase : WOTS_SCRATCH_END ≤ pkSeedPtr)
    (hpkBound : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hsigBase : WOTS_SCRATCH_END ≤ sigOutPtr)
    (hsigBound : sigOutPtr + (paramOfId pid).len * (paramOfId pid).n ≤ mem.size)
    (hsig32 : sigOutPtr + (paramOfId pid).len * (paramOfId pid).n < 2 ^ 32)
    (hpkOutBase : WOTS_SCRATCH_END ≤ pkOutPtr)
    (hpkOutBound : pkOutPtr + (paramOfId pid).n ≤ mem.size)
    (hpkOut32 : pkOutPtr + (paramOfId pid).n < 2 ^ 32)
    (hdisjSigSk : sigOutPtr + (paramOfId pid).len * (paramOfId pid).n ≤ skSeedPtr ∨
                  skSeedPtr + (paramOfId pid).n ≤ sigOutPtr)
    (hdisjSigPk : sigOutPtr + (paramOfId pid).len * (paramOfId pid).n ≤ pkSeedPtr ∨
                  pkSeedPtr + (paramOfId pid).n ≤ sigOutPtr)
    (hdisjSigPkOut : sigOutPtr + (paramOfId pid).len * (paramOfId pid).n ≤ pkOutPtr ∨
                     pkOutPtr + (paramOfId pid).n ≤ sigOutPtr)
    (hlayer : layer < 2 ^ 32) (hkp : kp < 2 ^ 32)
    (hmsgLen : msg.length = (paramOfId pid).n)
    (hmsgBytes : readBytes mem msgPtr (paramOfId pid).n = msg)
    (hskLen : skSeed.length = (paramOfId pid).n)
    (hskBytes : readBytes mem skSeedPtr (paramOfId pid).n = skSeed)
    (hpkLen : pkSeed.length = (paramOfId pid).n)
    (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 pkOutPtr) :: .i32 (BitVec.ofNat 32 sigOutPtr) ::
                   .i32 (BitVec.ofNat 32 kp) :: .i64 tree ::
                   .i32 (BitVec.ofNat 32 layer) :: .i32 (BitVec.ofNat 32 pkSeedPtr) ::
                   .i32 (BitVec.ofNat 32 skSeedPtr) :: .i32 (BitVec.ofNat 32 msgPtr) ::
                   .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_WOTS_SIGN_AND_PK] .normal { stack := stk, locals := locs, mem := mem' }
        (wotsSignAndPkTrace H pid msgPtr skSeedPtr pkSeedPtr sigOutPtr pkOutPtr)) ∧
      SlhConstantsOK mem' ∧
      MemEqOutside3 mem mem' FULL_SCRATCH_BASE WOTS_SCRATCH_END
        sigOutPtr (sigOutPtr + (paramOfId pid).len * (paramOfId pid).n)
        pkOutPtr (pkOutPtr + (paramOfId pid).n) ∧
      readBytes mem' sigOutPtr ((paramOfId pid).len * (paramOfId pid).n) =
        Spec.wotsSign (paramOfId pid) msg skSeed pkSeed (wotsAdrs layer tree.toNat kp) ∧
      readBytes mem' pkOutPtr (paramOfId pid).n =
        Spec.wotsPkGen (paramOfId pid) skSeed pkSeed (wotsAdrs layer tree.toNat kp) := by
  have hfn : slhDsaModule.funcs[FN_WOTS_SIGN_AND_PK]? = some fnWotsSignAndPk := rfl
  have hwp := paramOfId_wots_props hpid
  let p := paramOfId pid
  have hpn_eq : p.n = (paramOfId pid).n := rfl
  have hplen_eq : p.len = (paramOfId pid).len := rfl
  have hprod_eq : p.len * p.n = (paramOfId pid).len * (paramOfId pid).n := rfl
  have hpv : p.Valid := hwp.1
  have hpw : p.w = 16 := hwp.2.2.1
  have hpn32 : p.n ≤ 32 := hwp.2.2.2.2.2.2.2.1
  have hplen67 : p.len ≤ 67 := hwp.2.2.2.2.2.2.2.2.1
  have hprod : p.len * p.n ≤ 2144 := hwp.2.2.2.2.2.2.2.2.2
  have hmsz0 : WOTS_SCRATCH_END ≤ mem.size := by
    have := hconst.2.1; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, IO_END] at this ⊢; omega
  let adrs := wotsAdrs layer tree.toNat kp
  let digits := Spec.wotsDigits p msg
  let sigBlock (i : Nat) : Spec.Bytes :=
    let sk := Spec.PRF p pkSeed skSeed { Spec.wotsSkAdrs adrs with word2 := i }
    Spec.chain p sk 0 digits[i]! pkSeed { adrs with word2 := i }
  let pkBlock (i : Nat) : Spec.Bytes :=
    let sk := Spec.PRF p pkSeed skSeed { Spec.wotsSkAdrs adrs with word2 := i }
    Spec.chain p sk 0 15 pkSeed { adrs with word2 := i }
  let initLocs : Array Val :=
    ([Val.i32 (BitVec.ofNat 32 pid), Val.i32 (BitVec.ofNat 32 msgPtr),
      Val.i32 (BitVec.ofNat 32 skSeedPtr), Val.i32 (BitVec.ofNat 32 pkSeedPtr),
      Val.i32 (BitVec.ofNat 32 layer), Val.i64 tree, Val.i32 (BitVec.ofNat 32 kp),
      Val.i32 (BitVec.ofNat 32 sigOutPtr), Val.i32 (BitVec.ofNat 32 pkOutPtr)] ++
     fnWotsSignAndPk.locals.map defaultVal).toArray
  have hsz0 : initLocs.size = 18 := rfl
  have hpre := steps_wots_preamble (pid := pid) (pBaseLoc := 9) (nLoc := 10) (lenLoc := 11)
    (locs := initLocs) (mem := mem) hpid hconst rfl (by omega) (by omega) (by omega) (by omega)
  let locs1a := initLocs.set! 9 (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))
  let locs1b := locs1a.set! 10 (.i32 (BitVec.ofNat 32 p.n))
  let locs1 := locs1b.set! 11 (.i32 (BitVec.ofNat 32 p.len))
  have hsz1 : locs1.size = 18 := by simp [locs1, locs1b, locs1a, hsz0]
  have l1_0 : locs1[0]? = some (.i32 (BitVec.ofNat 32 pid)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_1 : locs1[1]? = some (.i32 (BitVec.ofNat 32 msgPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_2 : locs1[2]? = some (.i32 (BitVec.ofNat 32 skSeedPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_3 : locs1[3]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_4 : locs1[4]? = some (.i32 (BitVec.ofNat 32 layer)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_5 : locs1[5]? = some (.i64 tree) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_6 : locs1[6]? = some (.i32 (BitVec.ofNat 32 kp)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_7 : locs1[7]? = some (.i32 (BitVec.ofNat 32 sigOutPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_8 : locs1[8]? = some (.i32 (BitVec.ofNat 32 pkOutPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_10 : locs1[10]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
    simp only [locs1, locs1b, locs1a]; rw [getElem?_set!_ne (by omega), getElem?_set!_eq (by simp [hsz0])]
  have l1_11 : locs1[11]? = some (.i32 (BitVec.ofNat 32 p.len)) := by
    simp only [locs1, locs1b, locs1a]; rw [getElem?_set!_eq (by simp [hsz0])]
  -- Step 1: FN_WOTS_DIGITS(pid, msgPtr, ADDR_WOTS_DIG)
  obtain ⟨m1, hcallDig, hszm1, hfrDig, hdigs⟩ := fnWotsDigits_verified pid msgPtr ADDR_WOTS_DIG mem msg
    hpid hconst hmsgLen hmsgBytes hmsgBound hmsg32
    (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_DIG] at hmsz0 ⊢; omega)
    (by simp [ADDR_WOTS_DIG]; omega)
    (Or.inr (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_DIG] at hmsgBase ⊢; omega))
    (Or.inl (by simp [ADDR_WOTS_DIG, ADDR_WOTS_CHAIN]; omega))
  have hfr1 : MemEqOutside mem m1 FULL_SCRATCH_BASE WOTS_SCRATCH_END := by
    refine ⟨hfrDig.size_eq, fun k hk h1 h2 => ?_⟩
    exact hfrDig.eq_out k
      (by simp [FULL_SCRATCH_BASE, WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hk ⊢; omega)
      (by simp [FULL_SCRATCH_BASE, WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_DIG] at hk ⊢; omega) h1 h2
  have hc1 : SlhConstantsOK m1 := hconst.preserve hfr1 (Nat.le_refl _)
  have hdigStep : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
      [.localGet 0, .localGet 1, u32 ADDR_WOTS_DIG, .call FN_WOTS_DIGITS]
      .normal { stack := [], locals := locs1, mem := m1 }
      (wotsDigitsTrace pid msgPtr ADDR_WOTS_DIG) := by
    apply step_localGet l1_0; apply step_localGet l1_1; apply step_u32
    exact hcallDig [] locs1
  -- Step 2: Outer loop over i in [0 .. p.len)
  let Inv : Nat → Array Val → Mem → Prop := fun i lc m =>
    (∀ idx, idx < 12 → lc[idx]? = locs1[idx]?) ∧
    SlhConstantsOK m ∧
    MemEqOutside2 m1 m FULL_SCRATCH_BASE WOTS_SCRATCH_END sigOutPtr (sigOutPtr + p.len * p.n) ∧
    (∀ k, (hk : k < p.len) →
      memLoad32LE m (ADDR_WOTS_DIG + 4 * k) =
        .ok (BitVec.ofNat 32 (digits[k]'(by rw [wotsDigits_len hpid]; exact hk)))) ∧
    readBytes m sigOutPtr (i * p.n) = (List.range i).flatMap sigBlock ∧
    readBytes m ADDR_WOTS_TMP (i * p.n) = (List.range i).flatMap pkBlock
  obtain ⟨locs2, m2, hloop, hsz2, _, hinv2⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 12) (n := p.len) (nLocals := 18) (stk := [])
      (by omega) (by omega)
      (fun i =>
        [.load (ADDR_WOTS_DIG + 4 * i) 4] ++
        H.trace pid 0 pkSeedPtr skSeedPtr p.n ADDR_WOTS_CHAIN ++
        [.copy (ADDR_WOTS_CHAIN + 32) ADDR_WOTS_CHAIN p.n] ++
        wasmForTrace 15 (fun _ =>
          H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN ++
          wotsMaskedCopyTrace p.n) ++
        [.copy (sigOutPtr + i * p.n) (ADDR_WOTS_CHAIN + 32) p.n,
         .copy (ADDR_WOTS_TMP + i * p.n) ADDR_WOTS_CHAIN p.n])
      Inv
      (fun _ _ lc _ hinv _ => by
        apply step_localGet (by rw [hinv.1 11 (by omega)]; exact l1_11)
        exact steps_nil _ _)
      (fun i hi lc m hinv hszlc l12 => by
        rcases hinv with ⟨hlocs, hc, hfr, hdigM, hsigM, htmpM⟩
        have hfrTot : MemEqOutside2 mem m FULL_SCRATCH_BASE WOTS_SCRATCH_END sigOutPtr (sigOutPtr + p.len * p.n) :=
          memEqOutside2_trans (memEqOutside_to_2_left hfr1) hfr
        have hmsz : m.size = mem.size := hfrTot.size_eq.symm
        have hsk_m : readBytes m skSeedPtr p.n = skSeed := by
          rw [readBytes_frame2 hfrTot (Or.inr hskBase) (hdisjSigSk.elim Or.inr Or.inl), hskBytes]
        have hpk_m : readBytes m pkSeedPtr p.n = pkSeed := by
          rw [readBytes_frame2 hfrTot (Or.inr hpkBase) (hdisjSigPk.elim Or.inr Or.inl), hpkBytes]
        let di : Nat := digits[i]'(by rw [wotsDigits_len hpid]; exact hi)
        have hdi_lt : di < 16 := wotsDigits_getElem_lt hpid msg i hi
        have hdi_bang : digits[i]! = di := by
          simp [di, getElem!_pos digits i (by rw [wotsDigits_len hpid]; exact hi)]
        -- 2a. Load d, call WOTS_PRF -> ADDR_WOTS_CHAIN, copy -> ADDR_WOTS_CHAIN + 32
        let sk := Spec.PRF p pkSeed skSeed { Spec.wotsSkAdrs adrs with word2 := i }
        obtain ⟨mA, hcallA, hhfA, hrbA⟩ := H.verified pid 0 pkSeedPtr layer tree Spec.WOTS_PRF kp i 0
          skSeedPtr p.n ADDR_WOTS_CHAIN m pkSeed skSeed
          hpid (Or.inl rfl) hc
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hpkBase ⊢; omega)
          (by omega) hpk32
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hskBase ⊢; omega)
          (by omega) hsk32 (by omega)
          (by simp [ADDR_WOTS_CHAIN, ADDR_HASH_OUT])
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hmsz ⊢; omega)
          (by simp [ADDR_WOTS_CHAIN]; omega)
          hlayer (by decide) hkp (by omega) (by omega)
          hpkLen hpk_m hskLen hsk_m
        have hrbA_sk : readBytes mA ADDR_WOTS_CHAIN p.n = sk := by
          rw [hrbA, slhHashSpec_zero_eq_F, ← prf_eq_f]; rfl
        have hsk_len : sk.length = p.n := by
          have := slhHashSpec_len (p := p) (isHT := 0) (layer := layer) (tree := tree.toNat)
            (typ := Spec.WOTS_PRF) (kp := kp) (w2 := i) (w3 := 0) (pkSeed := pkSeed) (msg := skSeed) hpv
          rw [slhHashSpec_zero_eq_F, ← prf_eq_f] at this; exact this
        have hcA : SlhConstantsOK mA := hhfA.preserve_const hc
        have hfrA : MemEqOutside m mA FULL_SCRATCH_BASE WOTS_SCRATCH_END :=
          hashFrame_to_memEqOutside_wots hhfA (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN]; omega)
        obtain ⟨mB, hcpB, hmB_sz, hfrB, hrbB⟩ := memCopy_ok (m := mA)
          (dst := ADDR_WOTS_CHAIN + 32) (src := ADDR_WOTS_CHAIN) (len := p.n)
          (by rw [← hhfA.1, hmsz]; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 ⊢; omega)
          (by rw [← hhfA.1, hmsz]; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 ⊢; omega)
        have hfrB_wots : MemEqOutside mA mB FULL_SCRATCH_BASE WOTS_SCRATCH_END :=
          memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_WOTS_CHAIN])
            (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN]; omega) hfrB
        have hcB : SlhConstantsOK mB := hcA.preserve hfrB_wots (Nat.le_refl _)
        let lc1 := lc.set! 14 (.i32 (BitVec.ofNat 32 di))
        have hszlc1 : lc1.size = 18 := by simp [lc1, hszlc]
        have hdigAddr : ADDR_WOTS_DIG + 4 * i < 2 ^ 32 := by simp [ADDR_WOTS_DIG]; omega
        have hdigLoad : memLoad32LE m (ADDR_WOTS_DIG + 4 * i) = .ok (BitVec.ofNat 32 di) := hdigM i hi
        have hstepA : Steps slhDsaModule { stack := [], locals := lc, mem := m }
            [u32 ADDR_WOTS_DIG, .localGet 12, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet 14,
             .localGet 0, u32 0, .localGet 3, .localGet 4, .localGet 5,
             u32 Spec.WOTS_PRF, .localGet 6, .localGet 12, u32 0,
             .localGet 2, .localGet 10, u32 ADDR_WOTS_CHAIN, .call FN_SLH_HASH,
             u32 (ADDR_WOTS_CHAIN + 32), u32 ADDR_WOTS_CHAIN, .localGet 10, .memoryCopy]
            .normal { stack := [], locals := lc1, mem := mB }
            ([.load (ADDR_WOTS_DIG + 4 * i) 4] ++
             H.trace pid 0 pkSeedPtr skSeedPtr p.n ADDR_WOTS_CHAIN ++
             [.copy (ADDR_WOTS_CHAIN + 32) ADDR_WOTS_CHAIN p.n]) := by
          apply step_u32; apply step_localGet l12; apply step_u32; apply step_i32Mul
          rw [bv32_mul, show i * 4 = 4 * i by omega]
          apply step_i32Add; rw [bv32_add]
          apply step_i32Load0 hdigAddr hdigLoad
          apply step_localSet (by omega)
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hlocs 0 (by omega)]; exact l1_0)
          apply step_u32
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hlocs 3 (by omega)]; exact l1_3)
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hlocs 4 (by omega)]; exact l1_4)
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hlocs 5 (by omega)]; exact l1_5)
          apply step_u32
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hlocs 6 (by omega)]; exact l1_6)
          apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact l12)
          apply step_u32
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hlocs 2 (by omega)]; exact l1_2)
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hlocs 10 (by omega)]; exact l1_10)
          apply step_u32
          have hcA_step := hcallA [] lc1
          have hcp_step : Steps slhDsaModule { stack := [], locals := lc1, mem := mA }
              [u32 (ADDR_WOTS_CHAIN + 32), u32 ADDR_WOTS_CHAIN, .localGet 10, .memoryCopy]
              .normal { stack := [], locals := lc1, mem := mB }
              [.copy (ADDR_WOTS_CHAIN + 32) ADDR_WOTS_CHAIN p.n] := by
            apply step_u32; apply step_u32
            apply step_localGet (by simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 10 (by omega)]; exact l1_10)
            exact step_memoryCopy_nat (by simp [ADDR_WOTS_CHAIN]) (by simp [ADDR_WOTS_CHAIN]) (by omega) hcpB (steps_nil _ _)
          exact steps_append hcA_step hcp_step
        -- 2b. Inner branchless 15-step chain loop
        let slotVal (s : Nat) : Spec.Bytes :=
          if di ≤ s then Spec.chain p sk 0 di pkSeed { adrs with word2 := i } else sk
        let InvS : Nat → Array Val → Mem → Prop := fun s lcs ms =>
          (∀ idx, idx < 13 → lcs[idx]? = lc1[idx]?) ∧
          lcs[14]? = some (.i32 (BitVec.ofNat 32 di)) ∧
          SlhConstantsOK ms ∧
          MemEqOutside mB ms FULL_SCRATCH_BASE WOTS_SCRATCH_END ∧
          (∀ k, ADDR_WOTS_DIG ≤ k → k < ADDR_WOTS_CHAIN →
            ∀ (h1 : k < mB.size) (h2 : k < ms.size), mB[k]'h1 = ms[k]'h2) ∧
          readBytes ms ADDR_WOTS_CHAIN p.n = Spec.chain p sk 0 s pkSeed { adrs with word2 := i } ∧
          readBytes ms (ADDR_WOTS_CHAIN + 32) p.n = slotVal s
        obtain ⟨lcC, mC, hloopS, hszC, _, hinvC⟩ :=
          steps_wasmFor_explicit (mod := slhDsaModule) (idx := 13) (n := 15) (nLocals := 18) (stk := [])
            (by decide) (by omega)
            (fun _ => H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN ++ wotsMaskedCopyTrace p.n)
            InvS
            (fun _ _ _ _ _ _ => steps_bound_const _ _ _ _ _)
            (fun s hs lcs ms hinvs hszs l13 => by
              rcases hinvs with ⟨hlcs, l14s, hcs, hfrs, hpresS, hchS, hslS⟩
              have hms_sz : ms.size = mem.size := by
                rw [← hfrs.size_eq, hmB_sz, ← hhfA.1, hmsz]
              have hfr_to_ms : MemEqOutside2 mem ms FULL_SCRATCH_BASE WOTS_SCRATCH_END sigOutPtr (sigOutPtr + p.len * p.n) :=
                memEqOutside2_trans hfrTot (memEqOutside_to_2_left (memEqOutside_trans hfrA (memEqOutside_trans hfrB_wots hfrs)))
              have hpk_ms : readBytes ms pkSeedPtr p.n = pkSeed := by
                rw [readBytes_frame2 hfr_to_ms (Or.inr hpkBase) (hdisjSigPk.elim Or.inr Or.inl), hpkBytes]
              let curCh := Spec.chain p sk 0 s pkSeed { adrs with word2 := i }
              have hcurLen : curCh.length = p.n := chain_len hpv sk hsk_len 0 s pkSeed { adrs with word2 := i }
              obtain ⟨ms1, hcallS, hhfS, hrbS⟩ := H.verified pid 0 pkSeedPtr layer tree Spec.WOTS_HASH kp i s
                ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN ms pkSeed curCh
                hpid (Or.inl rfl) hcs
                (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hpkBase ⊢; omega)
                (by omega) hpk32
                (by simp [ADDR_WOTS_CHAIN, ADDR_HASH_OUT])
                (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hms_sz ⊢; omega)
                (by simp [ADDR_WOTS_CHAIN]; omega) (by omega)
                (by simp [ADDR_WOTS_CHAIN, ADDR_HASH_OUT])
                (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hms_sz ⊢; omega)
                (by simp [ADDR_WOTS_CHAIN]; omega)
                hlayer (by decide) hkp (by omega) (by omega)
                hpkLen hpk_ms hcurLen hchS
              let nextCh := Spec.chain p sk 0 (s + 1) pkSeed { adrs with word2 := i }
              have hrbS_next : readBytes ms1 ADDR_WOTS_CHAIN p.n = nextCh := by
                change readBytes ms1 ADDR_WOTS_CHAIN (paramOfId pid).n = nextCh
                rw [hrbS, slhHashSpec_zero_eq_F]
                simp only [nextCh, chain_succ, curCh, adrs, wotsAdrs, Nat.zero_add, p]
              have hnextLen : nextCh.length = p.n := chain_len hpv sk hsk_len 0 (s + 1) pkSeed { adrs with word2 := i }
              have hsl1 : readBytes ms1 (ADDR_WOTS_CHAIN + 32) p.n = slotVal s := by
                rw [hhfS.readBytes_eq (Or.inr (Or.inr (Or.inr ⟨by simp [ADDR_WOTS_CHAIN, ADDR_HASH_OUT], Or.inr (by omega)⟩))), hslS]
              have hslLen : (slotVal s).length = p.n := by
                dsimp only [slotVal]; split
                · exact chain_len hpv sk hsk_len 0 di pkSeed _
                · exact hsk_len
              let cond : Bool := decide (s + 1 = di)
              have hmaskEq : 0#32 - (if BitVec.ofNat 32 (s + 1) == BitVec.ofNat 32 di then 1#32 else 0#32) =
                  if cond then 0#32 - 1#32 else 0#32 := by
                have hbeq : (BitVec.ofNat 32 (s + 1) == BitVec.ofNat 32 di) = cond := by
                  by_cases h : s + 1 = di
                  · simp [cond, h]
                  · have hne : BitVec.ofNat 32 (s + 1) ≠ BitVec.ofNat 32 di := by
                      intro heq; have := congrArg BitVec.toNat heq
                      rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by omega)] at this; exact h this
                    simp [cond, h, hne]
                rw [hbeq]
                cases cond <;> simp
              let lcs1 := lcs.set! 15 (.i32 (if cond then 0#32 - 1#32 else 0#32))
              have hstepS1 : Steps slhDsaModule { stack := [], locals := lcs, mem := ms }
                  [.localGet 0, u32 0, .localGet 3, .localGet 4, .localGet 5,
                   u32 Spec.WOTS_HASH, .localGet 6, .localGet 12, .localGet 13,
                   u32 ADDR_WOTS_CHAIN, .localGet 10, u32 ADDR_WOTS_CHAIN, .call FN_SLH_HASH,
                   u32 0, .localGet 13, u32 1, .i32Add, .localGet 14, .i32Eq, .i32Sub, .localSet 15]
                  .normal { stack := [], locals := lcs1, mem := ms1 }
                  (H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN) := by
                apply step_localGet (by rw [hlcs 0 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 0 (by omega)]; exact l1_0)
                apply step_u32
                apply step_localGet (by rw [hlcs 3 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 3 (by omega)]; exact l1_3)
                apply step_localGet (by rw [hlcs 4 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 4 (by omega)]; exact l1_4)
                apply step_localGet (by rw [hlcs 5 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 5 (by omega)]; exact l1_5)
                apply step_u32
                apply step_localGet (by rw [hlcs 6 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 6 (by omega)]; exact l1_6)
                apply step_localGet (by rw [hlcs 12 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega)]; exact l12)
                apply step_localGet l13
                apply step_u32
                apply step_localGet (by rw [hlcs 10 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 10 (by omega)]; exact l1_10)
                apply step_u32
                have hcall := hcallS [] lcs
                have hmaskStep : Steps slhDsaModule { stack := [], locals := lcs, mem := ms1 }
                    [u32 0, .localGet 13, u32 1, .i32Add, .localGet 14, .i32Eq, .i32Sub, .localSet 15]
                    .normal { stack := [], locals := lcs1, mem := ms1 } [] := by
                  apply step_u32; apply step_localGet l13; apply step_u32; apply step_i32Add; rw [bv32_add]
                  apply step_localGet l14s; apply step_i32Eq; apply step_i32Sub
                  rw [show BitVec.ofNat 32 0 = 0#32 from rfl, hmaskEq]
                  exact step_localSet (by omega) (steps_nil _ _)
                exact steps_append_right0 hcall hmaskStep
              obtain ⟨lcs2, ms2, hmc, hszs2, hlcs2, hfrMC, hsl2⟩ :=
                steps_wots_masked_copy (n := p.n) (cond := cond) (locs := lcs1) (mem := ms1)
                  (curBytes := nextCh) (slotBytes := slotVal s)
                  hpn32 (by rw [← hhfS.1, hms_sz]; exact hmsz0)
                  hnextLen hrbS_next hslLen hsl1
                  (by simp [lcs1, hszs])
                  (by simp only [lcs1]; rw [getElem?_set!_ne (by omega), hlcs 10 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 10 (by omega)]; exact l1_10)
                  (by simp only [lcs1]; rw [getElem?_set!_eq (by omega)])
              have hfrS_wots : MemEqOutside ms ms1 FULL_SCRATCH_BASE WOTS_SCRATCH_END :=
                hashFrame_to_memEqOutside_wots hhfS (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN]; omega)
              have hfrMC_wots : MemEqOutside ms1 ms2 FULL_SCRATCH_BASE WOTS_SCRATCH_END :=
                memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_WOTS_CHAIN])
                  (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN]; omega) hfrMC
              have hsl2_eq : readBytes ms2 (ADDR_WOTS_CHAIN + 32) p.n = slotVal (s + 1) := by
                rw [hsl2]
                by_cases hcond : s + 1 = di
                · simp only [cond, hcond, decide_true, ↓reduceIte, slotVal, Nat.le_refl, nextCh]
                · simp only [cond, hcond, decide_false, Bool.false_eq_true, ↓reduceIte, slotVal]
                  by_cases hle : di ≤ s
                  · simp [hle, show di ≤ s + 1 by omega]
                  · simp [hle, show ¬(di ≤ s + 1) by omega]
              refine ⟨lcs2, ms2, steps_append hstepS1 hmc, hszs2,
                by rw [hlcs2 13 (by omega)]; simp only [lcs1]; rw [getElem?_set!_ne (by omega)]; exact l13,
                ?_, ?_, (hhfS.preserve_const hcs).preserve hfrMC_wots (Nat.le_refl _),
                memEqOutside_trans hfrs (memEqOutside_trans hfrS_wots hfrMC_wots),
                ?_, ?_, hsl2_eq⟩
              · intro idx hidx
                rw [getElem?_set!_ne (by omega), hlcs2 idx (by omega)]
                simp only [lcs1]; rw [getElem?_set!_ne (by omega)]; exact hlcs idx hidx
              · rw [getElem?_set!_ne (by omega), hlcs2 14 (by omega)]
                simp only [lcs1]; rw [getElem?_set!_ne (by omega)]; exact l14s
              · intro k hk1 hk2 h1 h2
                have hsz_ms : ms.size = mB.size := hfrs.size_eq.symm
                have hsz_ms1 : ms1.size = mB.size := by rw [← hhfS.1, hsz_ms]
                have e1 := hpresS k hk1 hk2 h1 (by omega)
                have e2 := hhfS.2 k (Or.inr (Or.inr (Or.inr ⟨by simp [ADDR_WOTS_DIG, ADDR_HASH_OUT] at hk1 ⊢; omega, Or.inl hk2⟩))) (by omega) (by omega)
                have e3 := hfrMC.eq_out k (Or.inl (by omega)) (by omega) h2
                exact (e1.trans e2).trans e3
              · rw [readBytes_frame hfrMC (Or.inl (by omega)), hrbS_next])
            (locs := lc1) (mem := mB) hszlc1
            ⟨fun idx hidx => by rw [getElem?_set!_ne (by omega)],
             by rw [getElem?_set!_ne (by omega)]; simp only [lc1]; rw [getElem?_set!_eq (by omega)],
             hcB, memEqOutside_refl mB _ _, fun _ _ _ _ _ => rfl,
             by rw [readBytes_frame hfrB (Or.inl (by omega)), hrbA_sk]; rfl,
             by rw [hrbB, hrbA_sk]
                by_cases hdi0 : di = 0
                · simp [slotVal, hdi0, chain_zero]
                · simp [slotVal, show ¬(di ≤ 0) by omega]⟩
        rcases hinvC with ⟨hlcC, _, hcC, hfrC, hpresC, hchC, hslC⟩
        have hslC_sig : readBytes mC (ADDR_WOTS_CHAIN + 32) p.n = sigBlock i := by
          rw [hslC]; simp only [slotVal, show di ≤ 15 by omega, ↓reduceIte, sigBlock, hdi_bang, sk]
        have hmC_sz : mC.size = mem.size := by rw [← hfrC.size_eq, hmB_sz, ← hhfA.1, hmsz]
        -- 2c. Copy sigSlot -> sigOutPtr + i * n, and cur -> ADDR_WOTS_TMP + i * n
        have hipn_le : i * p.n + p.n ≤ p.len * p.n := by
          calc i * p.n + p.n = (i + 1) * p.n := by rw [Nat.succ_mul]
            _ ≤ p.len * p.n := Nat.mul_le_mul_right p.n hi
        obtain ⟨mD, hcpD, hmD_sz, hfrD, hrbD⟩ := memCopy_ok (m := mC)
          (dst := sigOutPtr + i * p.n) (src := ADDR_WOTS_CHAIN + 32) (len := p.n)
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hmC_sz ⊢; omega)
          (by omega)
        obtain ⟨mE, hcpE, hmE_sz, hfrE, hrbE⟩ := memCopy_ok (m := mD)
          (dst := ADDR_WOTS_TMP + i * p.n) (src := ADDR_WOTS_CHAIN) (len := p.n)
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hmC_sz hmD_sz ⊢; omega)
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hmsz0 hmC_sz hmD_sz ⊢; omega)
        have hstepTail : Steps slhDsaModule { stack := [], locals := lcC, mem := mC }
            [.localGet 7, .localGet 12, .localGet 10, .i32Mul, .i32Add,
             u32 (ADDR_WOTS_CHAIN + 32), .localGet 10, .memoryCopy,
             u32 ADDR_WOTS_TMP, .localGet 12, .localGet 10, .i32Mul, .i32Add,
             u32 ADDR_WOTS_CHAIN, .localGet 10, .memoryCopy]
            .normal { stack := [], locals := lcC, mem := mE }
            [.copy (sigOutPtr + i * p.n) (ADDR_WOTS_CHAIN + 32) p.n,
             .copy (ADDR_WOTS_TMP + i * p.n) ADDR_WOTS_CHAIN p.n] := by
          have l7C : lcC[7]? = some (.i32 (BitVec.ofNat 32 sigOutPtr)) := by
            rw [hlcC 7 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 7 (by omega)]; exact l1_7
          have l10C : lcC[10]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
            rw [hlcC 10 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 10 (by omega)]; exact l1_10
          have l12C : lcC[12]? = some (.i32 (BitVec.ofNat 32 i)) := by
            rw [hlcC 12 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega)]; exact l12
          apply step_localGet l7C; apply step_localGet l12C; apply step_localGet l10C
          apply step_i32Mul; rw [bv32_mul]; apply step_i32Add; rw [bv32_add]
          apply step_u32; apply step_localGet l10C
          apply step_memoryCopy_nat (by omega) (by simp [ADDR_WOTS_CHAIN]) (by omega) hcpD
          apply step_u32; apply step_localGet l12C; apply step_localGet l10C
          apply step_i32Mul; rw [bv32_mul]; apply step_i32Add; rw [bv32_add]
          apply step_u32; apply step_localGet l10C
          exact step_memoryCopy_nat (by simp [ADDR_WOTS_TMP]; omega) (by simp [ADDR_WOTS_CHAIN]) (by omega) hcpE (steps_nil _ _)
        have hfrD2 : MemEqOutside2 mC mD FULL_SCRATCH_BASE WOTS_SCRATCH_END sigOutPtr (sigOutPtr + p.len * p.n) :=
          memEqOutside_to_2_right (memEqOutside_mono (by omega) (by omega) hfrD)
        have hfrE_wots : MemEqOutside mD mE FULL_SCRATCH_BASE WOTS_SCRATCH_END :=
          memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_WOTS_TMP]; omega)
            (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP]; omega) hfrE
        have hfrStep : MemEqOutside2 m mE FULL_SCRATCH_BASE WOTS_SCRATCH_END sigOutPtr (sigOutPtr + p.len * p.n) :=
          memEqOutside2_trans (memEqOutside_to_2_left (memEqOutside_trans hfrA (memEqOutside_trans hfrB_wots hfrC)))
            (memEqOutside2_trans hfrD2 (memEqOutside_to_2_left hfrE_wots))
        have hdigE : ∀ k, (hk : k < p.len) →
            memLoad32LE mE (ADDR_WOTS_DIG + 4 * k) =
              .ok (BitVec.ofNat 32 (digits[k]'(by rw [wotsDigits_len hpid]; exact hk))) := by
          intro k hk
          have hdig_lt_tmp : ADDR_WOTS_DIG + 4 * k + 4 ≤ ADDR_WOTS_TMP := by
            simp [ADDR_WOTS_DIG, ADDR_WOTS_TMP]; omega
          rw [memLoad32LE_frame hfrE (Or.inl (by omega)),
              memLoad32LE_frame hfrD (Or.inl (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hsigBase hdig_lt_tmp ⊢; omega))]
          have hC_B : memLoad32LE mC (ADDR_WOTS_DIG + 4 * k) = memLoad32LE mB (ADDR_WOTS_DIG + 4 * k) := by
            unfold memLoad32LE
            have h1 : ADDR_WOTS_DIG + 4 * k + 4 ≤ mB.size := by
              rw [hmB_sz, ← hhfA.1, hmsz]; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hmsz0 hdig_lt_tmp ⊢; omega
            have h2 : ADDR_WOTS_DIG + 4 * k + 4 ≤ mC.size := by rw [← hfrC.size_eq]; exact h1
            simp only [h1, h2, ↓reduceDIte]
            have e0 := hpresC (ADDR_WOTS_DIG + 4 * k) (by omega) (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdig_lt_tmp ⊢; omega) (by omega) (by omega)
            have e1 := hpresC (ADDR_WOTS_DIG + 4 * k + 1) (by omega) (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdig_lt_tmp ⊢; omega) (by omega) (by omega)
            have e2 := hpresC (ADDR_WOTS_DIG + 4 * k + 2) (by omega) (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdig_lt_tmp ⊢; omega) (by omega) (by omega)
            have e3 := hpresC (ADDR_WOTS_DIG + 4 * k + 3) (by omega) (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdig_lt_tmp ⊢; omega) (by omega) (by omega)
            rw [← e0, ← e1, ← e2, ← e3]
          rw [hC_B, memLoad32LE_frame hfrB (Or.inl (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdig_lt_tmp ⊢; omega)),
              hhfA.memLoad32LE_eq ⟨by simp [ADDR_WOTS_DIG, ADDR_HASH_OUT]; omega, Or.inl (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdig_lt_tmp ⊢; omega)⟩]
          exact hdigM k hk
        have hsig_next : readBytes mE sigOutPtr ((i + 1) * p.n) = (List.range (i + 1)).flatMap sigBlock := by
          rw [Nat.succ_mul, readBytes_append,
              readBytes_frame hfrE (Or.inr (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hsigBase ⊢; omega)),
              readBytes_frame hfrD (Or.inl (Nat.le_refl _)),
              readBytes_frame (memEqOutside_trans hfrA (memEqOutside_trans hfrB_wots hfrC)) (Or.inr hsigBase),
              hsigM,
              readBytes_frame hfrE (Or.inr (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hsigBase ⊢; omega)),
              hrbD, hslC_sig, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have htmp_next : readBytes mE ADDR_WOTS_TMP ((i + 1) * p.n) = (List.range (i + 1)).flatMap pkBlock := by
          have htmp_mC : readBytes mC ADDR_WOTS_TMP (i * p.n) = (List.range i).flatMap pkBlock := by
            have hA : readBytes mA ADDR_WOTS_TMP (i * p.n) = readBytes m ADDR_WOTS_TMP (i * p.n) :=
              hhfA.readBytes_eq (Or.inr (Or.inr (Or.inr ⟨by simp [ADDR_WOTS_TMP, ADDR_HASH_OUT],
                Or.inl (by have : i * p.n ≤ p.len * p.n := Nat.mul_le_mul_right p.n (by omega)
                           simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN]; omega)⟩)))
            have hB : readBytes mB ADDR_WOTS_TMP (i * p.n) = readBytes mA ADDR_WOTS_TMP (i * p.n) :=
              readBytes_frame hfrB (Or.inl (by have : i * p.n ≤ p.len * p.n := Nat.mul_le_mul_right p.n (by omega)
                                               simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN]; omega))
            have hC : readBytes mC ADDR_WOTS_TMP (i * p.n) = readBytes mB ADDR_WOTS_TMP (i * p.n) := by
              unfold readBytes; apply List.map_congr_left; intro j hj
              simp only [List.mem_range] at hj
              have hle : i * p.n ≤ p.len * p.n := Nat.mul_le_mul_right p.n (by omega)
              have hlt1 : ADDR_WOTS_TMP + j < mB.size := by
                rw [hmB_sz, ← hhfA.1, hmsz]; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hmsz0 ⊢; omega
              have hlt2 : ADDR_WOTS_TMP + j < mC.size := by rw [← hfrC.size_eq]; exact hlt1
              simp only [hlt1, hlt2, ↓reduceDIte]
              exact (hpresC (ADDR_WOTS_TMP + j) (by simp [ADDR_WOTS_DIG, ADDR_WOTS_TMP]; omega)
                (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN]; omega) hlt1 hlt2).symm
            rw [hC, hB, hA, htmpM]
          rw [Nat.succ_mul, readBytes_append, readBytes_frame hfrE (Or.inl (Nat.le_refl _)),
              readBytes_frame hfrD (Or.inl (by have : i * p.n ≤ p.len * p.n := Nat.mul_le_mul_right p.n (by omega)
                                               simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hsigBase ⊢; omega)),
              htmp_mC, hrbE,
              readBytes_frame hfrD (Or.inl (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hsigBase ⊢; omega)),
              hchC, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hbody := steps_append (steps_append hstepA hloopS) hstepTail
        refine ⟨lcC, mE, by simpa [List.append_assoc] using hbody, hszC,
          by rw [hlcC 12 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega)]; exact l12,
          ?_, (hcC.preserve2 hfrD2 (Nat.le_refl _) (by simp [FULL_SCRATCH_BASE, WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hsigBase ⊢; omega)).preserve hfrE_wots (Nat.le_refl _),
          memEqOutside2_trans hfr hfrStep, hdigE, hsig_next, htmp_next⟩
        intro idx hidx
        rw [getElem?_set!_ne (by omega), hlcC idx (by omega)]
        simp only [lc1]; rw [getElem?_set!_ne (by omega)]; exact hlocs idx hidx)
      (locs := locs1) (mem := m1) hsz1
      ⟨fun idx hidx => by rw [getElem?_set!_ne (by omega)],
       hc1, memEqOutside2_refl m1 _ _ _ _, hdigs, by simp [readBytes], by simp [readBytes]⟩
  rcases hinv2 with ⟨hlc2, hc2, hfr2, _, hsig2, htmp2⟩
  have hfr02 : MemEqOutside2 mem m2 FULL_SCRATCH_BASE WOTS_SCRATCH_END sigOutPtr (sigOutPtr + p.len * p.n) :=
    memEqOutside2_trans (memEqOutside_to_2_left hfr1) hfr2
  have hm2_sz : m2.size = mem.size := hfr02.size_eq.symm
  have hpk_m2 : readBytes m2 pkSeedPtr p.n = pkSeed := by
    rw [readBytes_frame2 hfr02 (Or.inr hpkBase) (hdisjSigPk.elim Or.inr Or.inl), hpkBytes]
  -- Step 3: Final FN_SLH_HASH(WOTS_PK) -> pkOutPtr
  let allTmp := (List.range p.len).flatMap pkBlock
  have hallLen : allTmp.length = p.len * p.n := by
    have hpb : ∀ j, (pkBlock j).length = p.n := fun j => by
      apply chain_len hpv _ _ 0 15 pkSeed
      have := f_len hpv pkSeed { Spec.wotsSkAdrs adrs with word2 := j } skSeed
      rw [← prf_eq_f] at this; exact this
    have hfm : ∀ xs : List Nat, (xs.flatMap pkBlock).length = xs.length * p.n := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, hpb x, ih, Nat.succ_mul, Nat.add_comm]
    rw [hfm, List.length_range]
  obtain ⟨m3, hcallFin, hhfFin, hrbFin⟩ := H.verified pid 1 pkSeedPtr layer tree Spec.WOTS_PK kp 0 0
    ADDR_WOTS_TMP (p.len * p.n) pkOutPtr m2 pkSeed allTmp
    hpid (Or.inr rfl) hc2
    (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hpkBase ⊢; omega)
    (by omega) hpk32
    (by simp [ADDR_WOTS_TMP, ADDR_HASH_OUT])
    (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hmsz0 hm2_sz ⊢; omega)
    (by simp [ADDR_WOTS_TMP]; omega) (by omega)
    (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hpkOutBase ⊢; omega)
    (by omega) hpkOut32
    hlayer (by decide) hkp (by decide) (by decide)
    hpkLen hpk_m2 hallLen htmp2
  have htail : Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
      [.localGet 0, u32 1, .localGet 3, .localGet 4, .localGet 5,
       u32 Spec.WOTS_PK, .localGet 6, u32 0, u32 0,
       u32 ADDR_WOTS_TMP, .localGet 11, .localGet 10, .i32Mul, .localGet 8, .call FN_SLH_HASH]
      .normal { stack := [], locals := locs2, mem := m3 }
      (H.trace pid 1 pkSeedPtr ADDR_WOTS_TMP (p.len * p.n) pkOutPtr) := by
    apply step_localGet (by rw [hlc2 0 (by omega)]; exact l1_0)
    apply step_u32
    apply step_localGet (by rw [hlc2 3 (by omega)]; exact l1_3)
    apply step_localGet (by rw [hlc2 4 (by omega)]; exact l1_4)
    apply step_localGet (by rw [hlc2 5 (by omega)]; exact l1_5)
    apply step_u32
    apply step_localGet (by rw [hlc2 6 (by omega)]; exact l1_6)
    apply step_u32; apply step_u32; apply step_u32
    apply step_localGet (by rw [hlc2 11 (by omega)]; exact l1_11)
    apply step_localGet (by rw [hlc2 10 (by omega)]; exact l1_10)
    apply step_i32Mul; rw [bv32_mul]
    apply step_localGet (by rw [hlc2 8 (by omega)]; exact l1_8)
    exact hcallFin [] locs2
  have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem } fnWotsSignAndPk.body
      .normal { stack := [], locals := locs2, mem := m3 }
      (wotsSignAndPkTrace H pid msgPtr skSeedPtr pkSeedPtr sigOutPtr pkOutPtr) := by
    have h12 := steps_append hpre hdigStep
    have h123 := steps_append h12 hloop
    have h1234 := steps_append h123 htail
    simpa [fnWotsSignAndPk, wotsSignAndPkTrace, p, List.append_assoc] using h1234
  have hfrAll : MemEqOutside3 mem m3 FULL_SCRATCH_BASE WOTS_SCRATCH_END
      sigOutPtr (sigOutPtr + p.len * p.n) pkOutPtr (pkOutPtr + p.n) := by
    have h1 : MemEqOutside3 mem m2 FULL_SCRATCH_BASE WOTS_SCRATCH_END
        sigOutPtr (sigOutPtr + p.len * p.n) pkOutPtr (pkOutPtr + p.n) :=
      ⟨hfr02.size_eq, fun k o1 o2 _ h1 h2 => hfr02.eq_out k o1 o2 h1 h2⟩
    have h2 : MemEqOutside3 m2 m3 FULL_SCRATCH_BASE WOTS_SCRATCH_END
        sigOutPtr (sigOutPtr + p.len * p.n) pkOutPtr (pkOutPtr + p.n) :=
      let hf2 := (hashFrame_to_memEqOutside2_wots hhfFin)
      ⟨hf2.size_eq, fun k o1 _ o3 h1 h2 => hf2.eq_out k o1 o3 h1 h2⟩
    exact memEqOutside3_trans h1 h2
  have hsig_final : readBytes m3 sigOutPtr (p.len * p.n) =
      Spec.wotsSign p msg skSeed pkSeed adrs := by
    rw [hhfFin.readBytes_eq (Or.inr (Or.inr (Or.inr ⟨by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hsigBase ⊢; omega, hdisjSigPkOut⟩))), hsig2]
    rfl
  have hpk_final : readBytes m3 pkOutPtr p.n =
      Spec.wotsPkGen p skSeed pkSeed adrs := by
    change readBytes m3 pkOutPtr (paramOfId pid).n = _
    rw [hrbFin, slhHashSpec_one_eq_T]
    unfold Spec.wotsPkGen
    have hw15 : (paramOfId pid).w - 1 = 15 := by omega
    simp only [hw15, allTmp, pkBlock, Spec.wotsPkAdrs, Spec.Adrs.setTypeAndClear, adrs, wotsAdrs, p]
  refine ⟨m3, fun stk locs => steps_call_void (mod := slhDsaModule) (fIdx := FN_WOTS_SIGN_AND_PK) (fn := fnWotsSignAndPk)
    (args := [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 msgPtr),
              .i32 (BitVec.ofNat 32 skSeedPtr), .i32 (BitVec.ofNat 32 pkSeedPtr),
              .i32 (BitVec.ofNat 32 layer), .i64 tree, .i32 (BitVec.ofNat 32 kp),
              .i32 (BitVec.ofNat 32 sigOutPtr), .i32 (BitVec.ofNat 32 pkOutPtr)])
    hfn (by rfl) (by rfl) (by rfl) (Or.inl rfl) hbody,
    hhfFin.preserve_const hc2, hfrAll, hsig_final, hpk_final⟩

/-! ## 6. Proof of `FN_WOTS_PK_FROM_SIG` (`wots_pk_from_sig`) -/

/-- Leakage trace of `FN_WOTS_PK_FROM_SIG` (verification operates on public inputs). -/
def wotsPkFromSigTrace (H : SlhHashContract)
    (pid sigPtr msgPtr pkSeedPtr outPtr : Nat) (msg : Spec.Bytes) : List WasmLeak :=
  let p := paramOfId pid
  let digits := Spec.wotsDigits p msg
  wotsPreambleTrace pid ++
  wotsDigitsTrace pid msgPtr ADDR_WOTS_DIG ++
  wasmForTrace p.len (fun i =>
    [.load (ADDR_WOTS_DIG + 4 * i) 4,
     .copy ADDR_WOTS_CHAIN (sigPtr + i * p.n) p.n] ++
    wasmForTrace (15 - digits[i]!) (fun _ =>
      H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN) ++
    [.copy (ADDR_WOTS_TMP + i * p.n) ADDR_WOTS_CHAIN p.n]) ++
  H.trace pid 1 pkSeedPtr ADDR_WOTS_TMP (p.len * p.n) outPtr

theorem fnWotsPkFromSig_verified (H : SlhHashContract)
    (pid sigPtr msgPtr pkSeedPtr layer : Nat) (tree : BitVec 64) (kp outPtr : Nat)
    (mem : Mem) (sig msg pkSeed : Spec.Bytes)
    (hpid : pid < 12)
    (hconst : SlhConstantsOK mem)
    (hsigBase : WOTS_SCRATCH_END ≤ sigPtr)
    (hsigBound : sigPtr + (paramOfId pid).len * (paramOfId pid).n ≤ mem.size)
    (hsig32 : sigPtr + (paramOfId pid).len * (paramOfId pid).n < 2 ^ 32)
    (hmsgBase : WOTS_SCRATCH_END ≤ msgPtr)
    (hmsgBound : msgPtr + (paramOfId pid).n ≤ mem.size)
    (hmsg32 : msgPtr + (paramOfId pid).n < 2 ^ 32)
    (hpkBase : WOTS_SCRATCH_END ≤ pkSeedPtr)
    (hpkBound : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (houtBase : WOTS_SCRATCH_END ≤ outPtr)
    (houtBound : outPtr + (paramOfId pid).n ≤ mem.size)
    (hout32 : outPtr + (paramOfId pid).n < 2 ^ 32)
    (hlayer : layer < 2 ^ 32) (hkp : kp < 2 ^ 32)
    (hsigLen : sig.length = (paramOfId pid).len * (paramOfId pid).n)
    (hsigBytes : readBytes mem sigPtr ((paramOfId pid).len * (paramOfId pid).n) = sig)
    (hmsgLen : msg.length = (paramOfId pid).n)
    (hmsgBytes : readBytes mem msgPtr (paramOfId pid).n = msg)
    (hpkLen : pkSeed.length = (paramOfId pid).n)
    (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 kp) ::
                   .i64 tree :: .i32 (BitVec.ofNat 32 layer) ::
                   .i32 (BitVec.ofNat 32 pkSeedPtr) :: .i32 (BitVec.ofNat 32 msgPtr) ::
                   .i32 (BitVec.ofNat 32 sigPtr) :: .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_WOTS_PK_FROM_SIG] .normal { stack := stk, locals := locs, mem := mem' }
        (wotsPkFromSigTrace H pid sigPtr msgPtr pkSeedPtr outPtr msg)) ∧
      SlhConstantsOK mem' ∧
      MemEqOutside2 mem mem' FULL_SCRATCH_BASE WOTS_SCRATCH_END outPtr (outPtr + (paramOfId pid).n) ∧
      readBytes mem' outPtr (paramOfId pid).n =
        Spec.wotsPkFromSig (paramOfId pid) sig msg pkSeed (wotsAdrs layer tree.toNat kp) := by
  have hfn : slhDsaModule.funcs[FN_WOTS_PK_FROM_SIG]? = some fnWotsPkFromSig := rfl
  have hwp := paramOfId_wots_props hpid
  let p := paramOfId pid
  have hpn_eq : p.n = (paramOfId pid).n := rfl
  have hplen_eq : p.len = (paramOfId pid).len := rfl
  have hprod_eq : p.len * p.n = (paramOfId pid).len * (paramOfId pid).n := rfl
  have hpv : p.Valid := hwp.1
  have hpw : p.w = 16 := hwp.2.2.1
  have hpn32 : p.n ≤ 32 := hwp.2.2.2.2.2.2.2.1
  have hplen67 : p.len ≤ 67 := hwp.2.2.2.2.2.2.2.2.1
  have hprod : p.len * p.n ≤ 2144 := hwp.2.2.2.2.2.2.2.2.2
  have hmsz0 : WOTS_SCRATCH_END ≤ mem.size := by
    have := hconst.2.1; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, IO_END] at this ⊢; omega
  let adrs := wotsAdrs layer tree.toNat kp
  let digits := Spec.wotsDigits p msg
  let chainEnd (i : Nat) : Spec.Bytes :=
    Spec.chain p (Spec.block p sig i) digits[i]! (15 - digits[i]!) pkSeed { adrs with word2 := i }
  let initLocs : Array Val :=
    ([Val.i32 (BitVec.ofNat 32 pid), Val.i32 (BitVec.ofNat 32 sigPtr),
      Val.i32 (BitVec.ofNat 32 msgPtr), Val.i32 (BitVec.ofNat 32 pkSeedPtr),
      Val.i32 (BitVec.ofNat 32 layer), Val.i64 tree, Val.i32 (BitVec.ofNat 32 kp),
      Val.i32 (BitVec.ofNat 32 outPtr)] ++
     fnWotsPkFromSig.locals.map defaultVal).toArray
  have hsz0 : initLocs.size = 14 := rfl
  have hpre := steps_wots_preamble (pid := pid) (pBaseLoc := 8) (nLoc := 9) (lenLoc := 10)
    (locs := initLocs) (mem := mem) hpid hconst rfl (by omega) (by omega) (by omega) (by omega)
  let locs1a := initLocs.set! 8 (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))
  let locs1b := locs1a.set! 9 (.i32 (BitVec.ofNat 32 p.n))
  let locs1 := locs1b.set! 10 (.i32 (BitVec.ofNat 32 p.len))
  have hsz1 : locs1.size = 14 := by simp [locs1, locs1b, locs1a, hsz0]
  have l1_0 : locs1[0]? = some (.i32 (BitVec.ofNat 32 pid)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_1 : locs1[1]? = some (.i32 (BitVec.ofNat 32 sigPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_2 : locs1[2]? = some (.i32 (BitVec.ofNat 32 msgPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_3 : locs1[3]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_4 : locs1[4]? = some (.i32 (BitVec.ofNat 32 layer)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_5 : locs1[5]? = some (.i64 tree) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_6 : locs1[6]? = some (.i32 (BitVec.ofNat 32 kp)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_7 : locs1[7]? = some (.i32 (BitVec.ofNat 32 outPtr)) := by simp [locs1, locs1b, locs1a, initLocs]
  have l1_9 : locs1[9]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
    simp only [locs1, locs1b, locs1a]; rw [getElem?_set!_ne (by omega), getElem?_set!_eq (by simp [hsz0])]
  have l1_10 : locs1[10]? = some (.i32 (BitVec.ofNat 32 p.len)) := by
    simp only [locs1, locs1b, locs1a]; rw [getElem?_set!_eq (by simp [hsz0])]
  -- Step 1: FN_WOTS_DIGITS(pid, msgPtr, ADDR_WOTS_DIG)
  obtain ⟨m1, hcallDig, hszm1, hfrDig, hdigs⟩ := fnWotsDigits_verified pid msgPtr ADDR_WOTS_DIG mem msg
    hpid hconst hmsgLen hmsgBytes hmsgBound hmsg32
    (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_DIG] at hmsz0 ⊢; omega)
    (by simp [ADDR_WOTS_DIG]; omega)
    (Or.inr (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_DIG] at hmsgBase ⊢; omega))
    (Or.inl (by simp [ADDR_WOTS_DIG, ADDR_WOTS_CHAIN]; omega))
  have hfr1 : MemEqOutside mem m1 FULL_SCRATCH_BASE WOTS_SCRATCH_END := by
    refine ⟨hfrDig.size_eq, fun k hk h1 h2 => ?_⟩
    exact hfrDig.eq_out k
      (by simp [FULL_SCRATCH_BASE, WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hk ⊢; omega)
      (by simp [FULL_SCRATCH_BASE, WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_DIG] at hk ⊢; omega) h1 h2
  have hc1 : SlhConstantsOK m1 := hconst.preserve hfr1 (Nat.le_refl _)
  have hdigStep : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
      [.localGet 0, .localGet 2, u32 ADDR_WOTS_DIG, .call FN_WOTS_DIGITS]
      .normal { stack := [], locals := locs1, mem := m1 }
      (wotsDigitsTrace pid msgPtr ADDR_WOTS_DIG) := by
    apply step_localGet l1_0; apply step_localGet l1_2; apply step_u32
    exact hcallDig [] locs1
  -- Step 2: Outer loop over i in [0 .. p.len)
  let Inv : Nat → Array Val → Mem → Prop := fun i lc m =>
    (∀ idx, idx < 11 → lc[idx]? = locs1[idx]?) ∧
    SlhConstantsOK m ∧
    MemEqOutside m1 m FULL_SCRATCH_BASE WOTS_SCRATCH_END ∧
    (∀ k, (hk : k < p.len) →
      memLoad32LE m (ADDR_WOTS_DIG + 4 * k) =
        .ok (BitVec.ofNat 32 (digits[k]'(by rw [wotsDigits_len hpid]; exact hk)))) ∧
    readBytes m ADDR_WOTS_TMP (i * p.n) = (List.range i).flatMap chainEnd
  obtain ⟨locs2, m2, hloop, hsz2, _, hinv2⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 11) (n := p.len) (nLocals := 14) (stk := [])
      (by omega) (by omega)
      (fun i =>
        [.load (ADDR_WOTS_DIG + 4 * i) 4,
         .copy ADDR_WOTS_CHAIN (sigPtr + i * p.n) p.n] ++
        wasmForTrace (15 - digits[i]!) (fun _ =>
          H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN) ++
        [.copy (ADDR_WOTS_TMP + i * p.n) ADDR_WOTS_CHAIN p.n])
      Inv
      (fun _ _ lc _ hinv _ => by
        apply step_localGet (by rw [hinv.1 10 (by omega)]; exact l1_10)
        exact steps_nil _ _)
      (fun i hi lc m hinv hszlc l11 => by
        rcases hinv with ⟨hlocs, hc, hfr, hdigM, htmpM⟩
        have hfrTot : MemEqOutside mem m FULL_SCRATCH_BASE WOTS_SCRATCH_END :=
          memEqOutside_trans hfr1 hfr
        have hmsz : m.size = mem.size := hfrTot.size_eq.symm
        let di : Nat := digits[i]'(by rw [wotsDigits_len hpid]; exact hi)
        have hdi_lt : di < 16 := wotsDigits_getElem_lt hpid msg i hi
        have hdi_bang : digits[i]! = di := by
          simp [di, getElem!_pos digits i (by rw [wotsDigits_len hpid]; exact hi)]
        have hipn_le : i * p.n + p.n ≤ p.len * p.n := by
          calc i * p.n + p.n = (i + 1) * p.n := by rw [Nat.succ_mul]
            _ ≤ p.len * p.n := Nat.mul_le_mul_right p.n hi
        -- 2a. Load d, copy sig[i*n .. (i+1)*n) -> ADDR_WOTS_CHAIN
        obtain ⟨mA, hcpA, hmA_sz, hfrA, hrbA⟩ := memCopy_ok (m := m)
          (dst := ADDR_WOTS_CHAIN) (src := sigPtr + i * p.n) (len := p.n)
          (by omega)
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hmsz ⊢; omega)
        have hfrA_wots : MemEqOutside m mA FULL_SCRATCH_BASE WOTS_SCRATCH_END :=
          memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_WOTS_CHAIN])
            (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN]; omega) hfrA
        have hcA : SlhConstantsOK mA := hc.preserve hfrA_wots (Nat.le_refl _)
        have hsig_m : readBytes m sigPtr (p.len * p.n) = sig := by
          rw [readBytes_frame hfrTot (Or.inr hsigBase), hsigBytes]
        have hrbA_blk : readBytes mA ADDR_WOTS_CHAIN p.n = Spec.block p sig i := by
          rw [hrbA]; exact readBytes_block hsig_m hi
        have hblkLen : (Spec.block p sig i).length = p.n := block_len hsigLen hi
        let lc1 := lc.set! 13 (.i32 (BitVec.ofNat 32 di))
        have hszlc1 : lc1.size = 14 := by simp [lc1, hszlc]
        have hstepA : Steps slhDsaModule { stack := [], locals := lc, mem := m }
            [u32 ADDR_WOTS_DIG, .localGet 11, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet 13,
             u32 ADDR_WOTS_CHAIN, .localGet 1, .localGet 11, .localGet 9, .i32Mul, .i32Add,
             .localGet 9, .memoryCopy]
            .normal { stack := [], locals := lc1, mem := mA }
            [.load (ADDR_WOTS_DIG + 4 * i) 4, .copy ADDR_WOTS_CHAIN (sigPtr + i * p.n) p.n] := by
          apply step_u32; apply step_localGet l11; apply step_u32; apply step_i32Mul
          rw [bv32_mul, show i * 4 = 4 * i by omega]
          apply step_i32Add; rw [bv32_add]
          apply step_i32Load0 (by simp [ADDR_WOTS_DIG]; omega) (hdigM i hi)
          apply step_localSet (by omega)
          apply step_u32
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hlocs 1 (by omega)]; exact l1_1)
          apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact l11)
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hlocs 9 (by omega)]; exact l1_9)
          apply step_i32Mul; rw [bv32_mul]; apply step_i32Add; rw [bv32_add]
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hlocs 9 (by omega)]; exact l1_9)
          exact step_memoryCopy_nat (by simp [ADDR_WOTS_CHAIN]) (by omega) (by omega) hcpA (steps_nil _ _)
        -- 2b. Inner loop s in [0 .. 15 - di)
        let InvS : Nat → Array Val → Mem → Prop := fun s lcs ms =>
          (∀ idx, idx < 12 → lcs[idx]? = lc1[idx]?) ∧
          lcs[13]? = some (.i32 (BitVec.ofNat 32 di)) ∧
          SlhConstantsOK ms ∧
          MemEqOutside mA ms FULL_SCRATCH_BASE WOTS_SCRATCH_END ∧
          (∀ k, ADDR_WOTS_DIG ≤ k → k < ADDR_WOTS_CHAIN →
            ∀ (h1 : k < mA.size) (h2 : k < ms.size), mA[k]'h1 = ms[k]'h2) ∧
          readBytes ms ADDR_WOTS_CHAIN p.n = Spec.chain p (Spec.block p sig i) di s pkSeed { adrs with word2 := i }
        obtain ⟨lcB, mB, hloopS, hszB, _, hinvB⟩ :=
          steps_wasmFor_explicit (mod := slhDsaModule) (idx := 12) (n := 15 - di) (nLocals := 14) (stk := [])
            (by omega) (by omega)
            (fun _ => H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN)
            InvS
            (fun _ _ lcs _ hinvs _ => by
              apply step_u32
              apply step_localGet hinvs.2.1
              apply step_i32Sub
              rw [bv32_sub (a := 15) (b := di) (by decide) (by omega)]
              exact steps_nil _ _)
            (fun s hs lcs ms hinvs hszs l12 => by
              rcases hinvs with ⟨hlcs, l13s, hcs, hfrs, hpresS, hchS⟩
              have hms_sz : ms.size = mem.size := by rw [← hfrs.size_eq, hmA_sz, hmsz]
              have hpk_ms : readBytes ms pkSeedPtr p.n = pkSeed := by
                rw [readBytes_frame (memEqOutside_trans hfrTot (memEqOutside_trans hfrA_wots hfrs)) (Or.inr hpkBase), hpkBytes]
              let curCh := Spec.chain p (Spec.block p sig i) di s pkSeed { adrs with word2 := i }
              have hcurLen : curCh.length = p.n := chain_len hpv _ hblkLen di s pkSeed { adrs with word2 := i }
              obtain ⟨ms', hcallS, hhfS, hrbS⟩ := H.verified pid 0 pkSeedPtr layer tree Spec.WOTS_HASH kp i (di + s)
                ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN ms pkSeed curCh
                hpid (Or.inl rfl) hcs
                (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hpkBase ⊢; omega)
                (by omega) hpk32
                (by simp [ADDR_WOTS_CHAIN, ADDR_HASH_OUT])
                (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hms_sz ⊢; omega)
                (by simp [ADDR_WOTS_CHAIN]; omega) (by omega)
                (by simp [ADDR_WOTS_CHAIN, ADDR_HASH_OUT])
                (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hms_sz ⊢; omega)
                (by simp [ADDR_WOTS_CHAIN]; omega)
                hlayer (by decide) hkp (by omega) (by omega)
                hpkLen hpk_ms hcurLen hchS
              have hstepS : Steps slhDsaModule { stack := [], locals := lcs, mem := ms }
                  [.localGet 0, u32 0, .localGet 3, .localGet 4, .localGet 5,
                   u32 Spec.WOTS_HASH, .localGet 6, .localGet 11, .localGet 13, .localGet 12, .i32Add,
                   u32 ADDR_WOTS_CHAIN, .localGet 9, u32 ADDR_WOTS_CHAIN, .call FN_SLH_HASH]
                  .normal { stack := [], locals := lcs, mem := ms' }
                  (H.trace pid 0 pkSeedPtr ADDR_WOTS_CHAIN p.n ADDR_WOTS_CHAIN) := by
                apply step_localGet (by rw [hlcs 0 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 0 (by omega)]; exact l1_0)
                apply step_u32
                apply step_localGet (by rw [hlcs 3 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 3 (by omega)]; exact l1_3)
                apply step_localGet (by rw [hlcs 4 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 4 (by omega)]; exact l1_4)
                apply step_localGet (by rw [hlcs 5 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 5 (by omega)]; exact l1_5)
                apply step_u32
                apply step_localGet (by rw [hlcs 6 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 6 (by omega)]; exact l1_6)
                apply step_localGet (by rw [hlcs 11 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega)]; exact l11)
                apply step_localGet l13s
                apply step_localGet l12
                apply step_i32Add; rw [bv32_add]
                apply step_u32
                apply step_localGet (by rw [hlcs 9 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 9 (by omega)]; exact l1_9)
                apply step_u32
                exact hcallS [] lcs
              refine ⟨lcs, ms', hstepS, hszs, l12, ?_, ?_, hhfS.preserve_const hcs,
                memEqOutside_trans hfrs (hashFrame_to_memEqOutside_wots hhfS (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN]; omega)),
                ?_, ?_⟩
              · intro idx hidx; rw [getElem?_set!_ne (by omega)]; exact hlcs idx hidx
              · rw [getElem?_set!_ne (by omega)]; exact l13s
              · intro k hk1 hk2 h1 h2
                have e1 := hpresS k hk1 hk2 h1 (by rw [← hhfS.1] at h2; exact h2)
                have e2 := hhfS.2 k (Or.inr (Or.inr (Or.inr ⟨by simp [ADDR_WOTS_DIG, ADDR_HASH_OUT] at hk1 ⊢; omega, Or.inl hk2⟩))) (by rw [← hhfS.1] at h2; exact h2) h2
                exact e1.trans e2
              · rw [hrbS, slhHashSpec_zero_eq_F, chain_succ]
                simp only [curCh, adrs, wotsAdrs, p])
            (locs := lc1) (mem := mA) hszlc1
            ⟨fun idx hidx => by rw [getElem?_set!_ne (by omega)],
             by rw [getElem?_set!_ne (by omega)]; simp only [lc1]; rw [getElem?_set!_eq (by omega)],
             hcA, memEqOutside_refl mA _ _, fun _ _ _ _ _ => rfl, hrbA_blk⟩
        rcases hinvB with ⟨hlcB, _, hcB, hfrB, hpresB, hchB⟩
        have hmB_sz : mB.size = mem.size := by rw [← hfrB.size_eq, hmA_sz, hmsz]
        -- 2c. Copy ADDR_WOTS_CHAIN -> ADDR_WOTS_TMP + i * n
        obtain ⟨mC, hcpC, hmC_sz, hfrC, hrbC⟩ := memCopy_ok (m := mB)
          (dst := ADDR_WOTS_TMP + i * p.n) (src := ADDR_WOTS_CHAIN) (len := p.n)
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN] at hmsz0 hmB_sz ⊢; omega)
          (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hmsz0 hmB_sz ⊢; omega)
        have hstepC : Steps slhDsaModule { stack := [], locals := lcB, mem := mB }
            [u32 ADDR_WOTS_TMP, .localGet 11, .localGet 9, .i32Mul, .i32Add,
             u32 ADDR_WOTS_CHAIN, .localGet 9, .memoryCopy]
            .normal { stack := [], locals := lcB, mem := mC }
            [.copy (ADDR_WOTS_TMP + i * p.n) ADDR_WOTS_CHAIN p.n] := by
          apply step_u32
          apply step_localGet (by rw [hlcB 11 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega)]; exact l11)
          apply step_localGet (by rw [hlcB 9 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 9 (by omega)]; exact l1_9)
          apply step_i32Mul; rw [bv32_mul]; apply step_i32Add; rw [bv32_add]
          apply step_u32
          apply step_localGet (by rw [hlcB 9 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega), hlocs 9 (by omega)]; exact l1_9)
          exact step_memoryCopy_nat (by simp [ADDR_WOTS_TMP]; omega) (by simp [ADDR_WOTS_CHAIN]) (by omega) hcpC (steps_nil _ _)
        have hfrC_wots : MemEqOutside mB mC FULL_SCRATCH_BASE WOTS_SCRATCH_END :=
          memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_WOTS_TMP]; omega)
            (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP]; omega) hfrC
        have hdigC : ∀ k, (hk : k < p.len) →
            memLoad32LE mC (ADDR_WOTS_DIG + 4 * k) =
              .ok (BitVec.ofNat 32 (digits[k]'(by rw [wotsDigits_len hpid]; exact hk))) := by
          intro k hk
          have hdig_lt_tmp : ADDR_WOTS_DIG + 4 * k + 4 ≤ ADDR_WOTS_TMP := by
            simp [ADDR_WOTS_DIG, ADDR_WOTS_TMP]; omega
          rw [memLoad32LE_frame hfrC (Or.inl (by omega))]
          have hB_A : memLoad32LE mB (ADDR_WOTS_DIG + 4 * k) = memLoad32LE mA (ADDR_WOTS_DIG + 4 * k) := by
            unfold memLoad32LE
            have h1 : ADDR_WOTS_DIG + 4 * k + 4 ≤ mA.size := by
              rw [hmA_sz, hmsz]; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hmsz0 hdig_lt_tmp ⊢; omega
            have h2 : ADDR_WOTS_DIG + 4 * k + 4 ≤ mB.size := by rw [← hfrB.size_eq]; exact h1
            simp only [h1, h2, ↓reduceDIte]
            have e0 := hpresB (ADDR_WOTS_DIG + 4 * k) (by omega) (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdig_lt_tmp ⊢; omega) (by omega) (by omega)
            have e1 := hpresB (ADDR_WOTS_DIG + 4 * k + 1) (by omega) (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdig_lt_tmp ⊢; omega) (by omega) (by omega)
            have e2 := hpresB (ADDR_WOTS_DIG + 4 * k + 2) (by omega) (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdig_lt_tmp ⊢; omega) (by omega) (by omega)
            have e3 := hpresB (ADDR_WOTS_DIG + 4 * k + 3) (by omega) (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdig_lt_tmp ⊢; omega) (by omega) (by omega)
            rw [← e0, ← e1, ← e2, ← e3]
          rw [hB_A, memLoad32LE_frame hfrA (Or.inl (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN] at hdig_lt_tmp ⊢; omega))]
          exact hdigM k hk
        have htmp_next : readBytes mC ADDR_WOTS_TMP ((i + 1) * p.n) = (List.range (i + 1)).flatMap chainEnd := by
          have htmp_mB : readBytes mB ADDR_WOTS_TMP (i * p.n) = (List.range i).flatMap chainEnd := by
            have hA : readBytes mA ADDR_WOTS_TMP (i * p.n) = readBytes m ADDR_WOTS_TMP (i * p.n) :=
              readBytes_frame hfrA (Or.inl (by have : i * p.n ≤ p.len * p.n := Nat.mul_le_mul_right p.n (by omega)
                                               simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN]; omega))
            have hB : readBytes mB ADDR_WOTS_TMP (i * p.n) = readBytes mA ADDR_WOTS_TMP (i * p.n) := by
              unfold readBytes; apply List.map_congr_left; intro j hj
              simp only [List.mem_range] at hj
              have hle : i * p.n ≤ p.len * p.n := Nat.mul_le_mul_right p.n (by omega)
              have hlt1 : ADDR_WOTS_TMP + j < mA.size := by
                rw [hmA_sz, hmsz]; simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hmsz0 ⊢; omega
              have hlt2 : ADDR_WOTS_TMP + j < mB.size := by rw [← hfrB.size_eq]; exact hlt1
              simp only [hlt1, hlt2, ↓reduceDIte]
              exact (hpresB (ADDR_WOTS_TMP + j) (by simp [ADDR_WOTS_DIG, ADDR_WOTS_TMP]; omega)
                (by simp [ADDR_WOTS_TMP, ADDR_WOTS_CHAIN]; omega) hlt1 hlt2).symm
            rw [hB, hA, htmpM]
          rw [Nat.succ_mul, readBytes_append, readBytes_frame hfrC (Or.inl (Nat.le_refl _)),
              htmp_mB, hrbC, hchB, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          simp only [chainEnd, hdi_bang]
        have hbody := steps_append (steps_append hstepA hloopS) hstepC
        rw [← hdi_bang] at hbody
        refine ⟨lcB, mC, by simpa [List.append_assoc] using hbody, hszB,
          by rw [hlcB 11 (by omega)]; simp only [lc1]; rw [getElem?_set!_ne (by omega)]; exact l11,
          ?_, hcB.preserve hfrC_wots (Nat.le_refl _),
          memEqOutside_trans hfr (memEqOutside_trans hfrA_wots (memEqOutside_trans hfrB hfrC_wots)),
          hdigC, htmp_next⟩
        intro idx hidx
        rw [getElem?_set!_ne (by omega), hlcB idx (by omega)]
        simp only [lc1]; rw [getElem?_set!_ne (by omega)]; exact hlocs idx hidx)
      (locs := locs1) (mem := m1) hsz1
      ⟨fun idx hidx => by rw [getElem?_set!_ne (by omega)],
       hc1, memEqOutside_refl m1 _ _, hdigs, by simp [readBytes]⟩
  rcases hinv2 with ⟨hlc2, hc2, hfr2, _, htmp2⟩
  have hfr02 : MemEqOutside mem m2 FULL_SCRATCH_BASE WOTS_SCRATCH_END :=
    memEqOutside_trans hfr1 hfr2
  have hm2_sz : m2.size = mem.size := hfr02.size_eq.symm
  have hpk_m2 : readBytes m2 pkSeedPtr p.n = pkSeed := by
    rw [readBytes_frame hfr02 (Or.inr hpkBase), hpkBytes]
  -- Step 3: Final FN_SLH_HASH(WOTS_PK) -> outPtr
  let allTmp := (List.range p.len).flatMap chainEnd
  have hallLen : allTmp.length = p.len * p.n := by
    have hce : ∀ j, j < p.len → (chainEnd j).length = p.n := fun j hj =>
      chain_len hpv _ (block_len hsigLen hj) _ _ pkSeed _
    have hfm : ∀ k, k ≤ p.len → ((List.range k).flatMap chainEnd).length = k * p.n := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            ih (by omega), hce k (by omega), Nat.succ_mul]
    exact hfm p.len (Nat.le_refl _)
  obtain ⟨m3, hcallFin, hhfFin, hrbFin⟩ := H.verified pid 1 pkSeedPtr layer tree Spec.WOTS_PK kp 0 0
    ADDR_WOTS_TMP (p.len * p.n) outPtr m2 pkSeed allTmp
    hpid (Or.inr rfl) hc2
    (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hpkBase ⊢; omega)
    (by omega) hpk32
    (by simp [ADDR_WOTS_TMP, ADDR_HASH_OUT])
    (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_WOTS_TMP] at hmsz0 hm2_sz ⊢; omega)
    (by simp [ADDR_WOTS_TMP]; omega) (by omega)
    (by simp [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at houtBase ⊢; omega)
    (by omega) hout32
    hlayer (by decide) hkp (by decide) (by decide)
    hpkLen hpk_m2 hallLen htmp2
  have htail : Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
      [.localGet 0, u32 1, .localGet 3, .localGet 4, .localGet 5,
       u32 Spec.WOTS_PK, .localGet 6, u32 0, u32 0,
       u32 ADDR_WOTS_TMP, .localGet 10, .localGet 9, .i32Mul, .localGet 7, .call FN_SLH_HASH]
      .normal { stack := [], locals := locs2, mem := m3 }
      (H.trace pid 1 pkSeedPtr ADDR_WOTS_TMP (p.len * p.n) outPtr) := by
    apply step_localGet (by rw [hlc2 0 (by omega)]; exact l1_0)
    apply step_u32
    apply step_localGet (by rw [hlc2 3 (by omega)]; exact l1_3)
    apply step_localGet (by rw [hlc2 4 (by omega)]; exact l1_4)
    apply step_localGet (by rw [hlc2 5 (by omega)]; exact l1_5)
    apply step_u32
    apply step_localGet (by rw [hlc2 6 (by omega)]; exact l1_6)
    apply step_u32; apply step_u32; apply step_u32
    apply step_localGet (by rw [hlc2 10 (by omega)]; exact l1_10)
    apply step_localGet (by rw [hlc2 9 (by omega)]; exact l1_9)
    apply step_i32Mul; rw [bv32_mul]
    apply step_localGet (by rw [hlc2 7 (by omega)]; exact l1_7)
    exact hcallFin [] locs2
  have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem } fnWotsPkFromSig.body
      .normal { stack := [], locals := locs2, mem := m3 }
      (wotsPkFromSigTrace H pid sigPtr msgPtr pkSeedPtr outPtr msg) := by
    have h12 := steps_append hpre hdigStep
    have h123 := steps_append h12 hloop
    have h1234 := steps_append h123 htail
    simpa [fnWotsPkFromSig, wotsPkFromSigTrace, p, digits, List.append_assoc] using h1234
  have hfrAll : MemEqOutside2 mem m3 FULL_SCRATCH_BASE WOTS_SCRATCH_END outPtr (outPtr + p.n) :=
    memEqOutside2_trans (memEqOutside_to_2_left hfr02) (hashFrame_to_memEqOutside2_wots hhfFin)
  refine ⟨m3, fun stk locs => steps_call_void (mod := slhDsaModule) (fIdx := FN_WOTS_PK_FROM_SIG) (fn := fnWotsPkFromSig)
    (args := [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 sigPtr),
              .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 pkSeedPtr),
              .i32 (BitVec.ofNat 32 layer), .i64 tree, .i32 (BitVec.ofNat 32 kp),
              .i32 (BitVec.ofNat 32 outPtr)])
    hfn (by rfl) (by rfl) (by rfl) (Or.inl rfl) hbody,
    hhfFin.preserve_const hc2, hfrAll, ?_⟩
  rw [hrbFin, slhHashSpec_one_eq_T]
  unfold Spec.wotsPkFromSig
  have hw15 : (paramOfId pid).w - 1 = 15 := by omega
  simp only [hw15, allTmp, chainEnd, digits, Spec.wotsPkAdrs, Spec.Adrs.setTypeAndClear, adrs, wotsAdrs, p]

end Wasm.ProofSlhWots
