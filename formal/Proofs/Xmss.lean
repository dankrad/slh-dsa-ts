import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Core
import Proofs.Params
import Proofs.Bytes
import Proofs.Address
import Proofs.Hashes
import Proofs.Wots

namespace Proofs.Xmss

open CoreTS
open Generated.Core
open Proofs.Params
open Proofs.Bytes
open Proofs.Address
open Proofs.Hashes
open Proofs.Wots

private theorem div2_step_odd (ti : Nat) (hodd : ti % 2 = 1) : (ti - 1) / 2 = ti / 2 := by omega

private theorem climb_ti_invariant (p : Spec.Params) (node : Bytes) (idx startTreeIdx : Nat)
    (auth : Bytes) (pkSeed : Bytes) (sa : Spec.Adrs) (m : Nat)
    (hpar : ∀ j, j < m → (startTreeIdx / 2 ^ j) % 2 = (idx / 2 ^ j) % 2) :
    ((List.range m).foldl (fun (st : Bytes × Nat) j =>
      let (nd, ti) := st
      if (idx / 2 ^ j) % 2 = 0 then
        let ti := ti / 2
        (Spec.H p pkSeed { sa with word2 := j + 1, word3 := ti } (nd ++ Spec.block p auth j), ti)
      else
        let ti := (ti - 1) / 2
        (Spec.H p pkSeed { sa with word2 := j + 1, word3 := ti } (Spec.block p auth j ++ nd), ti))
      (node, startTreeIdx)).2 = startTreeIdx / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hm := ih (fun j hj => hpar j (Nat.lt_succ_of_lt hj))
    dsimp only
    rw [hm]
    have hpm := hpar m (Nat.lt_succ_self m)
    split
    · rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    · rename_i hne
      have hodd : (startTreeIdx / 2 ^ m) % 2 = 1 := by omega
      rw [div2_step_odd _ hodd, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

@[simp] theorem climb_length {sp : Spec.Params} (hv : sp.Valid)
    (node : Bytes) (idx ti : Nat) (auth : Bytes) (height : Nat) (pkSeed : Bytes) (adrs : Spec.Adrs)
    (hnode : node.length = sp.n) :
    (Spec.climb sp node idx ti auth height pkSeed adrs).length = sp.n := by
  unfold Spec.climb
  have : ∀ (l : List Nat) (st : Bytes × Nat), st.1.length = sp.n →
      (l.foldl (fun (st : Bytes × Nat) j =>
        let (node, ti) := st
        if (idx / 2 ^ j) % 2 = 0 then
          let ti := ti / 2
          (Spec.H sp pkSeed { adrs with word2 := j + 1, word3 := ti } (node ++ Spec.block sp auth j), ti)
        else
          let ti := (ti - 1) / 2
          (Spec.H sp pkSeed { adrs with word2 := j + 1, word3 := ti } (Spec.block sp auth j ++ node), ti)) st).1.length = sp.n := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons hd tl ih =>
      intro st _
      apply ih
      dsimp only; split <;> exact H_length hv _ _ _
  exact this _ _ hnode

theorem climb_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (startNode auth pkSeed : Bytes) (idx startTreeIdx height : Nat)
    (hh : height ≤ 14) (hidx : idx < 2 ^ 14) (hti : startTreeIdx < 2 ^ 20)
    (hauth : auth.length = height * sp.n)
    (hpar : ∀ j, j < height → (startTreeIdx / 2 ^ j) % 2 = (idx / 2 ^ j) % 2) :
    climb specPrimitives p startNode idx startTreeIdx auth height pkSeed a =
      .ok (Spec.climb sp startNode idx startTreeIdx auth height pkSeed sa) := by
  have hn_le := valid_n_le hp.valid
  simp only [climb]
  let pureStep : Nat × Bytes → Nat → Nat × Bytes := fun (ti, nd) j =>
    if (idx / 2 ^ j) % 2 = 0 then
      let ti := ti / 2
      (ti, Spec.H sp pkSeed { sa with word2 := j + 1, word3 := ti } (nd ++ Spec.block sp auth j))
    else
      let ti := (ti - 1) / 2
      (ti, Spec.H sp pkSeed { sa with word2 := j + 1, word3 := ti } (Spec.block sp auth j ++ nd))
  have hswap : ∀ k, k ≤ height →
      ((List.range k).foldl pureStep (startTreeIdx, startNode)).1 = startTreeIdx / 2 ^ k ∧
      ((List.range k).foldl pureStep (startTreeIdx, startNode)).2 =
      ((List.range k).foldl (fun (st : Bytes × Nat) j =>
        let (nd, ti) := st
        if (idx / 2 ^ j) % 2 = 0 then
          let ti := ti / 2
          (Spec.H sp pkSeed { sa with word2 := j + 1, word3 := ti } (nd ++ Spec.block sp auth j), ti)
        else
          let ti := (ti - 1) / 2
          (Spec.H sp pkSeed { sa with word2 := j + 1, word3 := ti } (Spec.block sp auth j ++ nd), ti))
        (startNode, startTreeIdx)).1 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ⟨h1, h2⟩ := ih (by omega)
      have hspec_ti := climb_ti_invariant sp startNode idx startTreeIdx auth pkSeed sa k (fun j hj => hpar j (by omega))
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [pureStep]
      rw [h1, h2, hspec_ti]
      have hpk := hpar k (by omega)
      split
      · exact ⟨by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ], rfl⟩
      · rename_i hne
        have hodd : (startTreeIdx / 2 ^ k) % 2 = 1 := by omega
        exact ⟨by rw [div2_step_odd _ hodd, Nat.div_div_eq_div_mul, ← Nat.pow_succ], rfl⟩
  have hloop : tsForRange height (startTreeIdx, startNode) (fun (ti, node) j => do
      let __r1 ← block p auth j
      let sibling : Bytes := __r1
      let __t2 ← tsUshr32 idx j
      let __t3 ← tsBitAnd32 __t2 1
      let (ti, node) ← if (__t3 == 0) then do
        let __div4 ← tsDivFloor ti 2
        let ti := __div4
        let __t5 ← tsAdd j 1
        let __r6 ← withWord2 a __t5
        let __r7 ← withWord3 __r6 ti
        let stepAdrs : Adrs := __r7
        let __r8 ← tsBytesConcat [node, sibling]
        let __r9 ← hashH specPrimitives p pkSeed stepAdrs __r8
        let node := __r9
        pure (ti, node)
      else do
        let __t10 ← tsSub ti 1
        let __div11 ← tsDivFloor __t10 2
        let ti := __div11
        let __t12 ← tsAdd j 1
        let __r13 ← withWord2 a __t12
        let __r14 ← withWord3 __r13 ti
        let stepAdrs : Adrs := __r14
        let __r15 ← tsBytesConcat [sibling, node]
        let __r16 ← hashH specPrimitives p pkSeed stepAdrs __r15
        let node := __r16
        pure (ti, node)
      pure (ti, node)) =
      .ok ((List.range height).foldl pureStep (startTreeIdx, startNode)) := by
    apply tsForRange_eq_foldl _ pureStep height (startTreeIdx, startNode) (by unfold MAX_SAFE_INT; omega)
    intro j st hj hst
    rcases st with ⟨ti, nd⟩
    have hti_eq : ti = startTreeIdx / 2 ^ j := by
      have := (hswap j (by omega)).1
      rw [← hst] at this; exact this
    have hti_le : ti < 2 ^ 20 := by rw [hti_eq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hti
    have hblk_le : (j + 1) * sp.n ≤ auth.length := by rw [hauth]; exact Nat.mul_le_mul_right sp.n hj
    have hblk_safe : (j + 1) * sp.n ≤ MAX_SAFE_INT := by
      have : (j + 1) * sp.n ≤ 14 * 32 := Nat.mul_le_mul (by omega : j + 1 ≤ 14) hn_le
      unfold MAX_SAFE_INT; omega
    dsimp only
    rw [block_correct p sp hp auth j hblk_le hblk_safe, bind_ok]
    rw [tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok]
    have hushr_eq : idx >>> j = idx / 2 ^ j := Nat.shiftRight_eq_div_pow idx j
    have hushr_lt : idx >>> j < U32_LIMIT := by
      rw [hushr_eq]; have := Nat.div_le_self idx (2 ^ j); unfold U32_LIMIT; omega
    rw [tsBitAnd32_ok hushr_lt (by unfold U32_LIMIT; omega), bind_ok]
    have hand_eq : (idx >>> j) &&& 1 = (idx / 2 ^ j) % 2 := by
      rw [hushr_eq]; exact nat_and_two_pow_sub_one _ 1
    rw [hand_eq]
    by_cases heven : (idx / 2 ^ j) % 2 = 0
    · simp only [heven, beq_self_eq_true, ite_true, pureStep]
      rw [tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
      have ⟨a1, ha1, hm1⟩ := adrs_withWord2_match ha (j + 1) (by unfold MAX_SAFE_INT; omega)
      have ⟨a2, ha2, hm2⟩ := adrs_withWord3_match hm1 (ti / 2) (by have := Nat.div_le_self ti 2; unfold MAX_SAFE_INT; omega)
      rw [ha1, bind_ok, ha2, bind_ok]
      simp only [tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [hashH_correct hp hm2 pkSeed _]
      rfl
    · simp only [heven, beq_iff_eq, ite_false, pureStep]
      have hti_odd : ti % 2 = 1 := by rw [hti_eq, hpar j hj]; omega
      rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
      rw [tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
      have ⟨a1, ha1, hm1⟩ := adrs_withWord2_match ha (j + 1) (by unfold MAX_SAFE_INT; omega)
      have ⟨a2, ha2, hm2⟩ := adrs_withWord3_match hm1 ((ti - 1) / 2) (by have := Nat.div_le_self (ti - 1) 2; unfold MAX_SAFE_INT; omega)
      rw [ha1, bind_ok, ha2, bind_ok]
      simp only [tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [hashH_correct hp hm2 pkSeed _]
      rfl
  rw [hloop, bind_ok]
  have hfin := (hswap height (Nat.le_refl _)).2
  simp only [Spec.climb, ← hfin, pure, Except.pure]

@[simp] theorem xmssNode_length {sp : Spec.Params} (hv : sp.Valid)
    (skSeed : Bytes) (i z : Nat) (pkSeed : Bytes) (adrs : Spec.Adrs) :
    (Spec.xmssNode sp skSeed i z pkSeed adrs).length = sp.n := by
  cases z with
  | zero => exact T_length hv _ _ _
  | succ z => exact H_length hv _ _ _

theorem xmssNode_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (skSeed pkSeed : Bytes) :
    ∀ (height index : Nat), height ≤ 9 → (index + 1) * 2 ^ height ≤ 2 ^ 9 →
      xmssNode specPrimitives p skSeed index height pkSeed a =
        .ok (Spec.xmssNode sp skSeed index height pkSeed sa) := by
  intro height
  induction height with
  | zero =>
    intro index _ hidx
    unfold xmssNode Spec.xmssNode
    simp only [beq_self_eq_true, ite_true]
    have ⟨a1, ha1, hm1⟩ := adrs_setTypeAndClear_match ha WOTS_HASH (by simp [WOTS_HASH, MAX_SAFE_INT])
    have ⟨a2, ha2, hm2⟩ := adrs_withKeypair_match hm1 index (by unfold MAX_SAFE_INT; omega)
    rw [ha1, bind_ok, ha2, bind_ok, wotsPkGen_correct hp hm2 skSeed pkSeed]
    rfl
  | succ height ih =>
    intro index hh hidx
    unfold xmssNode Spec.xmssNode
    have hne : (height + 1 == 0) = false := rfl
    simp only [hne, Bool.false_eq_true, ite_false]
    have hsub : tsSub (height + 1) 1 = .ok height :=
      tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega)
    have hidx_le : index ≤ 512 := by
      have hpow : 1 ≤ 2 ^ (height + 1) := Nat.one_le_two_pow
      have : index + 1 ≤ (index + 1) * 2 ^ (height + 1) := Nat.le_mul_of_pos_right _ hpow
      omega
    have hboundL : (2 * index + 1) * 2 ^ height ≤ 2 ^ 9 := by
      have : (2 * index + 1) * 2 ^ height ≤ (2 * index + 2) * 2 ^ height := Nat.mul_le_mul_right _ (by omega)
      have heq : (2 * index + 2) * 2 ^ height = (index + 1) * 2 ^ (height + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ height) 2, ← Nat.mul_assoc]; congr 1; omega
      omega
    have hboundR : (2 * index + 1 + 1) * 2 ^ height ≤ 2 ^ 9 := by
      have heq : (2 * index + 1 + 1) * 2 ^ height = (index + 1) * 2 ^ (height + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ height) 2, ← Nat.mul_assoc]; congr 1; omega
      omega
    split
    · rename_i he; rw [hsub] at he; cases he
    · rename_i hPrev hok; rw [hsub] at hok; cases hok
      rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
      rw [ih (2 * index) (by omega) hboundL, bind_ok]
      rw [bind_ok]
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
      rw [ih (2 * index + 1) (by omega) hboundR, bind_ok]
      have ⟨a1, ha1, hm1⟩ := adrs_setTypeAndClear_match ha TREE (by simp [TREE, MAX_SAFE_INT])
      have ⟨a2, ha2, hm2⟩ := adrs_withWord2_match hm1 (height + 1) (by unfold MAX_SAFE_INT; omega)
      have ⟨a3, ha3, hm3⟩ := adrs_withWord3_match hm2 index (by unfold MAX_SAFE_INT; omega)
      rw [ha1, bind_ok, ha2, bind_ok, ha3, bind_ok]
      simp only [tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [hashH_correct hp hm3 pkSeed _]
      rfl

theorem xor1_div_bound (idx j m : Nat) (hidx : idx < 2 ^ m) (hj : j < m) :
    (((idx / 2 ^ j) ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ m := by
  have hq_lt : idx / 2 ^ j < 2 ^ (m - j) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact hidx
  have h1_lt : 1 < 2 ^ (m - j) := by
    have : 2 ^ 1 ≤ 2 ^ (m - j) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hxor_lt : (idx / 2 ^ j) ^^^ 1 < 2 ^ (m - j) := Nat.xor_lt_two_pow hq_lt h1_lt
  calc (((idx / 2 ^ j) ^^^ 1) + 1) * 2 ^ j
      ≤ 2 ^ (m - j) * 2 ^ j := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hxor_lt)
    _ = 2 ^ m := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]

@[simp] theorem xmssSign_length {sp : Spec.Params} (hv : sp.Valid)
    (msg skSeed : Bytes) (idx : Nat) (pkSeed : Bytes) (adrs : Spec.Adrs) :
    (Spec.xmssSign sp msg skSeed idx pkSeed adrs).length = sp.xmssSigBytes := by
  unfold Spec.xmssSign Spec.Params.xmssSigBytes
  rw [List.length_append, wotsSign_length hv]
  have h1 : ∀ (l : List Nat) (f : Nat → Bytes), (∀ x ∈ l, (f x).length = sp.n) → (l.flatMap f).length = l.length * sp.n := by
    intro l f hf; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hf hd (by simp), ih (fun x hx => hf x (by simp [hx])), Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [h1 _ _ (fun j _ => xmssNode_length hv _ _ _ _ _), List.length_range, Nat.add_mul]

theorem xmssSign_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (msg skSeed pkSeed : Bytes) (idx : Nat)
    (hmsg : msg.length = sp.n) (hidx : idx < 2 ^ sp.hp) :
    xmssSign specPrimitives p msg skSeed idx pkSeed a =
      .ok (Spec.xmssSign sp msg skSeed idx pkSeed sa) := by
  have hhp := hp.hp_eq; have hhp_le := hp.valid.hp_le
  have hpow9 : 2 ^ sp.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp_le
  simp only [xmssSign, hhp]
  have hmap : tsMapRange sp.hp (fun j => do
      let __t1 ← tsUshr32 idx j
      let __t2 ← tsBitXor32 __t1 1
      let siblingIndex : Nat := __t2
      let __r3 ← xmssNode specPrimitives p skSeed siblingIndex j pkSeed a
      pure __r3) =
      .ok ((List.range sp.hp).map fun j =>
        Spec.xmssNode sp skSeed ((idx / 2 ^ j) ^^^ 1) j pkSeed sa) := by
    apply tsMapRange_eq_map _ _ sp.hp (by unfold MAX_SAFE_INT; omega)
    intro j hj
    rw [tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok]
    have hushr : idx >>> j = idx / 2 ^ j := Nat.shiftRight_eq_div_pow idx j
    have hushr_lt : idx >>> j < U32_LIMIT := by
      rw [hushr]; have := Nat.div_le_self idx (2 ^ j); unfold U32_LIMIT; omega
    rw [tsBitXor32_ok hushr_lt (by unfold U32_LIMIT; omega), bind_ok, hushr]
    have hxb : (((idx / 2 ^ j) ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ 9 := Nat.le_trans (xor1_div_bound idx j sp.hp hidx hj) hpow9
    rw [xmssNode_correct hp ha skSeed pkSeed j ((idx / 2 ^ j) ^^^ 1) (by omega) hxb]
  rw [hmap, bind_ok]
  have ⟨a1, ha1, hm1⟩ := adrs_setTypeAndClear_match ha WOTS_HASH (by simp [WOTS_HASH, MAX_SAFE_INT])
  have ⟨a2, ha2, hm2⟩ := adrs_withKeypair_match hm1 idx (by unfold MAX_SAFE_INT; omega)
  rw [ha1, bind_ok, ha2, bind_ok, wotsSign_correct hp hm2 msg skSeed pkSeed hmsg, bind_ok]
  simp [tsBytesConcat, Spec.xmssSign, List.flatMap, WOTS_HASH, Spec.WOTS_HASH, bind_ok]

@[simp] theorem xmssPkFromSig_length {sp : Spec.Params} (hv : sp.Valid)
    (idx : Nat) (sig msg pkSeed : Bytes) (adrs : Spec.Adrs) :
    (Spec.xmssPkFromSig sp idx sig msg pkSeed adrs).length = sp.n := by
  unfold Spec.xmssPkFromSig
  exact climb_length hv _ _ _ _ _ _ _ (T_length hv _ _ _)

theorem xmssPkFromSig_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (idx : Nat) (sig msg pkSeed : Bytes)
    (hsig : sig.length = sp.xmssSigBytes) (hmsg : msg.length = sp.n) (hidx : idx < 2 ^ sp.hp) :
    xmssPkFromSig specPrimitives p idx sig msg pkSeed a =
      .ok (Spec.xmssPkFromSig sp idx sig msg pkSeed sa) := by
  have hlen := hp.len_eq; have hn := hp.n_eq; have hhp := hp.hp_eq
  have hlen_le := valid_len_le hp.valid; have hn_le := valid_n_le hp.valid; have hhp_le := hp.valid.hp_le
  have hsig_eq : sp.xmssSigBytes = sp.len * sp.n + sp.hp * sp.n := by simp [Spec.Params.xmssSigBytes, Nat.add_mul]
  have hpow9 : 2 ^ sp.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp_le
  simp only [xmssPkFromSig, hlen, hn, hhp]
  have hwl_le : sp.len * sp.n ≤ 67 * 32 := Nat.mul_le_mul hlen_le hn_le
  have hal_le : sp.hp * sp.n ≤ 9 * 32 := Nat.mul_le_mul hhp_le hn_le
  rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsBytesSlice_ok (by omega) (by rw [hsig, hsig_eq]; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsBytesSlice_ok (by omega) (by rw [hsig, hsig_eq]; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  have ⟨a1, ha1, hm1⟩ := adrs_setTypeAndClear_match ha WOTS_HASH (by simp [WOTS_HASH, MAX_SAFE_INT])
  have ⟨a2, ha2, hm2⟩ := adrs_withKeypair_match hm1 idx (by unfold MAX_SAFE_INT; omega)
  rw [ha1, bind_ok, ha2, bind_ok]
  have hwsig_len : ((sig.drop 0).take (sp.len * sp.n - 0)).length = sp.len * sp.n := by
    simp; rw [hsig, hsig_eq]; omega
  have hauth_len : ((sig.drop (sp.len * sp.n)).take (sp.len * sp.n + sp.hp * sp.n - sp.len * sp.n)).length = sp.hp * sp.n := by
    simp [Nat.add_sub_cancel_left]; rw [hsig, hsig_eq]; omega
  rw [wotsPkFromSig_correct hp hm2 _ msg pkSeed hwsig_len hmsg, bind_ok]
  have ⟨a3, ha3, hm3⟩ := adrs_setTypeAndClear_match ha TREE (by simp [TREE, MAX_SAFE_INT])
  rw [ha3, bind_ok]
  rw [climb_correct hp hm3 _ _ pkSeed idx idx sp.hp (by omega) (by omega) (by omega) hauth_len (fun _ _ => rfl)]
  simp [Spec.xmssPkFromSig, Nat.add_sub_cancel_left, WOTS_HASH, Spec.WOTS_HASH, TREE, Spec.TREE]

end Proofs.Xmss
