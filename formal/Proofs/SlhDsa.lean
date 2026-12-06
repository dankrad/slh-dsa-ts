import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Core
import Proofs.Params
import Proofs.Bytes
import Proofs.Address
import Proofs.Hashes
import Proofs.Wots
import Proofs.Xmss
import Proofs.Fors
import Proofs.SpecRoundTrip
import Proofs.Primitives
import Proofs.VerifiedCore

namespace Proofs.SlhDsa

open CoreTS
open Generated.Core
open Proofs.Params
open Proofs.Bytes
open Proofs.Address
open Proofs.Hashes
open Proofs.Wots
open Proofs.Xmss
open Proofs.Fors

/-! ## Hypertree signing & verification -/

private def htSignSpecStep (sp : Spec.Params) (skSeed pkSeed : Bytes)
    (st : Bytes × Bytes × Nat × Nat) (j : Nat) : Bytes × Bytes × Nat × Nat :=
  let (sig, root, tree, leaf) := st
  let adrs := { Spec.Adrs.zero with layer := j, tree := tree }
  let s := Spec.xmssSign sp root skSeed leaf pkSeed adrs
  (sig ++ s, Spec.xmssPkFromSig sp leaf s root pkSeed adrs, tree >>> sp.hp, tree % 2 ^ sp.hp)

private theorem htSign_spec_inv (sp : Spec.Params) (hv : sp.Valid)
    (msg skSeed pkSeed : Bytes) (idxTree idxLeaf : Nat)
    (hmsg : msg.length = sp.n) (hleaf : idxLeaf < 2 ^ sp.hp) (m : Nat) :
    let st := (List.range m).foldl (htSignSpecStep sp skSeed pkSeed) ([], msg, idxTree, idxLeaf)
    st.2.1.length = sp.n ∧ st.2.2.2 < 2 ^ sp.hp := by
  induction m with
  | zero => exact ⟨hmsg, hleaf⟩
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [htSignSpecStep]
    exact ⟨xmssPkFromSig_length hv _ _ _ _ _, Nat.mod_lt _ (Nat.two_pow_pos sp.hp)⟩

theorem htSign_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (msg skSeed pkSeed : Bytes) (idxTree idxLeaf : Nat)
    (hmsg : msg.length = sp.n) (hleaf : idxLeaf < 2 ^ sp.hp) :
    htSign specPrimitives p msg skSeed pkSeed idxTree idxLeaf =
      .ok (Spec.htSign sp msg skSeed pkSeed idxTree idxLeaf) := by
  have hd := hp.d_eq; have hhp := hp.hp_eq
  have hd_le := hp.valid.d_le; have hhp_le := hp.valid.hp_le
  have hpow9 : 2 ^ sp.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp_le
  simp only [htSign, hd, hhp]
  rw [tsBigOfNum_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
  have hshl : 1 <<< sp.hp = 2 ^ sp.hp := by simp [Nat.shiftLeft_eq]
  simp only [tsBigShl, bind_ok, hshl]
  rw [tsBigSub_ok Nat.one_le_two_pow, bind_ok]
  let pureStep : List Bytes × Bytes × Nat × Nat → Nat → List Bytes × Bytes × Nat × Nat :=
    fun (chunks, root, leaf, tree) j =>
      let adrs := { Spec.Adrs.zero with layer := j, tree := tree }
      let s := Spec.xmssSign sp root skSeed leaf pkSeed adrs
      if j + 1 < sp.d then
        (chunks ++ [s], Spec.xmssPkFromSig sp leaf s root pkSeed adrs, tree % 2 ^ sp.hp, tree >>> sp.hp)
      else
        (chunks ++ [s], root, leaf, tree)
  have hrel : ∀ k, k ≤ sp.d →
      let lhs := (List.range k).foldl pureStep ([], msg, idxLeaf, idxTree)
      let rhs := (List.range k).foldl (htSignSpecStep sp skSeed pkSeed) ([], msg, idxTree, idxLeaf)
      lhs.1.flatten = rhs.1 ∧ (k < sp.d → lhs.2.1 = rhs.2.1 ∧ lhs.2.2.1 = rhs.2.2.2 ∧ lhs.2.2.2 = rhs.2.2.1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ⟨hfl, hst⟩ := ih (by omega)
      have ⟨hr, hl, ht⟩ := hst (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.foldl pureStep ([], msg, idxLeaf, idxTree) (List.range k)) = L at hfl hr hl ht ⊢
      generalize (List.foldl (htSignSpecStep sp skSeed pkSeed) ([], msg, idxTree, idxLeaf) (List.range k)) = R at hfl hr hl ht ⊢
      rcases L with ⟨Lc, Lr, Ll, Lt⟩
      rcases R with ⟨Rs, Rr, Rt, Rl⟩
      dsimp only at hfl hr hl ht
      subst hr hl ht
      dsimp only [pureStep, htSignSpecStep]
      by_cases hlt : k + 1 < sp.d
      · simp only [hlt, ite_true, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, hfl]
        exact ⟨trivial, fun _ => ⟨trivial, trivial, trivial⟩⟩
      · simp only [hlt, ite_false, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, hfl]
        exact ⟨trivial, fun h => False.elim h⟩
  have hloop : tsForRange sp.d ([], msg, idxLeaf, idxTree) (fun (sigChunks, root, leaf, tree) j => do
      let __r4 ← withLayerTree j tree
      let adrs : Adrs := __r4
      let __r5 ← xmssSign specPrimitives p root skSeed leaf pkSeed adrs
      let s : Bytes := __r5
      let sigChunks := sigChunks ++ [s]
      let __t6 ← tsAdd j 1
      let (root, leaf, tree) ← if (__t6 < sp.d) then do
        let __r7 ← xmssPkFromSig specPrimitives p leaf s root pkSeed adrs
        let root := __r7
        let __t8 ← tsBigBitAnd tree (2 ^ sp.hp - 1)
        let __r9 ← tsNumOfBig __t8
        let leaf := __r9
        let __t10 ← tsBigShr tree sp.hp
        let tree := __t10
        pure (root, leaf, tree)
      else pure (root, leaf, tree)
      pure (sigChunks, root, leaf, tree)) =
      .ok ((List.range sp.d).foldl pureStep ([], msg, idxLeaf, idxTree)) := by
    apply tsForRange_eq_foldl _ pureStep sp.d ([], msg, idxLeaf, idxTree) (by unfold MAX_SAFE_INT; omega)
    intro j st hj hst
    rcases st with ⟨chunks, root, leaf, tree⟩
    have hst' := (hrel j (by omega)).2 hj
    rw [← hst] at hst'
    dsimp only at hst'
    have hinv := htSign_spec_inv sp hp.valid msg skSeed pkSeed idxTree idxLeaf hmsg hleaf j
    have hroot_len : root.length = sp.n := by rw [hst'.1]; exact hinv.1
    have hleaf_lt : leaf < 2 ^ sp.hp := by rw [hst'.2.1]; exact hinv.2
    have ⟨ad, had_eq, had_m⟩ := adrs_withLayerTree_match j tree (by unfold MAX_SAFE_INT; omega)
    dsimp only
    rw [had_eq, bind_ok, xmssSign_correct hp had_m root skSeed pkSeed leaf hroot_len hleaf_lt, bind_ok]
    rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    by_cases hlt : j + 1 < sp.d
    · simp only [hlt, ite_true, pureStep]
      rw [xmssPkFromSig_correct hp had_m leaf _ root pkSeed (xmssSign_length hp.valid _ _ _ _ _) hroot_len hleaf_lt, bind_ok]
      simp only [tsBigBitAnd, bind_ok, nat_and_two_pow_sub_one]
      have hmod_safe : tree % 2 ^ sp.hp ≤ MAX_SAFE_INT := by
        have := Nat.mod_lt tree (Nat.two_pow_pos sp.hp); unfold MAX_SAFE_INT; omega
      rw [tsNumOfBig_ok hmod_safe, bind_ok]
      simp [tsBigShr]; rfl
    · simp only [hlt, ite_false, pureStep, bind_ok, pure, Except.pure]
  rw [hloop, bind_ok]
  have hfin := (hrel sp.d (Nat.le_refl _)).1
  simp only [tsBytesConcat]
  exact congrArg Except.ok hfin

private def htVerifySpecStep (sp : Spec.Params) (sig pkSeed : Bytes)
    (st : Bytes × Nat × Nat) (j : Nat) : Bytes × Nat × Nat :=
  let (node, tree, leaf) := st
  let adrs := { Spec.Adrs.zero with layer := j, tree := tree }
  let s := (sig.drop (j * sp.xmssSigBytes)).take sp.xmssSigBytes
  (Spec.xmssPkFromSig sp leaf s node pkSeed adrs, tree >>> sp.hp, tree % 2 ^ sp.hp)

private theorem htVerify_spec_inv (sp : Spec.Params) (hv : sp.Valid)
    (msg sig pkSeed : Bytes) (idxTree idxLeaf : Nat)
    (hmsg : msg.length = sp.n) (hleaf : idxLeaf < 2 ^ sp.hp) (m : Nat) :
    let st := (List.range m).foldl (htVerifySpecStep sp sig pkSeed) (msg, idxTree, idxLeaf)
    st.1.length = sp.n ∧ st.2.2 < 2 ^ sp.hp := by
  induction m with
  | zero => exact ⟨hmsg, hleaf⟩
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [htVerifySpecStep]
    exact ⟨xmssPkFromSig_length hv _ _ _ _ _, Nat.mod_lt _ (Nat.two_pow_pos sp.hp)⟩

theorem htVerify_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (msg sig pkSeed pkRoot : Bytes) (idxTree idxLeaf : Nat)
    (hmsg : msg.length = sp.n) (hsig : sig.length = sp.d * sp.xmssSigBytes) (hleaf : idxLeaf < 2 ^ sp.hp) :
    htVerify specPrimitives p msg sig pkSeed idxTree idxLeaf pkRoot =
      .ok (Spec.htVerify sp msg sig pkSeed idxTree idxLeaf pkRoot) := by
  have hd := hp.d_eq; have hhp := hp.hp_eq; have hx := hp.xmssSigBytes_eq
  have hd_le := hp.valid.d_le; have hhp_le := hp.valid.hp_le
  have hx_le := valid_xmssSigBytes_le hp.valid
  have hpow9 : 2 ^ sp.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp_le
  simp only [htVerify, hd, hhp, hx]
  rw [tsBigOfNum_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
  have hshl : 1 <<< sp.hp = 2 ^ sp.hp := by simp [Nat.shiftLeft_eq]
  simp only [tsBigShl, bind_ok, hshl]
  rw [tsBigSub_ok Nat.one_le_two_pow, bind_ok]
  let pureStep : Bytes × Nat × Nat → Nat → Bytes × Nat × Nat :=
    fun (node, leaf, tree) j =>
      let adrs := { Spec.Adrs.zero with layer := j, tree := tree }
      let s := (sig.drop (j * sp.xmssSigBytes)).take sp.xmssSigBytes
      (Spec.xmssPkFromSig sp leaf s node pkSeed adrs, tree % 2 ^ sp.hp, tree >>> sp.hp)
  have hswap : ∀ k,
      let lhs := (List.range k).foldl pureStep (msg, idxLeaf, idxTree)
      let rhs := (List.range k).foldl (htVerifySpecStep sp sig pkSeed) (msg, idxTree, idxLeaf)
      lhs.1 = rhs.1 ∧ lhs.2.1 = rhs.2.2 ∧ lhs.2.2 = rhs.2.1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.foldl pureStep (msg, idxLeaf, idxTree) (List.range k)) = L at ih ⊢
      generalize (List.foldl (htVerifySpecStep sp sig pkSeed) (msg, idxTree, idxLeaf) (List.range k)) = R at ih ⊢
      rcases L with ⟨Ln, Ll, Lt⟩
      rcases R with ⟨Rn, Rt, Rl⟩
      dsimp only at ih
      rcases ih with ⟨h1, h2, h3⟩
      subst h1 h2 h3
      exact ⟨rfl, rfl, rfl⟩
  have hloop : tsForRange sp.d (msg, idxLeaf, idxTree) (fun (node, leaf, tree) j => do
      let __r4 ← withLayerTree j tree
      let adrs : Adrs := __r4
      let __t5 ← tsMul j sp.xmssSigBytes
      let offset : Nat := __t5
      let __t6 ← tsAdd offset sp.xmssSigBytes
      let __r7 ← tsBytesSlice sig offset __t6
      let s : Bytes := __r7
      let __r8 ← xmssPkFromSig specPrimitives p leaf s node pkSeed adrs
      let node := __r8
      let __t9 ← tsBigBitAnd tree (2 ^ sp.hp - 1)
      let __r10 ← tsNumOfBig __t9
      let leaf := __r10
      let __t11 ← tsBigShr tree sp.hp
      let tree := __t11
      pure (node, leaf, tree)) =
      .ok ((List.range sp.d).foldl pureStep (msg, idxLeaf, idxTree)) := by
    apply tsForRange_eq_foldl _ pureStep sp.d (msg, idxLeaf, idxTree) (by unfold MAX_SAFE_INT; omega)
    intro j st hj hst
    rcases st with ⟨node, leaf, tree⟩
    have hsw := hswap j; rw [← hst] at hsw; dsimp only at hsw
    have hinv := htVerify_spec_inv sp hp.valid msg sig pkSeed idxTree idxLeaf hmsg hleaf j
    have hnode_len : node.length = sp.n := by rw [hsw.1]; exact hinv.1
    have hleaf_lt : leaf < 2 ^ sp.hp := by rw [hsw.2.1]; exact hinv.2
    have ⟨ad, had_eq, had_m⟩ := adrs_withLayerTree_match j tree (by unfold MAX_SAFE_INT; omega)
    have hoff_le : (j + 1) * sp.xmssSigBytes ≤ sp.d * sp.xmssSigBytes := Nat.mul_le_mul_right _ hj
    have htotal_le : sp.d * sp.xmssSigBytes ≤ 22 * 2432 := Nat.mul_le_mul hd_le hx_le
    have heq_end : j * sp.xmssSigBytes + sp.xmssSigBytes = (j + 1) * sp.xmssSigBytes := by rw [Nat.add_mul, Nat.one_mul]
    dsimp only
    rw [had_eq, bind_ok]
    rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [tsBytesSlice_ok (by omega) (by rw [hsig]; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    have hs_len : ((sig.drop (j * sp.xmssSigBytes)).take (j * sp.xmssSigBytes + sp.xmssSigBytes - j * sp.xmssSigBytes)).length = sp.xmssSigBytes := by
      simp [Nat.add_sub_cancel_left]; rw [hsig]; omega
    rw [xmssPkFromSig_correct hp had_m leaf _ node pkSeed hs_len hnode_len hleaf_lt, bind_ok]
    simp only [tsBigBitAnd, bind_ok, nat_and_two_pow_sub_one]
    have hmod_safe : tree % 2 ^ sp.hp ≤ MAX_SAFE_INT := by
      have := Nat.mod_lt tree (Nat.two_pow_pos sp.hp); unfold MAX_SAFE_INT; omega
    rw [tsNumOfBig_ok hmod_safe, bind_ok]
    simp [tsBigShr, pureStep, Nat.add_sub_cancel_left]; rfl
  rw [hloop, bind_ok]
  have hfin := (hswap sp.d).1
  exact congrArg Except.ok (congrArg (· == pkRoot) hfin)

/-! ## Internal & External SLH-DSA (Algorithms 18, 19, 20, 22, 24) -/

private theorem forsPkFromSig_length {sp : Spec.Params} (hv : sp.Valid) (sig md pkSeed : Bytes) (adrs : Spec.Adrs) :
    (Spec.forsPkFromSig sp sig md pkSeed adrs).length = sp.n := T_length hv _ _ _

theorem keygenInternalCore_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (skSeed skPrf pkSeed : Bytes) :
    keygenInternalCore specPrimitives p skSeed skPrf pkSeed =
      let (sk, pk) := Spec.slhKeygenInternal sp skSeed skPrf pkSeed
      .ok { secretKey := sk, publicKey := pk } := by
  have hd := hp.d_eq; have hhp := hp.hp_eq
  have hd_ge := hp.valid.d_ge; have hd_le := hp.valid.d_le; have hhp_le := hp.valid.hp_le
  have hpow9 : 2 ^ sp.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp_le
  simp only [keygenInternalCore, hd, hhp]
  rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
  have ⟨ad, had_eq, had_m⟩ := adrs_withLayerTree_match (sp.d - 1) 0 (by unfold MAX_SAFE_INT; omega)
  rw [had_eq, bind_ok]
  rw [xmssNode_correct hp had_m skSeed pkSeed sp.hp 0 hhp_le (by omega), bind_ok]
  simp [tsBytesConcat, Spec.slhKeygenInternal, Spec.Adrs.zero, List.append_assoc, bind_ok]; rfl

theorem signInternalCore_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (msg sk addrnd : Bytes) (hsk : sk.length = 4 * sp.n) :
    signInternalCore specPrimitives p msg sk addrnd =
      .ok (Spec.slhSignInternal sp msg sk addrnd) := by
  have hn_le := valid_n_le hp.valid; have hmd := hp.mdBytes_eq; have hmd_le := valid_mdBytes_le hp.valid
  have hm_eq := hp.valid.m_eq; have hhp_le := hp.valid.hp_le
  have hdiv := valid_h_div_d hp.valid
  have hpow9 : 2 ^ sp.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp_le
  simp only [signInternalCore, hmd]
  rw [block_correct p sp hp sk 0 (by omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [block_correct p sp hp sk 1 (by omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [block_correct p sp hp sk 2 (by omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [block_correct p sp hp sk 3 (by omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [hashPRFmsg_correct hp _ _ _, bind_ok]
  rw [hashHmsg_correct hp _ _ _ _, bind_ok]
  let dg := Spec.Hmsg sp (Spec.PRFmsg sp (Spec.block sp sk 1) addrnd msg) (Spec.block sp sk 2) (Spec.block sp sk 3) msg
  change (do
    let __r7 ← tsBytesSlice dg 0 sp.mdBytes
    let __r8 ← digestTree p dg
    let __r9 ← digestLeaf p dg
    let __r10 ← withLayerTree 0 __r8
    let __r11 ← setTypeAndClear __r10 FORS_TREE
    let __r12 ← withKeypair __r11 __r9
    let __r13 ← forsSign specPrimitives p __r7 (Spec.block sp sk 0) (Spec.block sp sk 2) __r12
    let __r14 ← forsPkFromSig specPrimitives p __r13 __r7 (Spec.block sp sk 2) __r12
    let __r15 ← htSign specPrimitives p __r14 (Spec.block sp sk 0) (Spec.block sp sk 2) __r8 __r9
    tsBytesConcat [Spec.PRFmsg sp (Spec.block sp sk 1) addrnd msg, __r13, __r15]) = .ok (Spec.slhSignInternal sp msg sk addrnd)
  have hdg_len : dg.length = sp.m := Hmsg_length _ _ _ _
  rw [tsBytesSlice_ok (by omega) (by rw [hdg_len, hm_eq]; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [digestTree_correct p sp hp dg hdg_len, bind_ok]
  rw [digestLeaf_correct p sp hp dg hdg_len, bind_ok]
  have hleaf_lt : Spec.digestLeaf sp dg < 2 ^ sp.hp := by
    simp only [Spec.digestLeaf, hdiv]; exact Nat.mod_lt _ (Nat.two_pow_pos sp.hp)
  have ⟨a0, ha0, hm0⟩ := adrs_withLayerTree_match 0 (Spec.digestTree sp dg) (by simp [MAX_SAFE_INT])
  have ⟨a1, ha1, hm1⟩ := adrs_setTypeAndClear_match hm0 FORS_TREE (by simp [FORS_TREE, MAX_SAFE_INT])
  have ⟨a2, ha2, hm2⟩ := adrs_withKeypair_match hm1 (Spec.digestLeaf sp dg) (by unfold MAX_SAFE_INT; omega)
  rw [ha0, bind_ok, ha1, bind_ok, ha2, bind_ok]
  have hmd_len : ((dg.drop 0).take (sp.mdBytes - 0)).length = sp.mdBytes := by
    simp [hdg_len, hm_eq]; omega
  rw [forsSign_correct hp hm2 _ _ _ hmd_len, bind_ok]
  rw [forsPkFromSig_correct hp hm2 _ _ _ (forsSign_length hp.valid _ _ _ _) hmd_len, bind_ok]
  rw [htSign_correct hp _ _ _ _ _ (forsPkFromSig_length hp.valid _ _ _ _) hleaf_lt, bind_ok]
  simp [tsBytesConcat, Spec.slhSignInternal, dg, Spec.Adrs.zero, FORS_TREE, Spec.FORS_TREE, List.append_assoc]

private theorem sigBytes_split (sp : Spec.Params) (hv : sp.Valid) :
    sp.sigBytes = sp.n + sp.forsSigBytes + sp.d * sp.xmssSigBytes := by
  simp only [Spec.Params.sigBytes, Spec.Params.forsSigBytes, Spec.Params.xmssSigBytes]
  have hh := hv.h_eq
  have h1 : (sp.len + sp.hp) * sp.n = sp.len * sp.n + sp.hp * sp.n := Nat.add_mul _ _ _
  have h2 : sp.d * (sp.len * sp.n + sp.hp * sp.n) = sp.d * (sp.len * sp.n) + sp.d * (sp.hp * sp.n) := Nat.mul_add _ _ _
  rw [hh, h1, h2]
  have h3 : (1 + sp.k * (1 + sp.a) + sp.d * sp.hp + sp.d * sp.len) * sp.n =
      sp.n + sp.k * (1 + sp.a) * sp.n + (sp.d * sp.hp) * sp.n + (sp.d * sp.len) * sp.n := by
    simp [Nat.add_mul, Nat.one_mul]
  rw [h3, Nat.mul_assoc sp.d sp.hp sp.n, Nat.mul_assoc sp.d sp.len sp.n]
  omega

theorem verifyInternalCore_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (msg sig pk : Bytes) (hsig_safe : sig.length ≤ MAX_SAFE_INT) (hpk : pk.length = 2 * sp.n) :
    verifyInternalCore specPrimitives p msg sig pk =
      .ok (Spec.slhVerifyInternal sp msg sig pk) := by
  have hsb := hp.sigBytes_eq; have hn := hp.n_eq; have hf := hp.forsSigBytes_eq; have hmd := hp.mdBytes_eq
  have hn_le := valid_n_le hp.valid; have hf_le := valid_forsSigBytes_le hp.valid
  have hsb_le := valid_sigBytes_le hp.valid; have hmd_le := valid_mdBytes_le hp.valid
  have hm_eq := hp.valid.m_eq; have hhp_le := hp.valid.hp_le; have hdiv := valid_h_div_d hp.valid
  have hpow9 : 2 ^ sp.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp_le
  have hsplit := sigBytes_split sp hp.valid
  simp only [verifyInternalCore, hsb, hn, hf, hmd]
  rw [tsBytesLen_ok hsig_safe, bind_ok]
  by_cases hlen : sig.length = sp.sigBytes
  · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ite_false, Spec.slhVerifyInternal, ne_eq, not_true_eq_false]
    rw [block_correct p sp hp pk 0 (by omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [block_correct p sp hp pk 1 (by omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [tsBytesSlice_ok (by omega) (by omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [tsBytesSlice_ok (by omega) (by omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [bind_ok, bind_ok]
    rw [tsBytesSlice_ok (by omega) (by omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [hashHmsg_correct hp _ _ _ _, bind_ok]
    let dg := Spec.Hmsg sp ((sig.drop 0).take (sp.n - 0)) (Spec.block sp pk 0) (Spec.block sp pk 1) msg
    have hdg_len : dg.length = sp.m := Hmsg_length _ _ _ _
    rw [tsBytesSlice_ok (by omega) (by rw [hdg_len, hm_eq]; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [digestTree_correct p sp hp dg hdg_len, bind_ok]
    rw [digestLeaf_correct p sp hp dg hdg_len, bind_ok]
    have hleaf_lt : Spec.digestLeaf sp dg < 2 ^ sp.hp := by
      simp only [Spec.digestLeaf, hdiv]; exact Nat.mod_lt _ (Nat.two_pow_pos sp.hp)
    have ⟨a0, ha0, hm0⟩ := adrs_withLayerTree_match 0 (Spec.digestTree sp dg) (by simp [MAX_SAFE_INT])
    have ⟨a1, ha1, hm1⟩ := adrs_setTypeAndClear_match hm0 FORS_TREE (by simp [FORS_TREE, MAX_SAFE_INT])
    have ⟨a2, ha2, hm2⟩ := adrs_withKeypair_match hm1 (Spec.digestLeaf sp dg) (by unfold MAX_SAFE_INT; omega)
    rw [ha0, bind_ok, ha1, bind_ok, ha2, bind_ok]
    have hmd_len : ((dg.drop 0).take (sp.mdBytes - 0)).length = sp.mdBytes := by
      simp [hdg_len, hm_eq]; omega
    have hsf_len : ((sig.drop sp.n).take (sp.n + sp.forsSigBytes - sp.n)).length = sp.forsSigBytes := by
      simp [Nat.add_sub_cancel_left]; omega
    have hht_len : ((sig.drop (sp.n + sp.forsSigBytes)).take (sp.sigBytes - (sp.n + sp.forsSigBytes))).length = sp.d * sp.xmssSigBytes := by
      simp; omega
    have hht_eq : (sig.drop (sp.n + sp.forsSigBytes)).take (sp.sigBytes - (sp.n + sp.forsSigBytes)) = sig.drop (sp.n + sp.forsSigBytes) := by
      rw [List.take_of_length_le]; simp [hlen]
    rw [forsPkFromSig_correct hp hm2 _ _ _ hsf_len hmd_len, bind_ok]
    rw [htVerify_correct hp _ _ _ _ _ _ (forsPkFromSig_length hp.valid _ _ _ _) hht_len hleaf_lt]
    simp [dg, Nat.add_sub_cancel_left, hht_eq, Spec.Adrs.zero, FORS_TREE, Spec.FORS_TREE]
  · have hbne : (sig.length != sp.sigBytes) = true := bne_iff_ne.mpr hlen
    simp [hbne, Spec.slhVerifyInternal, hlen]; rfl

theorem signCore_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (msg ctx sk addrnd : Bytes) (hctx_safe : ctx.length ≤ MAX_SAFE_INT) (hsk : sk.length = 4 * sp.n) :
    signCore specPrimitives p msg ctx sk addrnd =
      .ok (Spec.slhSign sp msg ctx sk addrnd) := by
  simp only [signCore, tsBytesLen_ok hctx_safe, bind_ok]
  by_cases hgt : ctx.length > 255
  · simp [hgt, Spec.slhSign]; rfl
  · simp only [hgt, ite_false, Spec.slhSign]
    rw [withContext_correct msg ctx (by omega), bind_ok]
    rw [signInternalCore_correct hp _ sk addrnd hsk]
    rfl

theorem verifyCore_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (msg sig ctx pk : Bytes)
    (hctx_safe : ctx.length ≤ MAX_SAFE_INT) (hsig_safe : sig.length ≤ MAX_SAFE_INT) (hpk : pk.length = 2 * sp.n) :
    verifyCore specPrimitives p msg sig ctx pk =
      .ok (Spec.slhVerify sp msg sig ctx pk) := by
  simp only [verifyCore, tsBytesLen_ok hctx_safe, bind_ok]
  by_cases hgt : ctx.length > 255
  · simp [hgt, Spec.slhVerify]; rfl
  · simp only [hgt, ite_false, Spec.slhVerify]
    rw [withContext_correct msg ctx (by omega), bind_ok]
    rw [verifyInternalCore_correct hp _ sig pk hsig_safe hpk]

/-! ## Instantiated end-to-end theorems for all 12 pure FIPS 205 parameter sets -/

def EndToEndCorrect (genParam : TSM CoreTS.Parameters) (sp : Spec.Params) : Prop :=
  ∃ p, genParam = .ok p ∧
    (∀ skSeed skPrf pkSeed,
      keygenInternalCore specPrimitives p skSeed skPrf pkSeed =
        let (sk, pk) := Spec.slhKeygenInternal sp skSeed skPrf pkSeed
        .ok { secretKey := sk, publicKey := pk }) ∧
    (∀ msg ctx sk addrnd, ctx.length ≤ MAX_SAFE_INT → sk.length = 4 * sp.n →
      signCore specPrimitives p msg ctx sk addrnd = .ok (Spec.slhSign sp msg ctx sk addrnd)) ∧
    (∀ msg sig ctx pk, ctx.length ≤ MAX_SAFE_INT → sig.length ≤ MAX_SAFE_INT → pk.length = 2 * sp.n →
      verifyCore specPrimitives p msg sig ctx pk = .ok (Spec.slhVerify sp msg sig ctx pk))

private theorem mk_end_to_end (genParam : TSM CoreTS.Parameters) (sp : Spec.Params)
    (h : ∃ p, genParam = .ok p ∧ ParamsMatch p sp) : EndToEndCorrect genParam sp := by
  rcases h with ⟨p, hok, hm⟩
  exact ⟨p, hok, fun a b c => keygenInternalCore_correct hm a b c,
    fun m c sk r hc hs => signCore_correct hm m c sk r hc hs,
    fun m s c pk hc hs hp => verifyCore_correct hm m s c pk hc hs hp⟩

theorem slh_dsa_sha2_128s_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHA2_128S Spec.sha2_128s :=
  mk_end_to_end _ _ sha2_128s_matches
theorem slh_dsa_sha2_128f_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHA2_128F Spec.sha2_128f :=
  mk_end_to_end _ _ sha2_128f_matches
theorem slh_dsa_sha2_192s_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHA2_192S Spec.sha2_192s :=
  mk_end_to_end _ _ sha2_192s_matches
theorem slh_dsa_sha2_192f_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHA2_192F Spec.sha2_192f :=
  mk_end_to_end _ _ sha2_192f_matches
theorem slh_dsa_sha2_256s_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHA2_256S Spec.sha2_256s :=
  mk_end_to_end _ _ sha2_256s_matches
theorem slh_dsa_sha2_256f_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHA2_256F Spec.sha2_256f :=
  mk_end_to_end _ _ sha2_256f_matches
theorem slh_dsa_shake_128s_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHAKE_128S Spec.shake_128s :=
  mk_end_to_end _ _ shake_128s_matches
theorem slh_dsa_shake_128f_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHAKE_128F Spec.shake_128f :=
  mk_end_to_end _ _ shake_128f_matches
theorem slh_dsa_shake_192s_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHAKE_192S Spec.shake_192s :=
  mk_end_to_end _ _ shake_192s_matches
theorem slh_dsa_shake_192f_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHAKE_192F Spec.shake_192f :=
  mk_end_to_end _ _ shake_192f_matches
theorem slh_dsa_shake_256s_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHAKE_256S Spec.shake_256s :=
  mk_end_to_end _ _ shake_256s_matches
theorem slh_dsa_shake_256f_correct : EndToEndCorrect Generated.Params.SLH_DSA_SHAKE_256F Spec.shake_256f :=
  mk_end_to_end _ _ shake_256f_matches



/-! ## Self-contained verified-primitives + full 5-function + round-trip completeness theorems -/

/-- Full 5-function functional correctness + round-trip completeness using the verified
pure-TS cryptographic primitives from \`src/primitives.ts\` (no OpenSSL hash assumption). -/
def SelfContainedCorrect (genParam : TSM CoreTS.Parameters) (sp : Spec.Params) : Prop :=
  ∃ p, genParam = .ok p ∧
    -- 1. Keygen (internal)
    (∀ skSeed skPrf pkSeed, skSeed.length = sp.n → skPrf.length = sp.n → pkSeed.length = sp.n →
      keygenInternalCore Proofs.Primitives.verifiedPrimitives p skSeed skPrf pkSeed =
        let (sk, pk) := Spec.slhKeygenInternal sp skSeed skPrf pkSeed
        .ok { secretKey := sk, publicKey := pk }) ∧
    -- 2. Sign (internal)
    (∀ msg sk addrnd, msg.length ≤ 2 ^ 47 → sk.length = 4 * sp.n → addrnd.length = sp.n →
      signInternalCore Proofs.Primitives.verifiedPrimitives p msg sk addrnd =
        .ok (Spec.slhSignInternal sp msg sk addrnd)) ∧
    -- 3. Verify (internal)
    (∀ msg sig pk, msg.length ≤ 2 ^ 47 → sig.length ≤ MAX_SAFE_INT → pk.length = 2 * sp.n →
      verifyInternalCore Proofs.Primitives.verifiedPrimitives p msg sig pk =
        .ok (Spec.slhVerifyInternal sp msg sig pk)) ∧
    -- 4. Sign (FIPS 205 pure external with context)
    (∀ msg ctx sk addrnd, msg.length ≤ 2 ^ 46 → ctx.length ≤ MAX_SAFE_INT → sk.length = 4 * sp.n → addrnd.length = sp.n →
      signCore Proofs.Primitives.verifiedPrimitives p msg ctx sk addrnd =
        .ok (Spec.slhSign sp msg ctx sk addrnd)) ∧
    -- 5. Verify (FIPS 205 pure external with context)
    (∀ msg sig ctx pk, msg.length ≤ 2 ^ 46 → ctx.length ≤ MAX_SAFE_INT → sig.length ≤ MAX_SAFE_INT → pk.length = 2 * sp.n →
      verifyCore Proofs.Primitives.verifiedPrimitives p msg sig ctx pk =
        .ok (Spec.slhVerify sp msg sig ctx pk)) ∧
    -- 6. End-to-end round-trip completeness (internal)
    (∀ skSeed skPrf pkSeed msg addrnd,
      skSeed.length = sp.n → skPrf.length = sp.n → pkSeed.length = sp.n →
      msg.length ≤ 2 ^ 47 → addrnd.length = sp.n →
      ∃ kp sig,
        keygenInternalCore Proofs.Primitives.verifiedPrimitives p skSeed skPrf pkSeed = .ok kp ∧
        signInternalCore Proofs.Primitives.verifiedPrimitives p msg kp.secretKey addrnd = .ok sig ∧
        verifyInternalCore Proofs.Primitives.verifiedPrimitives p msg sig kp.publicKey = .ok true) ∧
    -- 7. End-to-end round-trip completeness (pure external with context ≤ 255)
    (∀ skSeed skPrf pkSeed msg ctx addrnd,
      skSeed.length = sp.n → skPrf.length = sp.n → pkSeed.length = sp.n →
      msg.length ≤ 2 ^ 46 → ctx.length ≤ 255 → addrnd.length = sp.n →
      ∃ kp sig,
        keygenInternalCore Proofs.Primitives.verifiedPrimitives p skSeed skPrf pkSeed = .ok kp ∧
        signCore Proofs.Primitives.verifiedPrimitives p msg ctx kp.secretKey addrnd = .ok (some sig) ∧
        verifyCore Proofs.Primitives.verifiedPrimitives p msg sig ctx kp.publicKey = .ok true)

private theorem mk_self_contained (genParam : TSM CoreTS.Parameters) (sp : Spec.Params)
    (h : ∃ p, genParam = .ok p ∧ ParamsMatch p sp) : SelfContainedCorrect genParam sp := by
  rcases h with ⟨p, hok, hm⟩
  have hn_le := valid_n_le hm.valid
  have hsb_le := valid_sigBytes_le hm.valid
  refine ⟨p, hok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro skSeed skPrf pkSeed h1 _ h3
    rw [Proofs.VerifiedCore.keygenInternalCore_congr hm skSeed skPrf pkSeed (by omega) (by omega)]
    exact keygenInternalCore_correct hm skSeed skPrf pkSeed
  · intro msg sk addrnd hmsg hsk haddr
    rw [Proofs.VerifiedCore.signInternalCore_congr hm msg sk addrnd hmsg (by omega)]
    exact signInternalCore_correct hm msg sk addrnd hsk
  · intro msg sig pk hmsg hsig hpk
    rw [Proofs.VerifiedCore.verifyInternalCore_congr hm msg sig pk hmsg]
    exact verifyInternalCore_correct hm msg sig pk hsig hpk
  · intro msg ctx sk addrnd hmsg hctx hsk haddr
    rw [Proofs.VerifiedCore.signCore_congr hm msg ctx sk addrnd hmsg (by omega)]
    exact signCore_correct hm msg ctx sk addrnd hctx hsk
  · intro msg sig ctx pk hmsg hctx hsig hpk
    rw [Proofs.VerifiedCore.verifyCore_congr hm msg sig ctx pk hmsg]
    exact verifyCore_correct hm msg sig ctx pk hctx hsig hpk
  · intro skSeed skPrf pkSeed msg addrnd h1 h2 h3 hmsg haddr
    have hkg := Proofs.VerifiedCore.keygenInternalCore_congr hm skSeed skPrf pkSeed (by omega) (by omega)
    rw [keygenInternalCore_correct hm skSeed skPrf pkSeed] at hkg
    let kp : CoreKeyPair := { secretKey := (Spec.slhKeygenInternal sp skSeed skPrf pkSeed).1,
                              publicKey := (Spec.slhKeygenInternal sp skSeed skPrf pkSeed).2 }
    have ⟨hkeyOk, hpk_eq⟩ := Proofs.SpecRoundTrip.keygen_keyOk sp hm.valid skSeed skPrf pkSeed h1 h2 h3
    have hsk_len : kp.secretKey.length = 4 * sp.n := hkeyOk.1
    have hpk_len : kp.publicKey.length = 2 * sp.n := by
      change (Spec.slhKeygenInternal sp skSeed skPrf pkSeed).2.length = 2 * sp.n
      rw [hpk_eq]; unfold Proofs.SpecRoundTrip.skPk
      simp [hkeyOk.1]; omega
    have hsign := Proofs.VerifiedCore.signInternalCore_congr hm msg kp.secretKey addrnd hmsg (by omega)
    rw [signInternalCore_correct hm msg kp.secretKey addrnd hsk_len] at hsign
    let sig := Spec.slhSignInternal sp msg kp.secretKey addrnd
    have hrt := Proofs.SpecRoundTrip.slh_complete_internal sp hm.valid msg kp.secretKey addrnd hkeyOk
    have hsig_len : sig.length = sp.sigBytes := by
      unfold Spec.slhVerifyInternal at hrt
      by_cases hne : sig.length ≠ sp.sigBytes
      · simp [sig, hne] at hrt
      · exact Classical.not_not.mp hne
    have hver := Proofs.VerifiedCore.verifyInternalCore_congr hm msg sig kp.publicKey hmsg
    rw [verifyInternalCore_correct hm msg sig kp.publicKey (by unfold MAX_SAFE_INT; omega) hpk_len] at hver
    refine ⟨kp, sig, hkg, hsign, ?_⟩
    rw [hver]; change Except.ok (Spec.slhVerifyInternal sp msg sig (Spec.slhKeygenInternal sp skSeed skPrf pkSeed).2) = .ok true
    rw [hpk_eq]; exact congrArg Except.ok hrt
  · intro skSeed skPrf pkSeed msg ctx addrnd h1 h2 h3 hmsg hctx haddr
    have hkg := Proofs.VerifiedCore.keygenInternalCore_congr hm skSeed skPrf pkSeed (by omega) (by omega)
    rw [keygenInternalCore_correct hm skSeed skPrf pkSeed] at hkg
    let kp : CoreKeyPair := { secretKey := (Spec.slhKeygenInternal sp skSeed skPrf pkSeed).1,
                              publicKey := (Spec.slhKeygenInternal sp skSeed skPrf pkSeed).2 }
    have ⟨hkeyOk, hpk_eq⟩ := Proofs.SpecRoundTrip.keygen_keyOk sp hm.valid skSeed skPrf pkSeed h1 h2 h3
    have hsk_len : kp.secretKey.length = 4 * sp.n := hkeyOk.1
    have hpk_len : kp.publicKey.length = 2 * sp.n := by
      change (Spec.slhKeygenInternal sp skSeed skPrf pkSeed).2.length = 2 * sp.n
      rw [hpk_eq]; unfold Proofs.SpecRoundTrip.skPk
      simp [hkeyOk.1]; omega
    have hsign := Proofs.VerifiedCore.signCore_congr hm msg ctx kp.secretKey addrnd hmsg (by omega)
    rw [signCore_correct hm msg ctx kp.secretKey addrnd (by unfold MAX_SAFE_INT; omega) hsk_len] at hsign
    have ⟨sig, hsig_eq, hrt⟩ := Proofs.SpecRoundTrip.slh_complete sp hm.valid msg ctx kp.secretKey addrnd hctx hkeyOk
    rw [hsig_eq] at hsign
    have hsig_len : sig.length = sp.sigBytes := by
      have hctx_gt : ¬(ctx.length > 255) := by omega
      simp only [Spec.slhVerify, hctx_gt, ↓reduceIte, Spec.slhVerifyInternal] at hrt
      by_cases hne : sig.length ≠ sp.sigBytes
      · simp [hne] at hrt
      · exact Classical.not_not.mp hne
    have hver := Proofs.VerifiedCore.verifyCore_congr hm msg sig ctx kp.publicKey hmsg
    rw [verifyCore_correct hm msg sig ctx kp.publicKey (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) hpk_len] at hver
    refine ⟨kp, sig, hkg, hsign, ?_⟩
    rw [hver]; change Except.ok (Spec.slhVerify sp msg sig ctx (Spec.slhKeygenInternal sp skSeed skPrf pkSeed).2) = .ok true
    rw [hpk_eq]; exact congrArg Except.ok hrt

theorem slh_dsa_sha2_128s_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHA2_128S Spec.sha2_128s :=
  mk_self_contained _ _ sha2_128s_matches
theorem slh_dsa_sha2_128f_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHA2_128F Spec.sha2_128f :=
  mk_self_contained _ _ sha2_128f_matches
theorem slh_dsa_sha2_192s_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHA2_192S Spec.sha2_192s :=
  mk_self_contained _ _ sha2_192s_matches
theorem slh_dsa_sha2_192f_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHA2_192F Spec.sha2_192f :=
  mk_self_contained _ _ sha2_192f_matches
theorem slh_dsa_sha2_256s_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHA2_256S Spec.sha2_256s :=
  mk_self_contained _ _ sha2_256s_matches
theorem slh_dsa_sha2_256f_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHA2_256F Spec.sha2_256f :=
  mk_self_contained _ _ sha2_256f_matches
theorem slh_dsa_shake_128s_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHAKE_128S Spec.shake_128s :=
  mk_self_contained _ _ shake_128s_matches
theorem slh_dsa_shake_128f_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHAKE_128F Spec.shake_128f :=
  mk_self_contained _ _ shake_128f_matches
theorem slh_dsa_shake_192s_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHAKE_192S Spec.shake_192s :=
  mk_self_contained _ _ shake_192s_matches
theorem slh_dsa_shake_192f_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHAKE_192F Spec.shake_192f :=
  mk_self_contained _ _ shake_192f_matches
theorem slh_dsa_shake_256s_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHAKE_256S Spec.shake_256s :=
  mk_self_contained _ _ shake_256s_matches
theorem slh_dsa_shake_256f_self_contained : SelfContainedCorrect Generated.Params.SLH_DSA_SHAKE_256F Spec.shake_256f :=
  mk_self_contained _ _ shake_256f_matches

end Proofs.SlhDsa
