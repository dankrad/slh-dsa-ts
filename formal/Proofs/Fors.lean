import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Core
import Proofs.Params
import Proofs.Bytes
import Proofs.Address
import Proofs.Hashes
import Proofs.Xmss

namespace Proofs.Fors

open CoreTS
open Generated.Core
open Proofs.Params
open Proofs.Bytes
open Proofs.Address
open Proofs.Hashes
open Proofs.Xmss

theorem forsSkGen_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (skSeed pkSeed : Bytes) (idx : Nat) (hidx : idx ≤ MAX_SAFE_INT) :
    forsSkGen specPrimitives p skSeed pkSeed a idx = .ok (Spec.forsSkGen sp skSeed pkSeed sa idx) := by
  simp only [forsSkGen]
  have ⟨a1, ha1, hm1⟩ := adrs_setTypeAndClear_match ha FORS_PRF (by simp [FORS_PRF, MAX_SAFE_INT])
  have ⟨a2, ha2, hm2⟩ := adrs_withKeypair_match hm1 a.keypair ha.keypair_safe
  have ⟨a3, ha3, hm3⟩ := adrs_withWord3_match hm2 idx hidx
  rw [ha1, bind_ok, ha2, bind_ok, ha3, bind_ok, hashPRF_correct hp hm3 pkSeed skSeed]
  simp [Spec.forsSkGen, ha.keypair_eq, FORS_PRF, Spec.FORS_PRF]

@[simp] theorem forsNode_length {sp : Spec.Params} (hv : sp.Valid)
    (skSeed : Bytes) (i z : Nat) (pkSeed : Bytes) (adrs : Spec.Adrs) :
    (Spec.forsNode sp skSeed i z pkSeed adrs).length = sp.n := by
  cases z with
  | zero => exact F_length hv _ _ _
  | succ z => exact H_length hv _ _ _

theorem forsNode_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (skSeed pkSeed : Bytes) :
    ∀ (height index : Nat), height ≤ 14 → (index + 1) * 2 ^ height ≤ 35 * 2 ^ 14 →
      forsNode specPrimitives p skSeed index height pkSeed a =
        .ok (Spec.forsNode sp skSeed index height pkSeed sa) := by
  intro height
  induction height with
  | zero =>
    intro index _ hidx
    unfold forsNode Spec.forsNode
    simp only [beq_self_eq_true, ite_true]
    rw [forsSkGen_correct hp ha skSeed pkSeed index (by unfold MAX_SAFE_INT; omega), bind_ok]
    have ⟨a1, ha1, hm1⟩ := adrs_withWord2_match ha 0 (by simp [MAX_SAFE_INT])
    have ⟨a2, ha2, hm2⟩ := adrs_withWord3_match hm1 index (by unfold MAX_SAFE_INT; omega)
    rw [ha1, bind_ok, ha2, bind_ok, hashF_correct hp hm2 pkSeed _]
  | succ height ih =>
    intro index hh hidx
    unfold forsNode Spec.forsNode
    have hne : (height + 1 == 0) = false := rfl
    simp only [hne, Bool.false_eq_true, ite_false]
    have hsub : tsSub (height + 1) 1 = .ok height :=
      tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega)
    have hidx_le : index ≤ 35 * 2 ^ 14 := by
      have hpow : 1 ≤ 2 ^ (height + 1) := Nat.one_le_two_pow
      have : index + 1 ≤ (index + 1) * 2 ^ (height + 1) := Nat.le_mul_of_pos_right _ hpow
      omega
    have hboundL : (2 * index + 1) * 2 ^ height ≤ 35 * 2 ^ 14 := by
      have : (2 * index + 1) * 2 ^ height ≤ (2 * index + 2) * 2 ^ height := Nat.mul_le_mul_right _ (by omega)
      have heq : (2 * index + 2) * 2 ^ height = (index + 1) * 2 ^ (height + 1) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ height) 2, ← Nat.mul_assoc]; congr 1; omega
      omega
    have hboundR : (2 * index + 1 + 1) * 2 ^ height ≤ 35 * 2 ^ 14 := by
      have heq : (2 * index + 1 + 1) * 2 ^ height = (index + 1) * 2 ^ (height + 1) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ height) 2, ← Nat.mul_assoc]; congr 1; omega
      omega
    split
    · rename_i he; rw [hsub] at he; cases he
    · rename_i hPrev hok; rw [hsub] at hok; cases hok
      rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
      rw [ih (2 * index) (by omega) hboundL, bind_ok]
      rw [bind_ok]
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
      rw [ih (2 * index + 1) (by omega) hboundR, bind_ok]
      have ⟨a1, ha1, hm1⟩ := adrs_withWord2_match ha (height + 1) (by unfold MAX_SAFE_INT; omega)
      have ⟨a2, ha2, hm2⟩ := adrs_withWord3_match hm1 index (by unfold MAX_SAFE_INT; omega)
      rw [ha1, bind_ok, ha2, bind_ok]
      simp only [tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [hashH_correct hp hm2 pkSeed _]

@[simp] theorem forsSign_length {sp : Spec.Params} (hv : sp.Valid)
    (md skSeed pkSeed : Bytes) (adrs : Spec.Adrs) :
    (Spec.forsSign sp md skSeed pkSeed adrs).length = sp.forsSigBytes := by
  unfold Spec.forsSign Spec.Params.forsSigBytes
  have h1 : ∀ {α : Type} (l : List α) (f : α → Bytes) (c : Nat),
      (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c := by
    intro α l f c hf; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hf hd (by simp), ih (fun x hx => hf x (by simp [hx])), Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [h1 (List.range sp.k) _ ((1 + sp.a) * sp.n)]
  · simp [Nat.mul_assoc]
  · intro i _
    rw [List.length_append, Spec.forsSkGen, PRF_length hv]
    rw [h1 (List.range sp.a) _ sp.n (fun j _ => forsNode_length hv _ _ _ _ _), List.length_range]
    rw [Nat.add_mul, Nat.one_mul]

theorem forsSign_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (md skSeed pkSeed : Bytes) (hmd : md.length = sp.mdBytes) :
    forsSign specPrimitives p md skSeed pkSeed a = .ok (Spec.forsSign sp md skSeed pkSeed sa) := by
  have ha_eq := hp.a_eq; have hk_eq := hp.k_eq
  have ha_pos := hp.valid.a_pos; have ha_le := hp.valid.a_le
  have hk_le := hp.valid.k_le
  have hmd_bound : sp.a * sp.k ≤ 8 * md.length := by
    rw [hmd, Spec.Params.mdBytes]; rw [Nat.mul_comm]; omega
  simp only [forsSign, ha_eq, hk_eq]
  rw [base2b_correct md sp.a sp.k ha_pos ha_le (by omega) hmd_bound, bind_ok]
  let indices := Spec.base2b md sp.a sp.k
  have hil : indices.length = sp.k := base2b_length md sp.a sp.k
  have hpow14 : 2 ^ sp.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha_le
  have hmap : tsMapRange sp.k (fun i => do
      let __el2 ← tsArrGet indices i
      let idx : Nat := __el2
      let __t3 ← tsShl32 i sp.a
      let __t4 ← tsAdd __t3 idx
      let __r5 ← forsSkGen specPrimitives p skSeed pkSeed a __t4
      let secret : Bytes := __r5
      let authChunks : List Bytes := []
      let authChunks ← tsMapRange sp.a (fun j => do
        let __t6 ← tsUshr32 idx j
        let __t7 ← tsBitXor32 __t6 1
        let sibling : Nat := __t7
        let __t8 ← tsSub sp.a j
        let __t9 ← tsShl32 i __t8
        let __t10 ← tsAdd __t9 sibling
        let __r11 ← forsNode specPrimitives p skSeed __t10 j pkSeed a
        pure __r11)
      let __r12 ← tsBytesConcat authChunks
      let __r13 ← tsBytesConcat [secret, __r12]
      pure __r13) =
      .ok ((List.range sp.k).map fun i =>
        Spec.forsSkGen sp skSeed pkSeed sa (i * 2 ^ sp.a + indices[i]!) ++
          (List.range sp.a).flatMap fun j =>
            Spec.forsNode sp skSeed (i * 2 ^ (sp.a - j) + ((indices[i]! / 2 ^ j) ^^^ 1)) j pkSeed sa) := by
    apply tsMapRange_eq_map _ _ sp.k (by unfold MAX_SAFE_INT; omega)
    intro i hi
    have hi_l : i < indices.length := by omega
    have hidx_lt : indices[i] < 2 ^ sp.a := base2b_lt md sp.a sp.k indices[i] (List.getElem_mem hi_l)
    have heq_idx : indices[i] = indices[i]! := by simp [hi_l]
    have hshl1_bound : i * 2 ^ sp.a < I32_POS_LIMIT := by
      have : i * 2 ^ sp.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul (by omega) hpow14
      unfold I32_POS_LIMIT; omega
    rw [tsArrGet_ok hi_l, bind_ok]
    rw [tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) hshl1_bound, bind_ok]
    rw [Nat.shiftLeft_eq]
    have hleaf_le : i * 2 ^ sp.a + indices[i] ≤ 35 * 2 ^ 14 := by
      have : (i + 1) * 2 ^ sp.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul (by omega) hpow14
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [forsSkGen_correct hp ha skSeed pkSeed _ (by unfold MAX_SAFE_INT; omega), bind_ok]
    have hinner : tsMapRange sp.a (fun j => do
        let __t6 ← tsUshr32 indices[i] j
        let __t7 ← tsBitXor32 __t6 1
        let sibling : Nat := __t7
        let __t8 ← tsSub sp.a j
        let __t9 ← tsShl32 i __t8
        let __t10 ← tsAdd __t9 sibling
        let __r11 ← forsNode specPrimitives p skSeed __t10 j pkSeed a
        pure __r11) =
        .ok ((List.range sp.a).map fun j =>
          Spec.forsNode sp skSeed (i * 2 ^ (sp.a - j) + ((indices[i] / 2 ^ j) ^^^ 1)) j pkSeed sa) := by
      apply tsMapRange_eq_map _ _ sp.a (by unfold MAX_SAFE_INT; omega)
      intro j hj
      rw [tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok]
      have hushr : indices[i] >>> j = indices[i] / 2 ^ j := Nat.shiftRight_eq_div_pow _ _
      have hushr_lt : indices[i] >>> j < U32_LIMIT := by
        rw [hushr]; have := Nat.div_le_self indices[i] (2 ^ j); unfold U32_LIMIT; omega
      rw [tsBitXor32_ok hushr_lt (by unfold U32_LIMIT; omega), bind_ok, hushr]
      rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
      have hpowaj : 2 ^ (sp.a - j) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
      have hshl2_b : i * 2 ^ (sp.a - j) < I32_POS_LIMIT := by
        have : i * 2 ^ (sp.a - j) ≤ 35 * 2 ^ 14 := Nat.mul_le_mul (by omega) hpowaj
        unfold I32_POS_LIMIT; omega
      rw [tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) hshl2_b, bind_ok, Nat.shiftLeft_eq]
      have hxb := xor1_div_bound indices[i] j sp.a hidx_lt hj
      have hnode_b : (i * 2 ^ (sp.a - j) + ((indices[i] / 2 ^ j) ^^^ 1) + 1) * 2 ^ j ≤ 35 * 2 ^ 14 := by
        have heq1 : (i * 2 ^ (sp.a - j) + ((indices[i] / 2 ^ j) ^^^ 1) + 1) * 2 ^ j =
            i * (2 ^ (sp.a - j) * 2 ^ j) + (((indices[i] / 2 ^ j) ^^^ 1) + 1) * 2 ^ j := by
          rw [Nat.add_assoc, Nat.add_mul, Nat.mul_assoc]
        rw [heq1, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        have hstep : (i + 1) * 2 ^ sp.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul (by omega) hpow14
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega
      have hsib_lt : (indices[i] / 2 ^ j) ^^^ 1 < 2 ^ (sp.a - j) := by
        have hq : indices[i] / 2 ^ j < 2 ^ (sp.a - j) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]; exact hidx_lt
        exact Nat.xor_lt_two_pow hq (by have : 2 ^ 1 ≤ 2 ^ (sp.a - j) := Nat.pow_le_pow_right (by decide) (by omega); omega)
      have hmul_le : i * 2 ^ (sp.a - j) ≤ 35 * 2 ^ 14 := Nat.mul_le_mul (by omega) hpowaj
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
      rw [forsNode_correct hp ha skSeed pkSeed j _ (by omega) hnode_b]
    rw [hinner, bind_ok]
    simp [tsBytesConcat, heq_idx, List.flatMap, bind_ok]
  rw [hmap, bind_ok]
  simp [tsBytesConcat, Spec.forsSign, List.flatMap, indices]

private theorem fors_parity (i a idx j : Nat) (hj : j < a) :
    ((i * 2 ^ a + idx) / 2 ^ j) % 2 = (idx / 2 ^ j) % 2 := by
  have ha : a = j + (a - j) := by omega
  have hsplit : 2 ^ a = 2 ^ j * 2 ^ (a - j) := by rw [← Nat.pow_add, ← ha]
  have hmul : i * 2 ^ a = (i * 2 ^ (a - j)) * 2 ^ j := by rw [hsplit]; rw [Nat.mul_left_comm, Nat.mul_comm (2 ^ j)]
  rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
  have h2 : 2 ∣ 2 ^ (a - j) := by
    have : 2 ^ 1 ∣ 2 ^ (a - j) := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  rcases h2 with ⟨q, hq⟩
  rw [hq, ← Nat.mul_assoc, Nat.mul_comm i 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem forsPkFromSig_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (sig md pkSeed : Bytes) (hsig : sig.length = sp.forsSigBytes) (hmd : md.length = sp.mdBytes) :
    forsPkFromSig specPrimitives p sig md pkSeed a = .ok (Spec.forsPkFromSig sp sig md pkSeed sa) := by
  have ha_eq := hp.a_eq; have hk_eq := hp.k_eq; have hn_eq := hp.n_eq
  have ha_pos := hp.valid.a_pos; have ha_le := hp.valid.a_le
  have hk_le := hp.valid.k_le; have hn_le := valid_n_le hp.valid
  have hmd_bound : sp.a * sp.k ≤ 8 * md.length := by
    rw [hmd, Spec.Params.mdBytes]; rw [Nat.mul_comm]; omega
  simp only [forsPkFromSig, ha_eq, hk_eq, hn_eq]
  rw [base2b_correct md sp.a sp.k ha_pos ha_le (by omega) hmd_bound, bind_ok]
  let indices := Spec.base2b md sp.a sp.k
  have hil : indices.length = sp.k := base2b_length md sp.a sp.k
  have hpow14 : 2 ^ sp.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha_le
  have hsig_le := valid_forsSigBytes_le hp.valid
  have hmap : tsMapRange sp.k (fun i => do
      let __el2 ← tsArrGet indices i
      let idx : Nat := __el2
      let __t3 ← tsAdd sp.a 1
      let __t4 ← tsMul i __t3
      let __r5 ← block p sig __t4
      let sk : Bytes := __r5
      let __t6 ← tsShl32 i sp.a
      let __t7 ← tsAdd __t6 idx
      let leaf : Nat := __t7
      let __r8 ← withWord2 a 0
      let __r9 ← withWord3 __r8 leaf
      let __r10 ← hashF specPrimitives p pkSeed __r9 sk
      let node : Bytes := __r10
      let __t11 ← tsAdd sp.a 1
      let __t12 ← tsMul i __t11
      let __t13 ← tsAdd __t12 1
      let __t14 ← tsMul __t13 sp.n
      let authStart : Nat := __t14
      let __t15 ← tsMul sp.a sp.n
      let __t16 ← tsAdd authStart __t15
      let __r17 ← tsBytesSlice sig authStart __t16
      let auth : Bytes := __r17
      let __r18 ← climb specPrimitives p node idx leaf auth sp.a pkSeed a
      pure __r18) =
      .ok ((List.range sp.k).map fun i =>
        let sk := Spec.block sp sig (i * (sp.a + 1))
        let leaf := i * 2 ^ sp.a + indices[i]!
        let node := Spec.F sp pkSeed { sa with word2 := 0, word3 := leaf } sk
        let auth := (sig.drop ((i * (sp.a + 1) + 1) * sp.n)).take (sp.a * sp.n)
        Spec.climb sp node indices[i]! leaf auth sp.a pkSeed sa) := by
    apply tsMapRange_eq_map _ _ sp.k (by unfold MAX_SAFE_INT; omega)
    intro i hi
    have hi_l : i < indices.length := by omega
    have hidx_lt : indices[i] < 2 ^ sp.a := base2b_lt md sp.a sp.k indices[i] (List.getElem_mem hi_l)
    have heq_idx : indices[i] = indices[i]! := by simp [hi_l]
    have hblk_idx : i * (sp.a + 1) + 1 + sp.a ≤ sp.k * (1 + sp.a) := by
      have hcomm : sp.a + 1 = 1 + sp.a := Nat.add_comm sp.a 1
      have : (i + 1) * (1 + sp.a) ≤ sp.k * (1 + sp.a) := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [hcomm]; omega
    have hsk_bound : (i * (sp.a + 1) + 1) * sp.n ≤ sig.length := by
      rw [hsig, Spec.Params.forsSigBytes]; exact Nat.mul_le_mul_right sp.n (by omega)
    have hauth_end : (i * (sp.a + 1) + 1) * sp.n + sp.a * sp.n ≤ sig.length := by
      rw [← Nat.add_mul, hsig, Spec.Params.forsSigBytes]; exact Nat.mul_le_mul_right sp.n hblk_idx
    rw [tsArrGet_ok hi_l, bind_ok]
    rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by have : i * (sp.a + 1) ≤ 35 * 15 := Nat.mul_le_mul (by omega) (by omega); unfold MAX_SAFE_INT; omega), bind_ok]
    rw [block_correct p sp hp sig (i * (sp.a + 1)) hsk_bound (by unfold MAX_SAFE_INT; omega), bind_ok]
    have hshl_b : i * 2 ^ sp.a < I32_POS_LIMIT := by
      have : i * 2 ^ sp.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul (by omega) hpow14
      unfold I32_POS_LIMIT; omega
    rw [tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) hshl_b, bind_ok, Nat.shiftLeft_eq]
    have hleaf_lt : i * 2 ^ sp.a + indices[i] < 2 ^ 20 := by
      have : (i + 1) * 2 ^ sp.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul (by omega) hpow14
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    have ⟨a1, ha1, hm1⟩ := adrs_withWord2_match ha 0 (by simp [MAX_SAFE_INT])
    have ⟨a2, ha2, hm2⟩ := adrs_withWord3_match hm1 (i * 2 ^ sp.a + indices[i]) (by unfold MAX_SAFE_INT; omega)
    rw [ha1, bind_ok, ha2, bind_ok, hashF_correct hp hm2 pkSeed _, bind_ok]
    rw [bind_ok]
    rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by have : i * (sp.a + 1) ≤ 35 * 15 := Nat.mul_le_mul (by omega) (by omega); unfold MAX_SAFE_INT; omega), bind_ok]
    rw [tsAdd_ok (by have : i * (sp.a + 1) ≤ 35 * 15 := Nat.mul_le_mul (by omega) (by omega); unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by have : i * (sp.a + 1) ≤ 35 * 15 := Nat.mul_le_mul (by omega) (by omega); unfold MAX_SAFE_INT; omega), bind_ok]
    rw [tsMul_ok (by have : i * (sp.a + 1) ≤ 35 * 15 := Nat.mul_le_mul (by omega) (by omega); unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by have : sp.a * sp.n ≤ 14 * 32 := Nat.mul_le_mul ha_le hn_le; unfold MAX_SAFE_INT; omega), bind_ok]
    rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by have : sp.a * sp.n ≤ 14 * 32 := Nat.mul_le_mul ha_le hn_le; unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [tsBytesSlice_ok (by omega) hauth_end (by unfold MAX_SAFE_INT; omega), bind_ok]
    have hauth_len : ((sig.drop ((i * (sp.a + 1) + 1) * sp.n)).take ((i * (sp.a + 1) + 1) * sp.n + sp.a * sp.n - (i * (sp.a + 1) + 1) * sp.n)).length = sp.a * sp.n := by
      simp [Nat.add_sub_cancel_left]; omega
    rw [climb_correct hp ha _ _ pkSeed indices[i] (i * 2 ^ sp.a + indices[i]) sp.a ha_le (by omega) hleaf_lt hauth_len (fun j hj => fors_parity i sp.a indices[i] j hj)]
    simp [Nat.add_sub_cancel_left, heq_idx]
  rw [hmap, bind_ok]
  have ⟨r1, hr1, hrm1⟩ := adrs_setTypeAndClear_match ha FORS_ROOTS (by simp [FORS_ROOTS, MAX_SAFE_INT])
  have ⟨r2, hr2, hrm2⟩ := adrs_withKeypair_match hrm1 a.keypair ha.keypair_safe
  rw [hr1, bind_ok, hr2, bind_ok]
  simp only [tsBytesConcat, bind_ok]
  rw [hashT_correct hp hrm2 pkSeed _]
  simp [Spec.forsPkFromSig, ha.keypair_eq, List.flatMap, FORS_ROOTS, Spec.FORS_ROOTS, indices]

end Proofs.Fors
