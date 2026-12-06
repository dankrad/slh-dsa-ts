import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Core
import Proofs.Params
import Proofs.Bytes
import Proofs.Address
import Proofs.Hashes

namespace Proofs.Wots

open CoreTS
open Generated.Core
open Proofs.Params
open Proofs.Bytes
open Proofs.Address
open Proofs.Hashes

@[simp] theorem chain_length {sp : Spec.Params} (hv : sp.Valid)
    (x pkSeed : Bytes) (i s : Nat) (adrs : Spec.Adrs) (hx : x.length = sp.n) :
    (Spec.chain sp x i s pkSeed adrs).length = sp.n := by
  unfold Spec.chain
  have : ∀ (l : List Nat) (acc : Bytes), acc.length = sp.n →
      (l.foldl (fun tmp j => Spec.F sp pkSeed { adrs with word3 := i + j } tmp) acc).length = sp.n := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a t ih => intro acc _; exact ih _ (F_length hv _ _ _)
  exact this _ _ hx

theorem chain_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (x pkSeed : Bytes) (start steps : Nat)
    (hbound : start + steps ≤ 16) :
    chain specPrimitives p x start steps pkSeed a = .ok (Spec.chain sp x start steps pkSeed sa) := by
  simp only [chain]
  have hloop : tsForRange steps x (fun tmp j => do
      let __t1 ← tsAdd start j
      let __r2 ← withWord3 a __t1
      let __r3 ← hashF specPrimitives p pkSeed __r2 tmp
      let tmp := __r3
      pure tmp) =
      .ok ((List.range steps).foldl (fun tmp j => Spec.F sp pkSeed { sa with word3 := start + j } tmp) x) := by
    apply tsForRange_eq_foldl _ _ steps x (by unfold MAX_SAFE_INT; omega)
    intro j s hj _
    rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    have ⟨a', ha'eq, ha'm⟩ := adrs_withWord3_match ha (start + j) (by unfold MAX_SAFE_INT; omega)
    rw [ha'eq, bind_ok, hashF_correct hp ha'm pkSeed s]
    rfl
  rw [hloop]
  rfl

private theorem foldl_range_digits (digits : List Nat) (w n : Nat) (hlen : digits.length = n) :
    (List.range n).foldl (fun c i => c + (w - 1 - digits[i]!)) 0 =
    digits.foldl (fun c x => c + (w - 1 - x)) 0 := by
  subst hlen
  have : ∀ (l : List Nat) (init : Nat),
      (List.range l.length).foldl (fun c i => c + (w - 1 - l[i]!)) init =
      l.foldl (fun c x => c + (w - 1 - x)) init := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro init
      simp only [List.length_cons, list_range_succ_front, List.foldl_cons, List.foldl_map]
      exact ih _
  exact this digits 0

private theorem csum_bound (digits : List Nat) (w : Nat) (init : Nat) :
    digits.foldl (fun c x => c + (w - 1 - x)) init ≤ init + digits.length * (w - 1) := by
  induction digits generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (init + (w - 1 - hd))
    have hmul : (tl.length + 1) * (w - 1) = tl.length * (w - 1) + (w - 1) := by rw [Nat.add_mul, Nat.one_mul]
    omega

@[simp] theorem wotsDigits_length {sp : Spec.Params} (msg : Bytes) :
    (Spec.wotsDigits sp msg).length = sp.len := by
  simp [Spec.wotsDigits, Spec.Params.len]

theorem wotsDigits_lt {sp : Spec.Params} (_hv : sp.Valid) (msg : Bytes) (x : Nat)
    (hx : x ∈ Spec.wotsDigits sp msg) : x < sp.w := by
  simp only [Spec.wotsDigits, List.mem_append] at hx
  rcases hx with h1 | h2
  · exact base2b_lt _ _ _ x h1
  · exact base2b_lt _ _ _ x h2

theorem wotsDigits_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (msg : Bytes) (hmsg : msg.length = sp.n) :
    wotsDigits p msg = .ok (Spec.wotsDigits sp msg) := by
  have hlgw := hp.lgw_eq; have hlen1 := hp.len1_eq; have hlen2 := hp.len2_eq; have hw := hp.w_eq
  have hlgw4 : sp.lgw = 4 := hp.valid.lgw_eq
  have hw16 : sp.w = 16 := valid_w_eq hp.valid
  have hlen1_eq : sp.len1 = 2 * sp.n := valid_len1_eq hp.valid
  have hlen2_eq : sp.len2 = 3 := valid_len2_eq hp.valid
  have hn_le : sp.n ≤ 32 := valid_n_le hp.valid
  simp only [wotsDigits, hlgw, hlen1, hlen2, hw]
  have hb1 : base2b msg sp.lgw sp.len1 = .ok (Spec.base2b msg sp.lgw sp.len1) :=
    base2b_correct msg sp.lgw sp.len1 (by omega) (by omega) (by omega) (by rw [hlgw4, hlen1_eq, hmsg]; omega)
  rw [hb1, bind_ok]
  let digits := Spec.base2b msg sp.lgw sp.len1
  have hdl : digits.length = sp.len1 := base2b_length msg sp.lgw sp.len1
  have hloop : tsForRange sp.len1 0 (fun csum i => do
      let __t2 ← tsSub sp.w 1
      let __el3 ← tsArrGet digits i
      let __t4 ← tsSub __t2 __el3
      let __t5 ← tsAdd csum __t4
      let csum := __t5
      pure csum) =
      .ok ((List.range sp.len1).foldl (fun c i => c + (sp.w - 1 - digits[i]!)) 0) := by
    apply tsForRange_eq_foldl _ _ sp.len1 0 (by unfold MAX_SAFE_INT; omega)
    intro i s hi hs
    have hi_d : i < digits.length := by omega
    have hdi_lt : digits[i] < 16 := by
      have hmem : digits[i] ∈ digits := List.getElem_mem hi_d
      have := base2b_lt msg sp.lgw sp.len1 digits[i] hmem
      rw [hlgw4] at this; exact this
    have hs_le : s ≤ i * 15 := by
      subst hs
      have : ∀ (k : Nat), (List.range k).foldl (fun c j => c + (sp.w - 1 - digits[j]!)) 0 ≤ k * 15 := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have : k * 15 + (sp.w - 1 - digits[k]!) ≤ (k + 1) * 15 := by omega
          omega
      exact this i
    rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
    rw [tsArrGet_ok hi_d, bind_ok]
    rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
    rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega)]
    have heq : digits[i] = digits[i]! := by simp [hi_d]
    rw [heq]; rfl
  rw [hloop, bind_ok]
  rw [foldl_range_digits digits sp.w sp.len1 hdl]
  let csum := digits.foldl (fun c x => c + (sp.w - 1 - x)) 0
  have hcsum_le : csum ≤ 960 := by
    have h := csum_bound digits sp.w 0
    rw [hdl, hlen1_eq] at h; simp only [csum]; rw [hw16] at h ⊢; omega
  have hl2g : sp.len2 * sp.lgw = 12 := by rw [hlen2_eq, hlgw4]
  rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by rw [hl2g]; unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsMod_ok (by rw [hl2g]; unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
  rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by rw [hl2g]; omega), bind_ok]
  rw [tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
  have hshift_eq : (8 - sp.len2 * sp.lgw % 8) % 8 = 4 := by rw [hl2g]
  rw [tsShl32_ok (by unfold U32_LIMIT; omega) (by rw [hshift_eq]; omega) (by rw [hshift_eq]; unfold I32_POS_LIMIT; omega), bind_ok]
  rw [bind_ok]
  rw [tsAdd_ok (by rw [hl2g]; unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by rw [hl2g]; unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsDivFloor_ok (by rw [hl2g]; unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
  have hshl_le : csum <<< ((8 - sp.len2 * sp.lgw % 8) % 8) ≤ MAX_SAFE_INT := by
    rw [hshift_eq, Nat.shiftLeft_eq]; unfold MAX_SAFE_INT; omega
  have hclen_eq : (sp.len2 * sp.lgw + 7) / 8 = 2 := by rw [hlen2_eq, hlgw4]
  rw [toByte_correct _ _ hshl_le (by omega), bind_ok]
  rw [base2b_correct _ sp.lgw sp.len2 (by omega) (by omega) (by omega) (by rw [toByte_length, hclen_eq, hlgw4, hlen2_eq]; omega), bind_ok]
  rfl

theorem wotsSkAdrs_match {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa) :
    ∃ a', wotsSkAdrs a = .ok a' ∧ AdrsMatch a' (Spec.wotsSkAdrs sa) := by
  have ⟨a1, h1, hm1⟩ := adrs_setTypeAndClear_match ha WOTS_PRF (by simp [WOTS_PRF, MAX_SAFE_INT])
  have ⟨a2, h2, hm2⟩ := adrs_withKeypair_match hm1 a.keypair ha.keypair_safe
  refine ⟨a2, ?_, ?_⟩
  · simp [wotsSkAdrs, h1, h2, bind_ok]
  · rw [ha.keypair_eq] at hm2; exact hm2

theorem wotsPkAdrs_match {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa) :
    ∃ a', wotsPkAdrs a = .ok a' ∧ AdrsMatch a' (Spec.wotsPkAdrs sa) := by
  have ⟨a1, h1, hm1⟩ := adrs_setTypeAndClear_match ha WOTS_PK (by simp [WOTS_PK, MAX_SAFE_INT])
  have ⟨a2, h2, hm2⟩ := adrs_withKeypair_match hm1 a.keypair ha.keypair_safe
  refine ⟨a2, ?_, ?_⟩
  · simp [wotsPkAdrs, h1, h2, bind_ok]
  · rw [ha.keypair_eq] at hm2; exact hm2

theorem wotsPkGen_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (skSeed pkSeed : Bytes) :
    wotsPkGen specPrimitives p skSeed pkSeed a = .ok (Spec.wotsPkGen sp skSeed pkSeed sa) := by
  have hlen := hp.len_eq; have hw := hp.w_eq
  have hlen_le := valid_len_le hp.valid
  have hw16 := valid_w_eq hp.valid
  have ⟨skBase, hsk_eq, hsk_m⟩ := wotsSkAdrs_match ha
  have ⟨pkBase, hpk_eq, hpk_m⟩ := wotsPkAdrs_match ha
  simp only [wotsPkGen, hsk_eq, bind_ok, hlen, hw]
  have hmap : tsMapRange sp.len (fun i => do
      let __r2 ← withWord2 skBase i
      let __r3 ← hashPRF specPrimitives p pkSeed skSeed __r2
      let sk : Bytes := __r3
      let __t4 ← tsSub sp.w 1
      let __r5 ← withWord2 a i
      let __r6 ← chain specPrimitives p sk 0 __t4 pkSeed __r5
      pure __r6) =
      .ok ((List.range sp.len).map fun i =>
        let sk := Spec.PRF sp pkSeed skSeed { Spec.wotsSkAdrs sa with word2 := i }
        Spec.chain sp sk 0 (sp.w - 1) pkSeed { sa with word2 := i }) := by
    apply tsMapRange_eq_map _ _ sp.len (by unfold MAX_SAFE_INT; omega)
    intro i hi
    have ⟨a1, ha1, hm1⟩ := adrs_withWord2_match hsk_m i (by unfold MAX_SAFE_INT; omega)
    have ⟨a2, ha2, hm2⟩ := adrs_withWord2_match ha i (by unfold MAX_SAFE_INT; omega)
    rw [ha1, bind_ok, hashPRF_correct hp hm1 pkSeed skSeed, bind_ok]
    rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
    rw [ha2, bind_ok, chain_correct hp hm2 _ pkSeed 0 (sp.w - 1) (by omega)]
  rw [hmap, bind_ok, hpk_eq, bind_ok]
  simp only [tsBytesConcat, bind_ok]
  rw [hashT_correct hp hpk_m pkSeed _]
  simp [Spec.wotsPkGen, List.flatMap]

@[simp] theorem wotsSign_length {sp : Spec.Params} (hv : sp.Valid)
    (msg skSeed pkSeed : Bytes) (adrs : Spec.Adrs) :
    (Spec.wotsSign sp msg skSeed pkSeed adrs).length = sp.len * sp.n := by
  unfold Spec.wotsSign
  have h1 : ∀ (l : List Nat) (f : Nat → Bytes), (∀ x ∈ l, (f x).length = sp.n) → (l.flatMap f).length = l.length * sp.n := by
    intro l f hf; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hf hd (by simp), ih (fun x hx => hf x (by simp [hx])), Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [h1 _ _ (fun i _ => chain_length hv _ _ _ _ _ (PRF_length hv _ _ _)), List.length_range]

theorem wotsSign_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (msg skSeed pkSeed : Bytes) (hmsg : msg.length = sp.n) :
    wotsSign specPrimitives p msg skSeed pkSeed a = .ok (Spec.wotsSign sp msg skSeed pkSeed sa) := by
  have hlen := hp.len_eq; have hlen_le := valid_len_le hp.valid; have hw16 := valid_w_eq hp.valid
  have ⟨skBase, hsk_eq, hsk_m⟩ := wotsSkAdrs_match ha
  simp only [wotsSign, wotsDigits_correct hp msg hmsg, bind_ok, hsk_eq, hlen]
  let digits := Spec.wotsDigits sp msg
  have hdl : digits.length = sp.len := wotsDigits_length msg
  have hmap : tsMapRange sp.len (fun i => do
      let __r3 ← withWord2 skBase i
      let __r4 ← hashPRF specPrimitives p pkSeed skSeed __r3
      let sk : Bytes := __r4
      let __el5 ← tsArrGet digits i
      let __r6 ← withWord2 a i
      let __r7 ← chain specPrimitives p sk 0 __el5 pkSeed __r6
      pure __r7) =
      .ok ((List.range sp.len).map fun i =>
        let sk := Spec.PRF sp pkSeed skSeed { Spec.wotsSkAdrs sa with word2 := i }
        Spec.chain sp sk 0 digits[i]! pkSeed { sa with word2 := i }) := by
    apply tsMapRange_eq_map _ _ sp.len (by unfold MAX_SAFE_INT; omega)
    intro i hi
    have hi_d : i < digits.length := by omega
    have hdi_lt : digits[i] < 16 := by
      have := wotsDigits_lt hp.valid msg digits[i] (List.getElem_mem hi_d)
      omega
    have ⟨a1, ha1, hm1⟩ := adrs_withWord2_match hsk_m i (by unfold MAX_SAFE_INT; omega)
    have ⟨a2, ha2, hm2⟩ := adrs_withWord2_match ha i (by unfold MAX_SAFE_INT; omega)
    rw [ha1, bind_ok, hashPRF_correct hp hm1 pkSeed skSeed, bind_ok]
    rw [tsArrGet_ok hi_d, bind_ok, ha2, bind_ok]
    rw [chain_correct hp hm2 _ pkSeed 0 digits[i] (by omega)]
    have heq : digits[i] = digits[i]! := by simp [hi_d]
    rw [heq]
  rw [hmap, bind_ok]
  simp [tsBytesConcat, Spec.wotsSign, List.flatMap, digits]

theorem wotsPkFromSig_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa)
    (sig msg pkSeed : Bytes) (hsig : sig.length = sp.len * sp.n) (hmsg : msg.length = sp.n) :
    wotsPkFromSig specPrimitives p sig msg pkSeed a = .ok (Spec.wotsPkFromSig sp sig msg pkSeed sa) := by
  have hlen := hp.len_eq; have hw := hp.w_eq
  have hlen_le := valid_len_le hp.valid; have hw16 := valid_w_eq hp.valid; have hn_le := valid_n_le hp.valid
  have ⟨pkBase, hpk_eq, hpk_m⟩ := wotsPkAdrs_match ha
  simp only [wotsPkFromSig, wotsDigits_correct hp msg hmsg, bind_ok, hlen, hw]
  let digits := Spec.wotsDigits sp msg
  have hdl : digits.length = sp.len := wotsDigits_length msg
  have hmap : tsMapRange sp.len (fun i => do
      let __el2 ← tsArrGet digits i
      let d : Nat := __el2
      let __r3 ← block p sig i
      let __t4 ← tsSub sp.w 1
      let __t5 ← tsSub __t4 d
      let __r6 ← withWord2 a i
      let __r7 ← chain specPrimitives p __r3 d __t5 pkSeed __r6
      pure __r7) =
      .ok ((List.range sp.len).map fun i =>
        Spec.chain sp (Spec.block sp sig i) digits[i]! (sp.w - 1 - digits[i]!) pkSeed { sa with word2 := i }) := by
    apply tsMapRange_eq_map _ _ sp.len (by unfold MAX_SAFE_INT; omega)
    intro i hi
    have hi_d : i < digits.length := by omega
    have hdi_lt : digits[i] < 16 := by
      have := wotsDigits_lt hp.valid msg digits[i] (List.getElem_mem hi_d)
      omega
    have hblk_le : (i + 1) * sp.n ≤ sp.len * sp.n := Nat.mul_le_mul_right sp.n hi
    have hblk_safe : (i + 1) * sp.n ≤ MAX_SAFE_INT := by
      have : sp.len * sp.n ≤ 67 * 32 := Nat.mul_le_mul hlen_le hn_le
      unfold MAX_SAFE_INT; omega
    have ⟨a2, ha2, hm2⟩ := adrs_withWord2_match ha i (by unfold MAX_SAFE_INT; omega)
    rw [tsArrGet_ok hi_d, bind_ok, block_correct p sp hp sig i (by omega) hblk_safe, bind_ok]
    rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
    rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
    rw [ha2, bind_ok, chain_correct hp hm2 _ pkSeed digits[i] (sp.w - 1 - digits[i]) (by omega)]
    have heq : digits[i] = digits[i]! := by simp [hi_d]
    rw [heq]
  rw [hmap, bind_ok, hpk_eq, bind_ok]
  simp only [tsBytesConcat, bind_ok]
  rw [hashT_correct hp hpk_m pkSeed _]
  simp [Spec.wotsPkFromSig, List.flatMap, digits]

end Proofs.Wots
