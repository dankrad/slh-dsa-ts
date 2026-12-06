import Spec.SlhDsa
import Proofs.Params
import Proofs.Hashes

/-!
# Specification-Level Round-Trip Completeness (Zero-Dependency Core Lean)

Proves for any \`Spec.Params.Valid\` (including all 12 pure FIPS 205 parameter sets)
that keys produced by \`Spec.slhKeygenInternal\` are well-formed and every signature
produced by \`Spec.slhSignInternal\` / \`Spec.slhSign\` verifies under the public key.
-/

namespace Proofs.SpecRoundTrip

open Spec Proofs.Params Proofs.Hashes

def skPk (p : Params) (sk : Bytes) : Bytes :=
  (sk.drop (2 * p.n)).take (2 * p.n)

def KeyOk (p : Params) (sk : Bytes) : Prop :=
  sk.length = 4 * p.n ∧
  block p sk 3 =
    xmssNode p (block p sk 0) 0 p.hp (block p sk 2) { Adrs.zero with layer := p.d - 1 }

private theorem F_len {p : Params} (hv : p.Valid) (pk : Bytes) (a : Adrs) (m : Bytes) :
    (F p pk a m).length = p.n := by
  have hn := valid_n_le hv
  cases hf : p.family <;> simp [F, hf, sha256_length]; omega

private theorem PRF_len {p : Params} (hv : p.Valid) (pk s : Bytes) (a : Adrs) :
    (PRF p pk s a).length = p.n := by
  have hn := valid_n_le hv
  cases hf : p.family <;> simp [PRF, hf, sha256_length]; omega

private theorem H_len {p : Params} (hv : p.Valid) (pk : Bytes) (a : Adrs) (m : Bytes) :
    (H p pk a m).length = p.n := by
  have hn := valid_n_le hv
  cases hf : p.family
  · simp only [H, hf]; split <;> simp [sha256_length, sha512_length] <;> omega
  · simp [H, hf]

private theorem T_len {p : Params} (hv : p.Valid) (pk : Bytes) (a : Adrs) (m : Bytes) :
    (T p pk a m).length = p.n := by
  have hn := valid_n_le hv
  cases hf : p.family
  · simp only [T, hf]; split <;> simp [sha256_length, sha512_length] <;> omega
  · simp [T, hf]

private theorem PRFmsg_len {p : Params} (hv : p.Valid) (k r m : Bytes) :
    (PRFmsg p k r m).length = p.n := by
  have hn := valid_n_le hv
  cases hf : p.family
  · simp only [PRFmsg, hf]; split <;> simp [hmacSha256, hmacSha512, sha256_length, sha512_length] <;> omega
  · simp [PRFmsg, hf]

private theorem chain_len {p : Params} (hv : p.Valid) (x : Bytes) (hx : x.length = p.n)
    (i s : Nat) (pk : Bytes) (a : Adrs) : (chain p x i s pk a).length = p.n := by
  unfold chain
  suffices ∀ k (y : Bytes), y.length = p.n →
      ((List.range k).foldl (fun tmp j => F p pk { a with word3 := i + j } tmp) y).length = p.n
    from this s x hx
  intro k; induction k with
  | zero => intro y hy; exact hy
  | succ k ih =>
    intro y hy
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact F_len hv _ _ _

private theorem flatMap_const_len {α} (l : List α) (f : α → Bytes) (L : Nat)
    (hf : ∀ x ∈ l, (f x).length = L) : (l.flatMap f).length = l.length * L := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx])), Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem range_split_mid (k i : Nat) (hi : i < k) :
    List.range k = List.range i ++ [i] ++ (List.range (k - i - 1)).map (· + (i + 1)) := by
  have h1 : k = i + 1 + (k - i - 1) := by omega
  have h2 : List.range k = List.range (i + 1 + (k - i - 1)) := congrArg List.range h1
  rw [h2, List.range_add, List.range_succ]
  simp [List.append_assoc, Nat.add_comm]

private theorem block_flatMap {p : Params} (f : Nat → Bytes) (hf : ∀ j, (f j).length = p.n)
    (k i : Nat) (hi : i < k) :
    block p ((List.range k).flatMap f) i = f i := by
  unfold block
  rw [range_split_mid k i hi, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hpre : ((List.range i).flatMap f).length = i * p.n := by
    rw [flatMap_const_len _ _ p.n (fun j _ => hf j), List.length_range]
  rw [List.append_assoc, List.drop_left' hpre, List.take_left' (hf i)]

private theorem base2bGo_len (x : Bytes) (b : Nat) :
    ∀ outLen inp bits total, (base2bGo x b outLen inp bits total).length = outLen
  | 0, _, _, _ => rfl
  | o + 1, inp, bits, total => by
    simp only [base2bGo, List.length_cons]
    exact congrArg (· + 1) (base2bGo_len x b o _ _ _)

private theorem base2bGo_lt (x : Bytes) (b : Nat) :
    ∀ outLen inp bits total v, v ∈ base2bGo x b outLen inp bits total → v < 2 ^ b
  | 0, _, _, _, _, h => nomatch h
  | o + 1, inp, bits, total, v, hv => by
    simp only [base2bGo, List.mem_cons] at hv
    rcases hv with rfl | htail
    · exact Nat.mod_lt _ (Nat.two_pow_pos b)
    · exact base2bGo_lt x b o _ _ _ v htail

private theorem wotsDigits_lt (p : Params) (msg : Bytes) (i : Nat) (hi : i < p.len) :
    (wotsDigits p msg)[i]! < p.w := by
  unfold wotsDigits
  dsimp only
  have h1 : (base2b msg p.lgw p.len1).length = p.len1 := base2bGo_len _ _ _ _ _ _
  have h2 : (base2b (toByte (((base2b msg p.lgw p.len1).foldl (fun c x => c + (p.w - 1 - x)) 0) <<<
      ((8 - ((p.len2 * p.lgw) % 8)) % 8)) ((p.len2 * p.lgw + 7) / 8)) p.lgw p.len2).length = p.len2 :=
    base2bGo_len _ _ _ _ _ _
  have hlen : (base2b msg p.lgw p.len1 ++ base2b (toByte (((base2b msg p.lgw p.len1).foldl (fun c x => c + (p.w - 1 - x)) 0) <<<
      ((8 - ((p.len2 * p.lgw) % 8)) % 8)) ((p.len2 * p.lgw + 7) / 8)) p.lgw p.len2).length = p.len := by
    simp [Params.len, h1, h2]
  have hmem : (base2b msg p.lgw p.len1 ++ base2b (toByte (((base2b msg p.lgw p.len1).foldl (fun c x => c + (p.w - 1 - x)) 0) <<<
      ((8 - ((p.len2 * p.lgw) % 8)) % 8)) ((p.len2 * p.lgw + 7) / 8)) p.lgw p.len2)[i]! ∈
      base2b msg p.lgw p.len1 ++ base2b (toByte (((base2b msg p.lgw p.len1).foldl (fun c x => c + (p.w - 1 - x)) 0) <<<
      ((8 - ((p.len2 * p.lgw) % 8)) % 8)) ((p.len2 * p.lgw + 7) / 8)) p.lgw p.len2 := by
    rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _
  rw [List.mem_append] at hmem
  rcases hmem with h | h
  · exact base2bGo_lt _ _ _ _ _ _ _ h
  · exact base2bGo_lt _ _ _ _ _ _ _ h

private theorem chain_add (p : Params) (x : Bytes) (i s t : Nat) (pk : Bytes) (a : Adrs) :
    chain p (chain p x i s pk a) (i + s) t pk a = chain p x i (s + t) pk a := by
  induction t with
  | zero => simp [chain]
  | succ t ih =>
    unfold chain at ih ⊢
    rw [← Nat.add_assoc, List.range_succ (n := t), List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.range_succ (n := s + t), List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih, Nat.add_assoc]

theorem wots_complete (p : Params) (hv : p.Valid) (msg skSeed pkSeed : Bytes) (a : Adrs) :
    wotsPkFromSig p (wotsSign p msg skSeed pkSeed a) msg pkSeed a = wotsPkGen p skSeed pkSeed a := by
  unfold wotsPkFromSig wotsSign wotsPkGen
  dsimp only
  apply congrArg (T p pkSeed (wotsPkAdrs a))
  have hpiece : ∀ j, (chain p (PRF p pkSeed skSeed { wotsSkAdrs a with word2 := j }) 0
      ((wotsDigits p msg)[j]!) pkSeed { a with word2 := j }).length = p.n :=
    fun j => chain_len hv _ (PRF_len hv _ _ _) _ _ _ _
  rw [List.flatMap, List.flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  have hilt : i < p.len := List.mem_range.mp hi
  rw [← List.flatMap, block_flatMap _ hpiece p.len i hilt]
  have hd : (wotsDigits p msg)[i]! < p.w := wotsDigits_lt p msg i hilt
  have hch := chain_add p (PRF p pkSeed skSeed { wotsSkAdrs a with word2 := i })
    0 ((wotsDigits p msg)[i]!) (p.w - 1 - (wotsDigits p msg)[i]!) pkSeed { a with word2 := i }
  simp only [Nat.zero_add] at hch
  rw [hch, show (wotsDigits p msg)[i]! + (p.w - 1 - (wotsDigits p msg)[i]!) = p.w - 1 by omega]

private theorem xor_one_eq (t : Nat) : t ^^^ 1 = if t % 2 = 0 then t + 1 else t - 1 := by
  have hbit : ∀ q : Nat, (2 * q) ^^^ 1 = 2 * q + 1 ∧ (2 * q + 1) ^^^ 1 = 2 * q := by
    intro q
    have h0 : (2 * q) ^^^ 1 = 2 * q + 1 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_xor]
      cases k with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        simp only [Nat.testBit_succ]
        rw [show (1 : Nat) / 2 = 0 by decide, show (2 * q + 1) / 2 = q by omega, show (2 * q) / 2 = q by omega]
        simp
    constructor
    · exact h0
    · rw [← h0, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  by_cases he : t % 2 = 0
  · simp only [he, ite_true]
    have ht : t = 2 * (t / 2) := by omega
    rw [ht]; exact (hbit (t / 2)).1
  · simp only [he, ite_false]
    have ht : t = 2 * (t / 2) + 1 := by omega
    rw [ht]; simpa using (hbit (t / 2)).2

private theorem climb_node (p : Params) (node : Nat → Nat → Bytes) (pkSeed : Bytes) (a : Adrs)
    (hstep : ∀ h t,
      node (h + 1) t = H p pkSeed { a with word2 := h + 1, word3 := t } (node h (2 * t) ++ node h (2 * t + 1)))
    (auth : Bytes) (height idx : Nat)
    (hauth : ∀ j < height, block p auth j = node j ((idx / 2 ^ j) ^^^ 1)) :
    climb p (node 0 idx) idx idx auth height pkSeed a = node height (idx / 2 ^ height) := by
  unfold climb
  suffices ∀ k ≤ height,
      (List.range k).foldl
        (fun (st : Bytes × Nat) j =>
          let (cur, ti) := st
          if (idx / 2 ^ j) % 2 = 0 then
            let ti := ti / 2
            (H p pkSeed { a with word2 := j + 1, word3 := ti } (cur ++ block p auth j), ti)
          else
            let ti := (ti - 1) / 2
            (H p pkSeed { a with word2 := j + 1, word3 := ti } (block p auth j ++ cur), ti))
        (node 0 idx, idx) = (node k (idx / 2 ^ k), idx / 2 ^ k) from
    congrArg Prod.fst (this height (Nat.le_refl _))
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    dsimp only
    rw [hauth k (by omega), xor_one_eq]
    have hdiv : (idx / 2 ^ k) / 2 = idx / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    by_cases he : (idx / 2 ^ k) % 2 = 0
    · simp only [he, ite_true, hdiv, Prod.mk.injEq, and_true]
      have h0 : idx / 2 ^ k = 2 * (idx / 2 ^ (k + 1)) := by rw [← hdiv]; omega
      rw [hstep k (idx / 2 ^ (k + 1)), h0]
    · simp only [he, ite_false, Prod.mk.injEq]
      have h1 : idx / 2 ^ k = 2 * (idx / 2 ^ (k + 1)) + 1 := by rw [← hdiv]; omega
      have hsub : (idx / 2 ^ k - 1) / 2 = (idx / 2 ^ k) / 2 := by rw [h1]; omega
      rw [hsub, hdiv, hstep k (idx / 2 ^ (k + 1)), h1, Nat.add_sub_cancel]
      exact ⟨rfl, rfl⟩

private theorem xmssNode_len {p : Params} (hv : p.Valid) (sk pk : Bytes) (i z : Nat) (a : Adrs) :
    (xmssNode p sk i z pk a).length = p.n := by
  cases z with
  | zero => exact T_len hv _ _ _
  | succ z => exact H_len hv _ _ _

private theorem wotsSign_len {p : Params} (hv : p.Valid) (msg sk pk : Bytes) (a : Adrs) :
    (wotsSign p msg sk pk a).length = p.len * p.n := by
  unfold wotsSign
  rw [flatMap_const_len _ _ p.n (fun j _ => chain_len hv _ (PRF_len hv _ _ _) _ _ _ _), List.length_range]

private theorem xmssSign_len {p : Params} (hv : p.Valid) (msg sk pk : Bytes) (idx : Nat) (a : Adrs) :
    (xmssSign p msg sk idx pk a).length = p.xmssSigBytes := by
  unfold xmssSign Params.xmssSigBytes
  rw [List.length_append, wotsSign_len hv,
      flatMap_const_len _ _ p.n (fun j _ => xmssNode_len hv _ _ _ _ _), List.length_range, Nat.add_mul]

theorem xmss_complete (p : Params) (hv : p.Valid) (msg skSeed pkSeed : Bytes)
    (idx : Nat) (hidx : idx < 2 ^ p.hp) (a : Adrs) :
    xmssPkFromSig p idx (xmssSign p msg skSeed idx pkSeed a) msg pkSeed a =
      xmssNode p skSeed 0 p.hp pkSeed a := by
  unfold xmssPkFromSig xmssSign
  dsimp only
  have hwl := wotsSign_len hv msg skSeed pkSeed { a.setTypeAndClear WOTS_HASH with keypair := idx }
  have hal : ((List.range p.hp).flatMap fun j => xmssNode p skSeed ((idx / 2 ^ j) ^^^ 1) j pkSeed a).length = p.hp * p.n := by
    rw [flatMap_const_len _ _ p.n (fun j _ => xmssNode_len hv _ _ _ _ _), List.length_range]
  rw [List.take_left' hwl, List.drop_left' hwl, List.take_of_length_le (by omega)]
  rw [wots_complete p hv]
  have hcl := climb_node p (fun z i => xmssNode p skSeed i z pkSeed a) pkSeed (a.setTypeAndClear TREE)
    (fun h t => rfl)
    ((List.range p.hp).flatMap fun j => xmssNode p skSeed ((idx / 2 ^ j) ^^^ 1) j pkSeed a)
    p.hp idx
    (fun j hj => block_flatMap _ (fun k => xmssNode_len hv _ _ _ _ _) p.hp j hj)
  have hzero : idx / 2 ^ p.hp = 0 := Nat.div_eq_of_lt hidx
  rw [hzero] at hcl
  exact hcl

private theorem ht_step_inv (p : Params) (hv : p.Valid) (msg skSeed pkSeed : Bytes)
    (idxTree idxLeaf : Nat) (hleaf : idxLeaf < 2 ^ p.hp) :
    ∀ k ≤ p.d,
      let st := (List.range k).foldl
        (fun (st : Bytes × Bytes × Nat × Nat) j =>
          let (sig, root, tree, leaf) := st
          let adrs := { Adrs.zero with layer := j, tree := tree }
          let s := xmssSign p root skSeed leaf pkSeed adrs
          (sig ++ s, xmssPkFromSig p leaf s root pkSeed adrs, tree >>> p.hp, tree % 2 ^ p.hp))
        ([], msg, idxTree, idxLeaf)
      st.1.length = k * p.xmssSigBytes ∧
      st.2.2.2 < 2 ^ p.hp ∧
      (0 < k → st.2.1 = xmssNode p skSeed 0 p.hp pkSeed { Adrs.zero with layer := k - 1, tree := idxTree >>> ((k - 1) * p.hp) }) ∧
      st.2.2.1 = idxTree >>> (k * p.hp) := by
  intro k hk
  induction k with
  | zero =>
    simp [hleaf]
  | succ k ih =>
    have ⟨hlen, hlf, hrt, htr⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hgen : (List.foldl _ ([], msg, idxTree, idxLeaf) (List.range k)) = prev at hlen hlf hrt htr ⊢
    rcases prev with ⟨sig, root, tree, leaf⟩
    dsimp only at hlen hlf hrt htr ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hlen, xmssSign_len hv, Nat.add_mul, Nat.one_mul]
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · intro _
      rw [xmss_complete p hv _ _ _ _ hlf, htr, Nat.add_sub_cancel]
    · rw [htr, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_mul, Nat.one_mul]

theorem ht_complete (p : Params) (hv : p.Valid) (msg skSeed pkSeed : Bytes)
    (idxTree idxLeaf : Nat) (htree : idxTree < 2 ^ (p.h - p.hp)) (hleaf : idxLeaf < 2 ^ p.hp) :
    htVerify p msg (htSign p msg skSeed pkSeed idxTree idxLeaf) pkSeed idxTree idxLeaf
      (xmssNode p skSeed 0 p.hp pkSeed { Adrs.zero with layer := p.d - 1 }) = true := by
  let signStep : (Bytes × Bytes × Nat × Nat) → Nat → (Bytes × Bytes × Nat × Nat) :=
    fun (sig, root, tree, leaf) j =>
      let adrs := { Adrs.zero with layer := j, tree := tree }
      let s := xmssSign p root skSeed leaf pkSeed adrs
      (sig ++ s, xmssPkFromSig p leaf s root pkSeed adrs, tree >>> p.hp, tree % 2 ^ p.hp)
  have hprefix : ∀ k ≤ p.d,
      ∃ tail, ((List.range p.d).foldl signStep ([], msg, idxTree, idxLeaf)).1 =
        ((List.range k).foldl signStep ([], msg, idxTree, idxLeaf)).1 ++ tail := by
    intro k hk
    have hsplit : List.range p.d = List.range k ++ (List.range (p.d - k)).map (· + k) := by
      have h1 : p.d = k + (p.d - k) := by omega
      have h2 : List.range p.d = List.range (k + (p.d - k)) := congrArg List.range h1
      rw [h2, List.range_add]
      simp [Nat.add_comm]
    rw [hsplit, List.foldl_append]
    suffices ∀ (l : List Nat) (st : Bytes × Bytes × Nat × Nat),
        ∃ tail, (l.foldl signStep st).1 = st.1 ++ tail from this _ _
    intro l; induction l with
    | nil => intro st; exact ⟨[], by simp⟩
    | cons j js ih =>
      intro st
      rcases ih (signStep st j) with ⟨t, ht⟩
      exact ⟨xmssSign p st.2.1 skSeed st.2.2.2 pkSeed { Adrs.zero with layer := j, tree := st.2.2.1 } ++ t,
             by simpa [signStep, List.append_assoc] using ht⟩
  have hslice : ∀ j < p.d,
      let stj := (List.range j).foldl signStep ([], msg, idxTree, idxLeaf)
      let fullSig := htSign p msg skSeed pkSeed idxTree idxLeaf
      (fullSig.drop (j * p.xmssSigBytes)).take p.xmssSigBytes =
        xmssSign p stj.2.1 skSeed stj.2.2.2 pkSeed { Adrs.zero with layer := j, tree := stj.2.2.1 } := by
    intro j hj
    rcases hprefix (j + 1) (by omega) with ⟨tail, htail⟩
    have hfull : htSign p msg skSeed pkSeed idxTree idxLeaf =
        ((List.range (j + 1)).foldl signStep ([], msg, idxTree, idxLeaf)).1 ++ tail := htail
    rw [hfull, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [signStep]
    have hinv := ht_step_inv p hv msg skSeed pkSeed idxTree idxLeaf hleaf j (by omega)
    rw [List.append_assoc, List.drop_left' hinv.1, List.take_left' (xmssSign_len hv _ _ _ _ _)]
  have htrack : ∀ k ≤ p.d,
      let vSt := (List.range k).foldl
        (fun (st : Bytes × Nat × Nat) j =>
          let (node, tree, leaf) := st
          let adrs := { Adrs.zero with layer := j, tree := tree }
          let s := ((htSign p msg skSeed pkSeed idxTree idxLeaf).drop (j * p.xmssSigBytes)).take p.xmssSigBytes
          (xmssPkFromSig p leaf s node pkSeed adrs, tree >>> p.hp, tree % 2 ^ p.hp))
        (msg, idxTree, idxLeaf)
      vSt = ((List.range k).foldl signStep ([], msg, idxTree, idxLeaf)).2 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      dsimp only [signStep]
      rw [hslice k (by omega)]
  unfold htVerify
  have hfin := htrack p.d (Nat.le_refl _)
  rw [hfin]
  have hinv := ht_step_inv p hv msg skSeed pkSeed idxTree idxLeaf hleaf p.d (Nat.le_refl _)
  have hd_pos : 0 < p.d := by have := hv.d_ge; omega
  have hroot := hinv.2.2.1 hd_pos
  have htree_zero : idxTree >>> ((p.d - 1) * p.hp) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hmul : (p.d - 1) * p.hp = p.h - p.hp := by
      have hh := hv.h_eq
      have h1 : p.d * p.hp = (p.d - 1) * p.hp + p.hp := by
        rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left p.hp hd_pos; omega
      omega
    rw [hmul]
    exact Nat.div_eq_of_lt htree
  rw [htree_zero] at hroot
  have hroot' : ((List.range p.d).foldl signStep ([], msg, idxTree, idxLeaf)).2.1 =
      xmssNode p skSeed 0 p.hp pkSeed { Adrs.zero with layer := p.d - 1 } := hroot
  simp [hroot']

private theorem forsSign_len {p : Params} (hv : p.Valid) (md sk pk : Bytes) (a : Adrs) :
    (forsSign p md sk pk a).length = p.forsSigBytes := by
  unfold forsSign Params.forsSigBytes
  rw [flatMap_const_len _ _ ((1 + p.a) * p.n) (fun i _ => by
    rw [List.length_append, forsSkGen, PRF_len hv,
        flatMap_const_len _ _ p.n (fun j _ => by cases j with | zero => exact F_len hv _ _ _ | succ _ => exact H_len hv _ _ _),
        List.length_range, Nat.add_mul, Nat.one_mul]), List.length_range, Nat.mul_assoc]

private theorem sigBytes_parts (p : Params) (hv : p.Valid) :
    p.n + p.forsSigBytes + p.d * p.xmssSigBytes = p.sigBytes := by
  simp only [Params.sigBytes, Params.forsSigBytes, Params.xmssSigBytes]
  have hh := hv.h_eq
  have h1 : (p.len + p.hp) * p.n = p.len * p.n + p.hp * p.n := Nat.add_mul _ _ _
  have h2 : p.d * (p.len * p.n + p.hp * p.n) = p.d * (p.len * p.n) + p.d * (p.hp * p.n) := Nat.mul_add _ _ _
  rw [hh, h1, h2]
  have h3 : (1 + p.k * (1 + p.a) + p.d * p.hp + p.d * p.len) * p.n =
      p.n + p.k * (1 + p.a) * p.n + (p.d * p.hp) * p.n + (p.d * p.len) * p.n := by
    simp [Nat.add_mul, Nat.one_mul]
  rw [h3, Nat.mul_assoc p.d p.hp p.n, Nat.mul_assoc p.d p.len p.n]
  omega

private theorem h_div_d (p : Params) (hv : p.Valid) : p.h / p.d = p.hp := by
  have hh := hv.h_eq; have hd := hv.d_ge
  rw [hh, Nat.mul_div_cancel_left _ (by omega)]

theorem keygen_keyOk (p : Params) (hv : p.Valid) (skSeed skPrf pkSeed : Bytes)
    (h1 : skSeed.length = p.n) (h2 : skPrf.length = p.n) (h3 : pkSeed.length = p.n) :
    KeyOk p (slhKeygenInternal p skSeed skPrf pkSeed).1 ∧
      (slhKeygenInternal p skSeed skPrf pkSeed).2 = skPk p (slhKeygenInternal p skSeed skPrf pkSeed).1 := by
  have hr := xmssNode_len hv skSeed pkSeed 0 p.hp { Adrs.zero with layer := p.d - 1 }
  have b0 : ∀ x rest : Bytes, x.length = p.n → block p (x ++ rest) 0 = x := by
    intro x rest hx; simp [block, List.take_left' hx]
  have bs : ∀ x rest : Bytes, x.length = p.n → ∀ i, block p (x ++ rest) (i + 1) = block p rest i := by
    intro x rest hx i
    simp only [block, Nat.add_mul, Nat.one_mul, Nat.add_comm _ p.n, ← List.drop_drop, List.drop_left' hx]
  simp only [slhKeygenInternal, List.append_assoc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [h1, h2, h3, hr]; omega
  · rw [b0 _ _ h1, bs _ _ h1 1, bs _ _ h2 0, b0 _ _ h3, bs _ _ h1 2, bs _ _ h2 1, bs _ _ h3 0]
    simp [block, List.take_of_length_le, hr]
  · simp only [skPk, show 2 * p.n = p.n + p.n from by omega, ← List.drop_drop, List.drop_left' h1, List.drop_left' h2]
    rw [List.take_of_length_le (by simp [h3, hr])]

private theorem slhVerifyInternal_of_parts (p : Params) (hv : p.Valid) (msg sk : Bytes)
    (r sigFors sigHt : Bytes)
    (hr : r.length = p.n) (hf : sigFors.length = p.forsSigBytes) (hh : sigHt.length = p.d * p.xmssSigBytes) :
    let pk := skPk p sk
    let digest := Hmsg p r (block p sk 2) (block p sk 3) msg
    let md := digest.take p.mdBytes
    let idxTree := digestTree p digest
    let idxLeaf := digestLeaf p digest
    let adrs := { ({ Adrs.zero with tree := idxTree }.setTypeAndClear FORS_TREE) with keypair := idxLeaf }
    slhVerifyInternal p msg (r ++ sigFors ++ sigHt) pk =
      htVerify p (forsPkFromSig p sigFors md (block p sk 2) adrs) sigHt (block p sk 2) idxTree idxLeaf (block p sk 3) := by
  have hpk0 : block p (skPk p sk) 0 = block p sk 2 := by
    simp only [block, skPk, Nat.zero_mul, List.drop_zero]
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hpk1 : block p (skPk p sk) 1 = block p sk 3 := by
    simp only [block, skPk, Nat.one_mul]
    rw [List.drop_take, show 2 * p.n - p.n = p.n by omega, List.drop_drop, show 2 * p.n + p.n = 3 * p.n by omega,
        List.take_take, Nat.min_self]
  have hlen : (r ++ sigFors ++ sigHt).length = p.sigBytes := by
    rw [List.length_append, List.length_append, hr, hf, hh, sigBytes_parts p hv]
  have hr_ext : (r ++ sigFors ++ sigHt).take p.n = r := by
    rw [List.append_assoc, List.take_left' hr]
  have hsf_ext : ((r ++ sigFors ++ sigHt).drop p.n).take p.forsSigBytes = sigFors := by
    rw [List.append_assoc, List.drop_left' hr, List.take_left' hf]
  have hht_ext : (r ++ sigFors ++ sigHt).drop (p.n + p.forsSigBytes) = sigHt := by
    rw [List.append_assoc, ← List.drop_drop, List.drop_left' hr, List.drop_left' hf]
  unfold slhVerifyInternal
  simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, hpk0, hpk1, hr_ext, hsf_ext, hht_ext]

theorem slh_complete_internal (p : Params) (hv : p.Valid) (msg sk addrnd : Bytes) (hk : KeyOk p sk) :
    slhVerifyInternal p msg (slhSignInternal p msg sk addrnd) (skPk p sk) = true := by
  unfold slhSignInternal
  dsimp only
  generalize hr_def : PRFmsg p (block p sk 1) addrnd msg = r
  have hrl : r.length = p.n := hr_def ▸ PRFmsg_len hv _ _ _
  generalize hd_def : Hmsg p r (block p sk 2) (block p sk 3) msg = digest
  have hleaf_lt : digestLeaf p digest < 2 ^ p.hp := by
    simp only [digestLeaf, h_div_d p hv]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have htree_lt : digestTree p digest < 2 ^ (p.h - p.hp) := by
    simp only [digestTree, h_div_d p hv]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  generalize hsf_def : forsSign p (digest.take p.mdBytes) (block p sk 0) (block p sk 2)
    { ({ Adrs.zero with tree := digestTree p digest }.setTypeAndClear FORS_TREE) with keypair := digestLeaf p digest } = sigFors
  have hfl : sigFors.length = p.forsSigBytes := hsf_def ▸ forsSign_len hv _ _ _ _
  generalize hpf_def : forsPkFromSig p sigFors (digest.take p.mdBytes) (block p sk 2)
    { ({ Adrs.zero with tree := digestTree p digest }.setTypeAndClear FORS_TREE) with keypair := digestLeaf p digest } = pkFors
  generalize hht_def : htSign p pkFors (block p sk 0) (block p sk 2) (digestTree p digest) (digestLeaf p digest) = sigHt
  have hhl : sigHt.length = p.d * p.xmssSigBytes :=
    hht_def ▸ (ht_step_inv p hv _ _ _ _ _ hleaf_lt p.d (Nat.le_refl _)).1
  have hvp := slhVerifyInternal_of_parts p hv msg sk r sigFors sigHt hrl hfl hhl
  dsimp only at hvp
  rw [hvp, hd_def, hpf_def, ← hht_def, hk.2]
  exact ht_complete p hv pkFors (block p sk 0) (block p sk 2) (digestTree p digest) (digestLeaf p digest) htree_lt hleaf_lt

theorem slh_complete (p : Params) (hv : p.Valid) (msg ctx sk addrnd : Bytes)
    (hc : ctx.length ≤ 255) (hk : KeyOk p sk) :
    ∃ sig, slhSign p msg ctx sk addrnd = some sig ∧ slhVerify p msg sig ctx (skPk p sk) = true := by
  refine ⟨slhSignInternal p (withContext msg ctx) sk addrnd, ?_, ?_⟩
  · simp [slhSign, show ¬ ctx.length > 255 by omega]
  · simp only [slhVerify, show ¬ ctx.length > 255 by omega, ↓reduceIte]
    exact slh_complete_internal p hv _ _ _ hk

end Proofs.SpecRoundTrip
