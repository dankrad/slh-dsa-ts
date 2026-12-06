import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Core
import Proofs.Params
import Proofs.Hashes
import Proofs.Primitives

/-!
# Self-Contained Primitives Congruence for \`Generated.Core\`

Proves that every SLH-DSA core function in \`Generated.Core\` evaluates identically
under \`verifiedPrimitives\` (extracted from pure-TS \`src/primitives.ts\`) and
\`specPrimitives\` on all valid FIPS 205 parameter sets and messages up to \`2^46\` bytes.
-/

namespace Proofs.VerifiedCore

open CoreTS Generated.Core Proofs.Params Proofs.Hashes Proofs.Primitives

/-! ## Generic TSM combinators (zero-unfolding, fast compilation) -/

private theorem bind_pure_tsm {α : Type} (x : TSM α) : (x >>= pure) = x := by
  cases x <;> rfl

private theorem bind_congr_ok {α β : Type} {x y : TSM α} {f g : α → TSM β}
    (hxy : x = y) (hfg : ∀ a, y = .ok a → f a = g a) : (x >>= f) = (y >>= g) := by
  rw [hxy]; cases hy : y with
  | error _ => rfl
  | ok a => exact hfg a hy

private theorem bind_congr_id {α β : Type} {x : TSM α} {f g : α → TSM β}
    (hfg : ∀ a, x = .ok a → f a = g a) : (x >>= f) = (x >>= g) :=
  bind_congr_ok rfl hfg

private theorem bind_ok_elim {α β : Type} {x : TSM α} {f : α → TSM β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases hx : x with
  | error _ => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

private theorem tsForRangeGo_congr {α : Type} (f g : α → Nat → TSM α) (P : α → Prop)
    (i rem : Nat) (st : α) (hst : P st)
    (hstep : ∀ k a, i ≤ k → k < i + rem → P a → f a k = g a k ∧ ∀ a', g a k = .ok a' → P a') :
    tsForRangeGo f i rem st = tsForRangeGo g i rem st ∧ ∀ r, tsForRangeGo g i rem st = .ok r → P r := by
  induction rem generalizing i st with
  | zero => exact ⟨rfl, fun r hr => by cases hr; exact hst⟩
  | succ rem ih =>
    simp only [tsForRangeGo]
    have ⟨hfg, hpa⟩ := hstep i st (Nat.le_refl _) (by omega) hst
    refine ⟨bind_congr_ok hfg fun st' hst' => (ih (i + 1) st' (hpa st' hst') fun k a hk1 hk2 ha => hstep k a (by omega) (by omega) ha).1,
      fun r hr => ?_⟩
    rcases bind_ok_elim hr with ⟨st', hst', hrest⟩
    exact (ih (i + 1) st' (hpa st' hst') fun k a hk1 hk2 ha => hstep k a (by omega) (by omega) ha).2 r hrest

private theorem tsForRange_congr {α : Type} (n : Nat) (init : α)
    (f g : α → Nat → TSM α) (P : α → Prop) (hinit : P init)
    (hstep : ∀ i a, i < n → P a → f a i = g a i ∧ ∀ a', g a i = .ok a' → P a') :
    tsForRange n init f = tsForRange n init g ∧ ∀ r, tsForRange n init g = .ok r → P r := by
  unfold tsForRange
  by_cases hsafe : n ≤ MAX_SAFE_INT
  · simp only [hsafe, ↓reduceIte]
    exact tsForRangeGo_congr f g P 0 n init hinit (fun k a _ hk ha => hstep k a (by omega) ha)
  · simp only [hsafe, ↓reduceIte]
    exact ⟨trivial, fun _ h => by cases h⟩

private theorem tsMapRangeGo_congr {α : Type} (f g : Nat → TSM α) (P : α → Prop)
    (i rem : Nat)
    (hstep : ∀ k, i ≤ k → k < i + rem → f k = g k ∧ ∀ a, g k = .ok a → P a) :
    tsMapRangeGo f i rem = tsMapRangeGo g i rem ∧
    ∀ rs, tsMapRangeGo g i rem = .ok rs → rs.length = rem ∧ ∀ r ∈ rs, P r := by
  induction rem generalizing i with
  | zero => exact ⟨rfl, fun rs hrs => by cases hrs; exact ⟨rfl, fun _ h => by cases h⟩⟩
  | succ rem ih =>
    simp only [tsMapRangeGo]
    have ⟨hfg, hpa⟩ := hstep i (Nat.le_refl _) (by omega)
    have ⟨hrest, hpre⟩ := ih (i + 1) (fun k hk1 hk2 => hstep k (by omega) (by omega))
    refine ⟨bind_congr_ok hfg fun _ _ => bind_congr_ok hrest fun _ _ => rfl, fun rs hrs => ?_⟩
    rcases bind_ok_elim hrs with ⟨x, hx, hrs2⟩
    rcases bind_ok_elim hrs2 with ⟨xs, hxs, hok⟩
    cases hok
    have ⟨hlen, hel⟩ := hpre xs hxs
    refine ⟨by simp [hlen], fun r hr => ?_⟩
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hpa r hx
    · exact hel r hr

private theorem tsMapRange_congr {α : Type} (n : Nat)
    (f g : Nat → TSM α) (P : α → Prop)
    (hstep : ∀ i, i < n → f i = g i ∧ ∀ a, g i = .ok a → P a) :
    tsMapRange n f = tsMapRange n g ∧
    ∀ rs, tsMapRange n g = .ok rs → rs.length = n ∧ ∀ r ∈ rs, P r := by
  unfold tsMapRange
  by_cases hsafe : n ≤ MAX_SAFE_INT
  · simp only [hsafe, ↓reduceIte]
    exact tsMapRangeGo_congr f g P 0 n (fun k _ hk => hstep k (by omega))
  · simp only [hsafe, ↓reduceIte]
    exact ⟨trivial, fun _ h => by cases h⟩

private theorem list_flatten_len_le {l : List Bytes} {k m : Nat}
    (hlen : l.length = k) (helem : ∀ b ∈ l, b.length ≤ m) :
    l.flatten.length ≤ k * m := by
  induction l generalizing k with
  | nil => simp at hlen; subst hlen; simp
  | cons b bs ih =>
    simp only [List.length_cons] at hlen
    cases k with
    | zero => omega
    | succ k =>
      have hb : b.length ≤ m := helem b (by simp)
      have hbs := ih (k := k) (by omega) (fun x hx => helem x (by simp [hx]))
      simp only [List.flatten_cons, List.length_append, Nat.succ_mul]
      omega

private theorem shake256_len (m : Bytes) (n : Nat) : (Spec.shake256 m n).length = n := by
  unfold Spec.shake256
  suffices h : ∀ (n : Nat) (a : Spec.Keccak.State) (pos : Nat), (Spec.Keccak.squeeze a pos n).length = n from h n _ 0
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro a pos; simp only [Spec.Keccak.squeeze]; split <;> simp [ih]

private theorem tsBytesConcat_len {l : List Bytes} {r : Bytes}
    (h : tsBytesConcat l = .ok r) : r.length = l.flatten.length := by
  unfold tsBytesConcat at h; cases h; rfl

private theorem tsBytesSlice_len {b : Bytes} {s e : Nat} {r : Bytes}
    (h : tsBytesSlice b s e = .ok r) : r.length = e - s := by
  unfold tsBytesSlice at h; split at h
  · cases h; simp; omega
  · cases h

private theorem tsZeroBytes_len {n : Nat} {r : Bytes} (h : tsZeroBytes n = .ok r) : r.length = n := by
  unfold tsZeroBytes at h; split at h <;> cases h; simp

private theorem tsBytesFromNums_len {ns : List Nat} {r : Bytes}
    (h : tsBytesFromNums ns = .ok r) : r.length = ns.length := by
  unfold tsBytesFromNums at h; split at h <;> cases h; simp

private theorem toByteBig_len {v k : Nat} {r : Bytes} (h : toByteBig v k = .ok r) : r.length = k := by
  unfold toByteBig at h
  rcases bind_ok_elim h with ⟨ns, hns, h2⟩
  have hlen := ((tsMapRange_congr k _ _ (fun _ => True) (fun _ _ => ⟨rfl, fun _ _ => trivial⟩)).2 ns hns).1
  rw [tsBytesFromNums_len h2, hlen]

private theorem toByte_len {v k : Nat} {r : Bytes} (h : toByte v k = .ok r) : r.length = k := by
  unfold toByte at h
  rcases bind_ok_elim h with ⟨_, _, h2⟩
  exact toByteBig_len h2

private theorem encodeAdrs_len {a : Adrs} {r : Bytes} (h : encodeAdrs a = .ok r) : r.length = 32 := by
  unfold encodeAdrs at h
  rcases bind_ok_elim h with ⟨r1, h1, h⟩
  rcases bind_ok_elim h with ⟨r2, h2, h⟩
  rcases bind_ok_elim h with ⟨r3, h3, h⟩
  rcases bind_ok_elim h with ⟨r4, h4, h⟩
  rcases bind_ok_elim h with ⟨r5, h5, h⟩
  rcases bind_ok_elim h with ⟨r6, h6, h⟩
  rw [tsBytesConcat_len h]
  have := toByte_len h1; have := toByteBig_len h2; have := toByte_len h3
  have := toByte_len h4; have := toByte_len h5; have := toByte_len h6
  simp; omega

private theorem encodeAdrsCompressed_len {a : Adrs} {r : Bytes}
    (h : encodeAdrsCompressed a = .ok r) : r.length = 22 := by
  unfold encodeAdrsCompressed at h
  rcases bind_ok_elim h with ⟨r1, h1, h⟩
  rcases bind_ok_elim h with ⟨r2, h2, h⟩
  rcases bind_ok_elim h with ⟨r3, h3, h⟩
  rcases bind_ok_elim h with ⟨r4, h4, h⟩
  rcases bind_ok_elim h with ⟨r5, h5, h⟩
  rcases bind_ok_elim h with ⟨r6, h6, h⟩
  rw [tsBytesConcat_len h]
  have := toByte_len h1; have := toByteBig_len h2; have := toByte_len h3
  have := toByte_len h4; have := toByte_len h5; have := toByte_len h6
  simp; omega

private theorem block_len {p : Parameters} {bs : Bytes} {i : Nat} {r : Bytes}
    (h : block p bs i = .ok r) : r.length = p.n := by
  unfold block at h
  rcases bind_ok_elim h with ⟨off, _, h⟩
  rcases bind_ok_elim h with ⟨endOff, hadd, h⟩
  have hlen := tsBytesSlice_len h
  unfold tsAdd at hadd; split at hadd <;> cases hadd; omega

/-! ## Hash-function congruence (\`verifiedPrimitives\` = \`specPrimitives\`) -/

private theorem sha2_pad_hash_congr (n padB : Nat) (hn : n ≤ 32) (hpb : padB ≤ 128)
    (pkSeed : Bytes) (a : Adrs) (msg : Bytes) (hpk : pkSeed.length ≤ 2 ^ 40) (hm : msg.length ≤ 2 ^ 40)
    (use512 : Bool) :
    (do let __t4 ← tsSub padB n; let __r5 ← tsZeroBytes __t4; let __r6 ← encodeAdrsCompressed a
        let __r7 ← tsBytesConcat [pkSeed, __r5, __r6, msg]
        let __p8 := if use512 then verifiedPrimitives.sha512 __r7 else verifiedPrimitives.sha256 __r7
        tsBytesSlice __p8 0 n) =
    (do let __t4 ← tsSub padB n; let __r5 ← tsZeroBytes __t4; let __r6 ← encodeAdrsCompressed a
        let __r7 ← tsBytesConcat [pkSeed, __r5, __r6, msg]
        let __p8 := if use512 then specPrimitives.sha512 __r7 else specPrimitives.sha256 __r7
        tsBytesSlice __p8 0 n) ∧
    ∀ r, (do let __t4 ← tsSub padB n; let __r5 ← tsZeroBytes __t4; let __r6 ← encodeAdrsCompressed a
             let __r7 ← tsBytesConcat [pkSeed, __r5, __r6, msg]
             let __p8 := if use512 then specPrimitives.sha512 __r7 else specPrimitives.sha256 __r7
             tsBytesSlice __p8 0 n) = .ok r → r.length ≤ 32 := by
  refine ⟨bind_congr_id fun padLen hs => bind_congr_id fun pad hz => bind_congr_id fun enc he =>
    bind_congr_id fun cat hcat => ?_, fun r hr => ?_⟩
  · have hpl : padLen ≤ 128 := by unfold tsSub at hs; split at hs <;> cases hs; omega
    have hcat_len : cat.length ≤ 2 ^ 49 := by
      rw [tsBytesConcat_len hcat]; have := tsZeroBytes_len hz; have := encodeAdrsCompressed_len he; simp; omega
    cases use512
    · simp only [Bool.false_eq_true, ↓reduceIte, verified_sha256 _ hcat_len, specPrimitives]
    · simp only [↓reduceIte, verified_sha512 _ hcat_len, specPrimitives]
  · rcases bind_ok_elim hr with ⟨_, _, hr⟩
    rcases bind_ok_elim hr with ⟨_, _, hr⟩
    rcases bind_ok_elim hr with ⟨_, _, hr⟩
    rcases bind_ok_elim hr with ⟨_, _, hr⟩
    have := tsBytesSlice_len hr; omega

theorem hashF_congr (p : Parameters) (hn : p.n ≤ 32) (pkSeed : Bytes) (a : Adrs) (msg : Bytes)
    (hpk : pkSeed.length ≤ 2 ^ 40) (hm : msg.length ≤ 2 ^ 40) :
    hashF verifiedPrimitives p pkSeed a msg = hashF specPrimitives p pkSeed a msg ∧
    ∀ r, hashF specPrimitives p pkSeed a msg = .ok r → r.length ≤ 32 := by
  unfold hashF; cases hfam : p.family
  · simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
    simpa only [Bool.false_eq_true, ↓reduceIte] using sha2_pad_hash_congr p.n 64 hn (by decide) pkSeed a msg hpk hm false
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨bind_congr_id fun enc he => bind_congr_id fun cat hcat => ?_, fun r hr => ?_⟩
    · have hcl : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; have := encodeAdrs_len he; simp; omega
      rw [verified_shake256 _ _ hcl (by omega)]; rfl
    · rcases bind_ok_elim hr with ⟨_, _, hr⟩
      rcases bind_ok_elim hr with ⟨cat, _, hr⟩
      cases hr; rw [specPrimitives]; dsimp only; rw [shake256_len]; omega

theorem hashPRF_congr (p : Parameters) (hn : p.n ≤ 32) (pkSeed skSeed : Bytes) (a : Adrs)
    (hpk : pkSeed.length ≤ 2 ^ 40) (hsk : skSeed.length ≤ 2 ^ 40) :
    hashPRF verifiedPrimitives p pkSeed skSeed a = hashPRF specPrimitives p pkSeed skSeed a ∧
    ∀ r, hashPRF specPrimitives p pkSeed skSeed a = .ok r → r.length ≤ 32 := by
  unfold hashPRF; cases hfam : p.family
  · simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
    simpa only [Bool.false_eq_true, ↓reduceIte] using sha2_pad_hash_congr p.n 64 hn (by decide) pkSeed a skSeed hpk hsk false
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨bind_congr_id fun enc he => bind_congr_id fun cat hcat => ?_, fun r hr => ?_⟩
    · have hcl : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; have := encodeAdrs_len he; simp; omega
      rw [verified_shake256 _ _ hcl (by omega)]; rfl
    · rcases bind_ok_elim hr with ⟨_, _, hr⟩
      rcases bind_ok_elim hr with ⟨cat, _, hr⟩
      cases hr; rw [specPrimitives]; dsimp only; rw [shake256_len]; omega

theorem hashH_congr (p : Parameters) (hn : p.n ≤ 32) (pkSeed : Bytes) (a : Adrs) (msg : Bytes)
    (hpk : pkSeed.length ≤ 2 ^ 40) (hm : msg.length ≤ 2 ^ 40) :
    hashH verifiedPrimitives p pkSeed a msg = hashH specPrimitives p pkSeed a msg ∧
    ∀ r, hashH specPrimitives p pkSeed a msg = .ok r → r.length ≤ 32 := by
  unfold hashH; cases hfam : p.family
  · simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
    by_cases h16 : p.n = 16
    · simp only [h16, ↓reduceIte]
      simpa only [h16, Bool.false_eq_true, ↓reduceIte] using sha2_pad_hash_congr 16 64 (by decide) (by decide) pkSeed a msg hpk hm false
    · simp only [h16, ↓reduceIte]
      simpa only [↓reduceIte] using sha2_pad_hash_congr p.n 128 hn (by decide) pkSeed a msg hpk hm true
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨bind_congr_id fun enc he => bind_congr_id fun cat hcat => ?_, fun r hr => ?_⟩
    · have hcl : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; have := encodeAdrs_len he; simp; omega
      rw [verified_shake256 _ _ hcl (by omega)]; rfl
    · rcases bind_ok_elim hr with ⟨_, _, hr⟩
      rcases bind_ok_elim hr with ⟨cat, _, hr⟩
      cases hr; rw [specPrimitives]; dsimp only; rw [shake256_len]; omega

theorem hashT_congr (p : Parameters) (hn : p.n ≤ 32) (pkSeed : Bytes) (a : Adrs) (msg : Bytes)
    (hpk : pkSeed.length ≤ 2 ^ 40) (hm : msg.length ≤ 2 ^ 40) :
    hashT verifiedPrimitives p pkSeed a msg = hashT specPrimitives p pkSeed a msg ∧
    ∀ r, hashT specPrimitives p pkSeed a msg = .ok r → r.length ≤ 32 := by
  unfold hashT; cases hfam : p.family
  · simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
    by_cases h16 : p.n = 16
    · simp only [h16, ↓reduceIte]
      simpa only [h16, Bool.false_eq_true, ↓reduceIte] using sha2_pad_hash_congr 16 64 (by decide) (by decide) pkSeed a msg hpk hm false
    · simp only [h16, ↓reduceIte]
      simpa only [↓reduceIte] using sha2_pad_hash_congr p.n 128 hn (by decide) pkSeed a msg hpk hm true
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨bind_congr_id fun enc he => bind_congr_id fun cat hcat => ?_, fun r hr => ?_⟩
    · have hcl : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; have := encodeAdrs_len he; simp; omega
      rw [verified_shake256 _ _ hcl (by omega)]; rfl
    · rcases bind_ok_elim hr with ⟨_, _, hr⟩
      rcases bind_ok_elim hr with ⟨cat, _, hr⟩
      cases hr; rw [specPrimitives]; dsimp only; rw [shake256_len]; omega

theorem hashPRFmsg_congr (p : Parameters) (hn : p.n ≤ 32) (skPrf optRand msg : Bytes)
    (hk : skPrf.length ≤ 2 ^ 40) (hr : optRand.length ≤ 2 ^ 40) (hm : msg.length ≤ 2 ^ 47) :
    hashPRFmsg verifiedPrimitives p skPrf optRand msg = hashPRFmsg specPrimitives p skPrf optRand msg ∧
    ∀ r, hashPRFmsg specPrimitives p skPrf optRand msg = .ok r → r.length ≤ 32 := by
  unfold hashPRFmsg; cases hfam : p.family
  · simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
    by_cases h16 : p.n = 16
    · simp only [h16, ↓reduceIte]
      refine ⟨bind_congr_id fun cat hcat => ?_, fun r hr0 => ?_⟩
      · have hcl : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp; omega
        rw [verified_hmacSha256 _ _ (by omega) hcl]; rfl
      · rcases bind_ok_elim hr0 with ⟨_, _, hr0⟩; have := tsBytesSlice_len hr0; omega
    · simp only [h16, ↓reduceIte]
      refine ⟨bind_congr_id fun cat hcat => ?_, fun r hr0 => ?_⟩
      · have hcl : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp; omega
        rw [verified_hmacSha512 _ _ (by omega) hcl]; rfl
      · rcases bind_ok_elim hr0 with ⟨_, _, hr0⟩; have := tsBytesSlice_len hr0; omega
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨bind_congr_id fun cat hcat => ?_, fun r hr0 => ?_⟩
    · have hcl : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp; omega
      rw [verified_shake256 _ _ hcl (by omega)]; rfl
    · rcases bind_ok_elim hr0 with ⟨_, _, hr0⟩
      cases hr0; rw [specPrimitives]; dsimp only; rw [shake256_len]; omega

private theorem mgf1Sha256_congr (seed : Bytes) (outLen : Nat) (hs : seed.length ≤ 2 ^ 46) :
    mgf1Sha256 verifiedPrimitives seed outLen = mgf1Sha256 specPrimitives seed outLen := by
  unfold mgf1Sha256
  refine bind_congr_id fun x _ => bind_congr_id fun blocks _ => bind_congr_ok ?_ fun _ _ => rfl
  refine (tsMapRange_congr blocks _ _ (fun _ => True) fun c _ => ?_).1
  refine ⟨bind_congr_id fun c4 hc4 => bind_congr_id fun cat hcat => ?_, fun _ _ => trivial⟩
  have hcl : cat.length ≤ 2 ^ 49 := by rw [tsBytesConcat_len hcat]; have := toByte_len hc4; simp; omega
  rw [verified_sha256 _ hcl]; rfl

private theorem mgf1Sha512_congr (seed : Bytes) (outLen : Nat) (hs : seed.length ≤ 2 ^ 46) :
    mgf1Sha512 verifiedPrimitives seed outLen = mgf1Sha512 specPrimitives seed outLen := by
  unfold mgf1Sha512
  refine bind_congr_id fun x _ => bind_congr_id fun blocks _ => bind_congr_ok ?_ fun _ _ => rfl
  refine (tsMapRange_congr blocks _ _ (fun _ => True) fun c _ => ?_).1
  refine ⟨bind_congr_id fun c4 hc4 => bind_congr_id fun cat hcat => ?_, fun _ _ => trivial⟩
  have hcl : cat.length ≤ 2 ^ 49 := by rw [tsBytesConcat_len hcat]; have := toByte_len hc4; simp; omega
  rw [verified_sha512 _ hcl]; rfl

theorem hashHmsg_congr (p : Parameters) (hm_le : p.m ≤ 72) (r pkSeed pkRoot msg : Bytes)
    (hr : r.length ≤ 2 ^ 40) (hpks : pkSeed.length ≤ 2 ^ 40) (hpkr : pkRoot.length ≤ 2 ^ 40)
    (hm : msg.length ≤ 2 ^ 47) :
    hashHmsg verifiedPrimitives p r pkSeed pkRoot msg = hashHmsg specPrimitives p r pkSeed pkRoot msg := by
  unfold hashHmsg; cases hfam : p.family
  · simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
    by_cases h16 : p.n = 16
    · simp only [h16, ↓reduceIte]
      refine bind_congr_id fun cat1 hcat1 => ?_
      have hc1 : cat1.length ≤ 2 ^ 49 := by rw [tsBytesConcat_len hcat1]; simp; omega
      rw [verified_sha256 _ hc1]
      refine bind_congr_id fun seed hseed => ?_
      have hsl : seed.length ≤ 2 ^ 46 := by
        rw [tsBytesConcat_len hseed]; simp [Proofs.Hashes.sha256_length]; omega
      exact mgf1Sha256_congr seed p.m hsl
    · simp only [h16, ↓reduceIte]
      refine bind_congr_id fun cat1 hcat1 => ?_
      have hc1 : cat1.length ≤ 2 ^ 49 := by rw [tsBytesConcat_len hcat1]; simp; omega
      rw [verified_sha512 _ hc1]
      refine bind_congr_id fun seed hseed => ?_
      have hsl : seed.length ≤ 2 ^ 46 := by
        rw [tsBytesConcat_len hseed]; simp [Proofs.Hashes.sha512_length]; omega
      exact mgf1Sha512_congr seed p.m hsl
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine bind_congr_id fun cat hcat => ?_
    have hcl : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp; omega
    rw [verified_shake256 _ _ hcl (by omega)]; rfl

/-! ## WOTS+, XMSS, FORS, Hypertree, and SLH-DSA congruence -/

theorem chain_congr (p : Parameters) (hn : p.n ≤ 32) (x : Bytes) (start steps : Nat)
    (pkSeed : Bytes) (a : Adrs) (hx : x.length ≤ 32) (hpk : pkSeed.length ≤ 2 ^ 40) :
    chain verifiedPrimitives p x start steps pkSeed a = chain specPrimitives p x start steps pkSeed a ∧
    ∀ r, chain specPrimitives p x start steps pkSeed a = .ok r → r.length ≤ 32 := by
  unfold chain; dsimp only
  exact tsForRange_congr steps x _ _ (fun tmp => tmp.length ≤ 32) hx fun j tmp _ htmp =>
    ⟨bind_congr_id fun s _ => bind_congr_id fun a' _ =>
       bind_congr_ok (hashF_congr p hn pkSeed a' tmp hpk (by omega)).1 fun _ _ => rfl,
     fun r hr => by
       rcases bind_ok_elim hr with ⟨_, _, hr⟩
       rcases bind_ok_elim hr with ⟨a', _, hr⟩
       rw [bind_pure_tsm] at hr
       exact (hashF_congr p hn pkSeed a' tmp hpk (by omega)).2 r hr⟩

theorem wotsPkGen_congr (p : Parameters) (hn : p.n ≤ 32) (hlen : p.len ≤ 67)
    (skSeed pkSeed : Bytes) (a : Adrs) (hsk : skSeed.length ≤ 2 ^ 40) (hpk : pkSeed.length ≤ 2 ^ 40) :
    wotsPkGen verifiedPrimitives p skSeed pkSeed a = wotsPkGen specPrimitives p skSeed pkSeed a ∧
    ∀ r, wotsPkGen specPrimitives p skSeed pkSeed a = .ok r → r.length ≤ 32 := by
  unfold wotsPkGen; dsimp only
  have hmap : ∀ skBase, tsMapRange p.len (fun i => do
      let __r2 ← withWord2 skBase i; let __r3 ← hashPRF verifiedPrimitives p pkSeed skSeed __r2
      let __t4 ← tsSub p.w 1; let __r5 ← withWord2 a i; chain verifiedPrimitives p __r3 0 __t4 pkSeed __r5) =
    tsMapRange p.len (fun i => do
      let __r2 ← withWord2 skBase i; let __r3 ← hashPRF specPrimitives p pkSeed skSeed __r2
      let __t4 ← tsSub p.w 1; let __r5 ← withWord2 a i; chain specPrimitives p __r3 0 __t4 pkSeed __r5) ∧
    ∀ cs, tsMapRange p.len (fun i => do
      let __r2 ← withWord2 skBase i; let __r3 ← hashPRF specPrimitives p pkSeed skSeed __r2
      let __t4 ← tsSub p.w 1; let __r5 ← withWord2 a i; chain specPrimitives p __r3 0 __t4 pkSeed __r5) = .ok cs →
      cs.length = p.len ∧ ∀ c ∈ cs, c.length ≤ 32 := fun skBase =>
    tsMapRange_congr p.len _ _ (fun c => c.length ≤ 32) fun i _ =>
      ⟨bind_congr_id fun skA _ =>
        bind_congr_ok (hashPRF_congr p hn pkSeed skSeed skA hpk hsk).1 fun sk hsk' =>
        bind_congr_id fun steps _ => bind_congr_id fun a2 _ =>
          (chain_congr p hn sk 0 steps pkSeed a2 ((hashPRF_congr p hn pkSeed skSeed skA hpk hsk).2 sk hsk') hpk).1,
       fun r hr => by
         rcases bind_ok_elim hr with ⟨skA, _, hr⟩
         rcases bind_ok_elim hr with ⟨sk, hsk', hr⟩
         rcases bind_ok_elim hr with ⟨steps, _, hr⟩
         rcases bind_ok_elim hr with ⟨a2, _, hr⟩
         exact (chain_congr p hn sk 0 steps pkSeed a2 ((hashPRF_congr p hn pkSeed skSeed skA hpk hsk).2 sk hsk') hpk).2 r hr⟩
  refine ⟨bind_congr_id fun skBase _ =>
    bind_congr_ok (hmap skBase).1 fun cs hcs =>
    bind_congr_id fun pkA _ => bind_congr_id fun cat hcat => ?_, fun r hr => ?_⟩
  · have ⟨hl, hel⟩ := (hmap skBase).2 cs hcs
    have hfl := list_flatten_len_le hl hel
    exact (hashT_congr p hn pkSeed pkA cat hpk (by rw [tsBytesConcat_len hcat]; omega)).1
  · rcases bind_ok_elim hr with ⟨skBase, _, hr⟩
    rcases bind_ok_elim hr with ⟨cs, hcs, hr⟩
    rcases bind_ok_elim hr with ⟨pkA, _, hr⟩
    rcases bind_ok_elim hr with ⟨cat, hcat, hr⟩
    have ⟨hl, hel⟩ := (hmap skBase).2 cs hcs
    have hfl := list_flatten_len_le hl hel
    exact (hashT_congr p hn pkSeed pkA cat hpk (by rw [tsBytesConcat_len hcat]; omega)).2 r hr

theorem wotsSign_congr (p : Parameters) (hn : p.n ≤ 32) (msg skSeed pkSeed : Bytes) (a : Adrs)
    (hsk : skSeed.length ≤ 2 ^ 40) (hpk : pkSeed.length ≤ 2 ^ 40) :
    wotsSign verifiedPrimitives p msg skSeed pkSeed a = wotsSign specPrimitives p msg skSeed pkSeed a := by
  unfold wotsSign; dsimp only
  refine bind_congr_id fun digits _ => bind_congr_id fun skBase _ => bind_congr_ok ?_ fun _ _ => rfl
  refine (tsMapRange_congr p.len _ _ (fun _ => True) fun i _ => ⟨?_, fun _ _ => trivial⟩).1
  refine bind_congr_id fun skA _ =>
    bind_congr_ok (hashPRF_congr p hn pkSeed skSeed skA hpk hsk).1 fun sk hsk' =>
    bind_congr_id fun d _ => bind_congr_id fun a2 _ =>
      (chain_congr p hn sk 0 d pkSeed a2 ((hashPRF_congr p hn pkSeed skSeed skA hpk hsk).2 sk hsk') hpk).1

theorem wotsPkFromSig_congr (p : Parameters) (hn : p.n ≤ 32) (hlen : p.len ≤ 67)
    (sig msg pkSeed : Bytes) (a : Adrs) (hpk : pkSeed.length ≤ 2 ^ 40) :
    wotsPkFromSig verifiedPrimitives p sig msg pkSeed a = wotsPkFromSig specPrimitives p sig msg pkSeed a ∧
    ∀ r, wotsPkFromSig specPrimitives p sig msg pkSeed a = .ok r → r.length ≤ 32 := by
  unfold wotsPkFromSig; dsimp only
  have hmap : ∀ digits, tsMapRange p.len (fun i => do
      let d ← tsArrGet digits i; let blk ← block p sig i; let t4 ← tsSub p.w 1
      let t5 ← tsSub t4 d; let a2 ← withWord2 a i; chain verifiedPrimitives p blk d t5 pkSeed a2) =
    tsMapRange p.len (fun i => do
      let d ← tsArrGet digits i; let blk ← block p sig i; let t4 ← tsSub p.w 1
      let t5 ← tsSub t4 d; let a2 ← withWord2 a i; chain specPrimitives p blk d t5 pkSeed a2) ∧
    ∀ cs, tsMapRange p.len (fun i => do
      let d ← tsArrGet digits i; let blk ← block p sig i; let t4 ← tsSub p.w 1
      let t5 ← tsSub t4 d; let a2 ← withWord2 a i; chain specPrimitives p blk d t5 pkSeed a2) = .ok cs →
      cs.length = p.len ∧ ∀ c ∈ cs, c.length ≤ 32 := fun digits =>
    tsMapRange_congr p.len _ _ (fun c => c.length ≤ 32) fun i _ =>
      ⟨bind_congr_id fun d _ => bind_congr_id fun blk hblk => bind_congr_id fun t4 _ =>
        bind_congr_id fun t5 _ => bind_congr_id fun a2 _ =>
          (chain_congr p hn blk d t5 pkSeed a2 (by have := block_len hblk; omega) hpk).1,
       fun r hr => by
         rcases bind_ok_elim hr with ⟨d, _, hr⟩
         rcases bind_ok_elim hr with ⟨blk, hblk, hr⟩
         rcases bind_ok_elim hr with ⟨t4, _, hr⟩
         rcases bind_ok_elim hr with ⟨t5, _, hr⟩
         rcases bind_ok_elim hr with ⟨a2, _, hr⟩
         exact (chain_congr p hn blk d t5 pkSeed a2 (by have := block_len hblk; omega) hpk).2 r hr⟩
  refine ⟨bind_congr_id fun digits _ =>
    bind_congr_ok (hmap digits).1 fun cs hcs =>
    bind_congr_id fun pkA _ => bind_congr_id fun cat hcat => ?_, fun r hr => ?_⟩
  · have ⟨hl, hel⟩ := (hmap digits).2 cs hcs
    have hfl := list_flatten_len_le hl hel
    exact (hashT_congr p hn pkSeed pkA cat hpk (by rw [tsBytesConcat_len hcat]; omega)).1
  · rcases bind_ok_elim hr with ⟨digits, _, hr⟩
    rcases bind_ok_elim hr with ⟨cs, hcs, hr⟩
    rcases bind_ok_elim hr with ⟨pkA, _, hr⟩
    rcases bind_ok_elim hr with ⟨cat, hcat, hr⟩
    have ⟨hl, hel⟩ := (hmap digits).2 cs hcs
    have hfl := list_flatten_len_le hl hel
    exact (hashT_congr p hn pkSeed pkA cat hpk (by rw [tsBytesConcat_len hcat]; omega)).2 r hr

theorem xmssNode_congr (p : Parameters) (hn : p.n ≤ 32) (hlen : p.len ≤ 67)
    (skSeed : Bytes) (index height : Nat) (pkSeed : Bytes) (a : Adrs)
    (hsk : skSeed.length ≤ 2 ^ 40) (hpk : pkSeed.length ≤ 2 ^ 40) :
    xmssNode verifiedPrimitives p skSeed index height pkSeed a =
      xmssNode specPrimitives p skSeed index height pkSeed a ∧
    ∀ r, xmssNode specPrimitives p skSeed index height pkSeed a = .ok r → r.length ≤ 32 := by
  induction height generalizing index with
  | zero =>
    unfold xmssNode; simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨bind_congr_id fun a1 _ => bind_congr_id fun a2 _ => (wotsPkGen_congr p hn hlen skSeed pkSeed a2 hsk hpk).1,
      fun r hr => by
        rcases bind_ok_elim hr with ⟨a1, _, hr⟩; rcases bind_ok_elim hr with ⟨a2, _, hr⟩
        exact (wotsPkGen_congr p hn hlen skSeed pkSeed a2 hsk hpk).2 r hr⟩
  | succ h ih =>
    rw [xmssNode, xmssNode]
    simp only [show (h + 1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    cases hsub : tsSub (h + 1) 1 with
    | error e => exact ⟨rfl, fun _ hr => by cases hr⟩
    | ok hPrev =>
      have hpeq : hPrev = h := by unfold tsSub at hsub; split at hsub <;> cases hsub; omega
      subst hpeq
      refine ⟨bind_congr_id fun lidx _ => bind_congr_ok (ih lidx).1 fun lnode hln =>
        bind_congr_id fun r0 _ => bind_congr_id fun ridx _ => bind_congr_ok (ih ridx).1 fun rnode hrn =>
        bind_congr_id fun ta1 _ => bind_congr_id fun ta2 _ => bind_congr_id fun ta3 _ =>
        bind_congr_id fun cat hcat => ?_, fun r hr => ?_⟩
      · have hll := (ih lidx).2 lnode hln; have hrl := (ih ridx).2 rnode hrn
        exact (hashH_congr p hn pkSeed ta3 cat hpk (by rw [tsBytesConcat_len hcat]; simp; omega)).1
      · rcases bind_ok_elim hr with ⟨lidx, _, hr⟩
        rcases bind_ok_elim hr with ⟨lnode, hln, hr⟩
        rcases bind_ok_elim hr with ⟨r0, _, hr⟩
        rcases bind_ok_elim hr with ⟨ridx, _, hr⟩
        rcases bind_ok_elim hr with ⟨rnode, hrn, hr⟩
        rcases bind_ok_elim hr with ⟨ta1, _, hr⟩
        rcases bind_ok_elim hr with ⟨ta2, _, hr⟩
        rcases bind_ok_elim hr with ⟨ta3, _, hr⟩
        rcases bind_ok_elim hr with ⟨cat, hcat, hr⟩
        have hll := (ih lidx).2 lnode hln; have hrl := (ih ridx).2 rnode hrn
        exact (hashH_congr p hn pkSeed ta3 cat hpk (by rw [tsBytesConcat_len hcat]; simp; omega)).2 r hr

theorem climb_congr (p : Parameters) (hn : p.n ≤ 32) (startNode : Bytes)
    (idx startTreeIdx : Nat) (auth : Bytes) (height : Nat) (pkSeed : Bytes) (a : Adrs)
    (hsn : startNode.length ≤ 32) (hpk : pkSeed.length ≤ 2 ^ 40) :
    climb verifiedPrimitives p startNode idx startTreeIdx auth height pkSeed a =
      climb specPrimitives p startNode idx startTreeIdx auth height pkSeed a ∧
    ∀ r, climb specPrimitives p startNode idx startTreeIdx auth height pkSeed a = .ok r → r.length ≤ 32 := by
  unfold climb; dsimp only
  have hloop := tsForRange_congr height (startTreeIdx, startNode)
    (fun (ti, node) j => do
      let sibling ← block p auth j; let __t2 ← tsUshr32 idx j; let __t3 ← tsBitAnd32 __t2 1
      let (ti, node) ← if (__t3 == 0) then do
        let ti ← tsDivFloor ti 2; let __t5 ← tsAdd j 1; let __r6 ← withWord2 a __t5
        let stepAdrs ← withWord3 __r6 ti; let __r8 ← tsBytesConcat [node, sibling]
        let node ← hashH verifiedPrimitives p pkSeed stepAdrs __r8; pure (ti, node)
      else do
        let __t10 ← tsSub ti 1; let ti ← tsDivFloor __t10 2; let __t12 ← tsAdd j 1
        let __r13 ← withWord2 a __t12; let stepAdrs ← withWord3 __r13 ti
        let __r15 ← tsBytesConcat [sibling, node]
        let node ← hashH verifiedPrimitives p pkSeed stepAdrs __r15; pure (ti, node)
      pure (ti, node))
    (fun (ti, node) j => do
      let sibling ← block p auth j; let __t2 ← tsUshr32 idx j; let __t3 ← tsBitAnd32 __t2 1
      let (ti, node) ← if (__t3 == 0) then do
        let ti ← tsDivFloor ti 2; let __t5 ← tsAdd j 1; let __r6 ← withWord2 a __t5
        let stepAdrs ← withWord3 __r6 ti; let __r8 ← tsBytesConcat [node, sibling]
        let node ← hashH specPrimitives p pkSeed stepAdrs __r8; pure (ti, node)
      else do
        let __t10 ← tsSub ti 1; let ti ← tsDivFloor __t10 2; let __t12 ← tsAdd j 1
        let __r13 ← withWord2 a __t12; let stepAdrs ← withWord3 __r13 ti
        let __r15 ← tsBytesConcat [sibling, node]
        let node ← hashH specPrimitives p pkSeed stepAdrs __r15; pure (ti, node)
      pure (ti, node))
    (fun s => s.2.length ≤ 32) hsn fun j st _ hst => by
      rcases st with ⟨ti, node⟩; dsimp only at hst ⊢
      refine ⟨bind_congr_id fun sib hsib => bind_congr_id fun u _ => bind_congr_id fun bit _ => ?_, fun st' hst' => ?_⟩
      · have hsibl : sib.length = p.n := block_len hsib
        by_cases h0 : (bit == 0) = true
        · simp only [h0, ↓reduceIte]
          exact bind_congr_id fun _ _ => bind_congr_id fun _ _ => bind_congr_id fun _ _ =>
            bind_congr_id fun sa _ => bind_congr_id fun cat hcat =>
            bind_congr_ok (hashH_congr p hn pkSeed sa cat hpk (by rw [tsBytesConcat_len hcat]; simp; omega)).1 fun _ _ => rfl
        · simp only [h0]
          exact bind_congr_id fun _ _ => bind_congr_id fun _ _ => bind_congr_id fun _ _ =>
            bind_congr_id fun _ _ => bind_congr_id fun sa _ => bind_congr_id fun cat hcat =>
            bind_congr_ok (hashH_congr p hn pkSeed sa cat hpk (by rw [tsBytesConcat_len hcat]; simp; omega)).1 fun _ _ => rfl
      · rcases bind_ok_elim hst' with ⟨sib, hsib, hst'⟩
        have hsibl : sib.length = p.n := block_len hsib
        rcases bind_ok_elim hst' with ⟨_, _, hst'⟩
        rcases bind_ok_elim hst' with ⟨bit, _, hst0⟩
        by_cases h0 : (bit == 0) = true
        · simp only [h0, ↓reduceIte] at hst0
          rcases bind_ok_elim hst0 with ⟨_, _, hst0⟩; rcases bind_ok_elim hst0 with ⟨_, _, hst0⟩
          rcases bind_ok_elim hst0 with ⟨_, _, hst0⟩; rcases bind_ok_elim hst0 with ⟨sa, _, hst0⟩
          rcases bind_ok_elim hst0 with ⟨cat, hcat, hst0⟩; rcases bind_ok_elim hst0 with ⟨n', hn', hst0⟩
          rcases bind_ok_elim hst0 with ⟨st0, hok1, hok2⟩
          cases hok1; cases hok2
          exact (hashH_congr p hn pkSeed sa cat hpk (by rw [tsBytesConcat_len hcat]; simp; omega)).2 n' hn'
        · simp only [h0] at hst0
          rcases bind_ok_elim hst0 with ⟨_, _, hst0⟩; rcases bind_ok_elim hst0 with ⟨_, _, hst0⟩
          rcases bind_ok_elim hst0 with ⟨_, _, hst0⟩; rcases bind_ok_elim hst0 with ⟨_, _, hst0⟩
          rcases bind_ok_elim hst0 with ⟨sa, _, hst0⟩; rcases bind_ok_elim hst0 with ⟨cat, hcat, hst0⟩
          rcases bind_ok_elim hst0 with ⟨n', hn', hst0⟩
          rcases bind_ok_elim hst0 with ⟨st0, hok1, hok2⟩
          cases hok1; cases hok2
          exact (hashH_congr p hn pkSeed sa cat hpk (by rw [tsBytesConcat_len hcat]; simp; omega)).2 n' hn'
  refine ⟨bind_congr_ok hloop.1 fun _ _ => rfl, fun r hr => ?_⟩
  rcases bind_ok_elim hr with ⟨st, hst, hok⟩; cases hok; exact hloop.2 st hst

theorem xmssSign_congr (p : Parameters) (hn : p.n ≤ 32) (hlen : p.len ≤ 67)
    (msg skSeed : Bytes) (idx : Nat) (pkSeed : Bytes) (a : Adrs)
    (hsk : skSeed.length ≤ 2 ^ 40) (hpk : pkSeed.length ≤ 2 ^ 40) :
    xmssSign verifiedPrimitives p msg skSeed idx pkSeed a =
      xmssSign specPrimitives p msg skSeed idx pkSeed a := by
  unfold xmssSign; dsimp only
  refine bind_congr_ok (tsMapRange_congr p.hp _ _ (fun _ => True) fun j _ =>
    ⟨bind_congr_id fun _ _ => bind_congr_id fun sib _ => (xmssNode_congr p hn hlen skSeed sib j pkSeed a hsk hpk).1,
     fun _ _ => trivial⟩).1 fun _ _ => ?_
  refine bind_congr_id fun _ _ => bind_congr_id fun a2 _ =>
    bind_congr_ok (wotsSign_congr p hn msg skSeed pkSeed a2 hsk hpk) fun _ _ => rfl

theorem xmssPkFromSig_congr (p : Parameters) (hn : p.n ≤ 32) (hlen : p.len ≤ 67)
    (idx : Nat) (sig msg pkSeed : Bytes) (a : Adrs) (hpk : pkSeed.length ≤ 2 ^ 40) :
    xmssPkFromSig verifiedPrimitives p idx sig msg pkSeed a =
      xmssPkFromSig specPrimitives p idx sig msg pkSeed a ∧
    ∀ r, xmssPkFromSig specPrimitives p idx sig msg pkSeed a = .ok r → r.length ≤ 32 := by
  unfold xmssPkFromSig; dsimp only
  refine ⟨bind_congr_id fun _ _ => bind_congr_id fun wsig _ => bind_congr_id fun _ _ =>
    bind_congr_id fun _ _ => bind_congr_id fun auth _ => bind_congr_id fun _ _ =>
    bind_congr_id fun a2 _ =>
    bind_congr_ok (wotsPkFromSig_congr p hn hlen wsig msg pkSeed a2 hpk).1 fun node hnode =>
    bind_congr_id fun ta _ =>
      (climb_congr p hn node idx idx auth p.hp pkSeed ta ((wotsPkFromSig_congr p hn hlen wsig msg pkSeed a2 hpk).2 node hnode) hpk).1,
    fun r hr => by
      rcases bind_ok_elim hr with ⟨_, _, hr⟩; rcases bind_ok_elim hr with ⟨wsig, _, hr⟩
      rcases bind_ok_elim hr with ⟨_, _, hr⟩; rcases bind_ok_elim hr with ⟨_, _, hr⟩
      rcases bind_ok_elim hr with ⟨auth, _, hr⟩; rcases bind_ok_elim hr with ⟨_, _, hr⟩
      rcases bind_ok_elim hr with ⟨a2, _, hr⟩; rcases bind_ok_elim hr with ⟨node, hnode, hr⟩
      rcases bind_ok_elim hr with ⟨ta, _, hr⟩
      exact (climb_congr p hn node idx idx auth p.hp pkSeed ta ((wotsPkFromSig_congr p hn hlen wsig msg pkSeed a2 hpk).2 node hnode) hpk).2 r hr⟩

theorem forsSkGen_congr (p : Parameters) (hn : p.n ≤ 32) (skSeed pkSeed : Bytes) (a : Adrs) (idx : Nat)
    (hsk : skSeed.length ≤ 2 ^ 40) (hpk : pkSeed.length ≤ 2 ^ 40) :
    forsSkGen verifiedPrimitives p skSeed pkSeed a idx = forsSkGen specPrimitives p skSeed pkSeed a idx ∧
    ∀ r, forsSkGen specPrimitives p skSeed pkSeed a idx = .ok r → r.length ≤ 32 := by
  unfold forsSkGen; dsimp only
  refine ⟨bind_congr_id fun _ _ => bind_congr_id fun _ _ => bind_congr_id fun a3 _ =>
    (hashPRF_congr p hn pkSeed skSeed a3 hpk hsk).1, fun r hr => by
      rcases bind_ok_elim hr with ⟨_, _, hr⟩; rcases bind_ok_elim hr with ⟨_, _, hr⟩
      rcases bind_ok_elim hr with ⟨a3, _, hr⟩
      exact (hashPRF_congr p hn pkSeed skSeed a3 hpk hsk).2 r hr⟩

theorem forsNode_congr (p : Parameters) (hn : p.n ≤ 32) (skSeed : Bytes) (index height : Nat)
    (pkSeed : Bytes) (a : Adrs) (hsk : skSeed.length ≤ 2 ^ 40) (hpk : pkSeed.length ≤ 2 ^ 40) :
    forsNode verifiedPrimitives p skSeed index height pkSeed a =
      forsNode specPrimitives p skSeed index height pkSeed a ∧
    ∀ r, forsNode specPrimitives p skSeed index height pkSeed a = .ok r → r.length ≤ 32 := by
  induction height generalizing index with
  | zero =>
    unfold forsNode; simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨bind_congr_ok (forsSkGen_congr p hn skSeed pkSeed a index hsk hpk).1 fun sk hsk' =>
      bind_congr_id fun _ _ => bind_congr_id fun a2 _ =>
        (hashF_congr p hn pkSeed a2 sk hpk (by have := (forsSkGen_congr p hn skSeed pkSeed a index hsk hpk).2 sk hsk'; omega)).1,
      fun r hr => by
        rcases bind_ok_elim hr with ⟨sk, hsk', hr⟩; rcases bind_ok_elim hr with ⟨_, _, hr⟩
        rcases bind_ok_elim hr with ⟨a2, _, hr⟩
        exact (hashF_congr p hn pkSeed a2 sk hpk (by have := (forsSkGen_congr p hn skSeed pkSeed a index hsk hpk).2 sk hsk'; omega)).2 r hr⟩
  | succ h ih =>
    rw [forsNode, forsNode]
    simp only [show (h + 1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    cases hsub : tsSub (h + 1) 1 with
    | error e => exact ⟨rfl, fun _ hr => by cases hr⟩
    | ok hPrev =>
      have hpeq : hPrev = h := by unfold tsSub at hsub; split at hsub <;> cases hsub; omega
      subst hpeq
      refine ⟨bind_congr_id fun lidx _ => bind_congr_ok (ih lidx).1 fun lnode hln =>
        bind_congr_id fun _ _ => bind_congr_id fun ridx _ => bind_congr_ok (ih ridx).1 fun rnode hrn =>
        bind_congr_id fun _ _ => bind_congr_id fun a2 _ => bind_congr_id fun cat hcat => ?_, fun r hr => ?_⟩
      · have hll := (ih lidx).2 lnode hln; have hrl := (ih ridx).2 rnode hrn
        exact (hashH_congr p hn pkSeed a2 cat hpk (by rw [tsBytesConcat_len hcat]; simp; omega)).1
      · rcases bind_ok_elim hr with ⟨lidx, _, hr⟩; rcases bind_ok_elim hr with ⟨lnode, hln, hr⟩
        rcases bind_ok_elim hr with ⟨_, _, hr⟩; rcases bind_ok_elim hr with ⟨ridx, _, hr⟩
        rcases bind_ok_elim hr with ⟨rnode, hrn, hr⟩; rcases bind_ok_elim hr with ⟨_, _, hr⟩
        rcases bind_ok_elim hr with ⟨a2, _, hr⟩; rcases bind_ok_elim hr with ⟨cat, hcat, hr⟩
        have hll := (ih lidx).2 lnode hln; have hrl := (ih ridx).2 rnode hrn
        exact (hashH_congr p hn pkSeed a2 cat hpk (by rw [tsBytesConcat_len hcat]; simp; omega)).2 r hr

theorem forsSign_congr (p : Parameters) (hn : p.n ≤ 32) (md skSeed pkSeed : Bytes) (a : Adrs)
    (hsk : skSeed.length ≤ 2 ^ 40) (hpk : pkSeed.length ≤ 2 ^ 40) :
    forsSign verifiedPrimitives p md skSeed pkSeed a = forsSign specPrimitives p md skSeed pkSeed a := by
  unfold forsSign; dsimp only
  refine bind_congr_id fun indices _ => bind_congr_ok ?_ fun _ _ => rfl
  exact (tsMapRange_congr p.k _ _ (fun (_ : Bytes) => True) fun i _ =>
    ⟨bind_congr_id fun idx _ => bind_congr_id fun _ _ => bind_congr_id fun gidx _ =>
      bind_congr_ok (forsSkGen_congr p hn skSeed pkSeed a gidx hsk hpk).1 fun _ _ =>
      bind_congr_ok (tsMapRange_congr p.a _ _ (fun (_ : Bytes) => True) fun j _ =>
        ⟨bind_congr_id fun _ _ => bind_congr_id fun _ _ => bind_congr_id fun _ _ =>
          bind_congr_id fun _ _ => bind_congr_id fun u10 _ => (forsNode_congr p hn skSeed u10 j pkSeed a hsk hpk).1,
         fun _ _ => trivial⟩).1 fun _ _ => rfl,
     fun _ _ => trivial⟩).1

theorem forsPkFromSig_congr (p : Parameters) (hn : p.n ≤ 32) (hk : p.k ≤ 35)
    (sig md pkSeed : Bytes) (a : Adrs) (hpk : pkSeed.length ≤ 2 ^ 40) :
    forsPkFromSig verifiedPrimitives p sig md pkSeed a = forsPkFromSig specPrimitives p sig md pkSeed a ∧
    ∀ r, forsPkFromSig specPrimitives p sig md pkSeed a = .ok r → r.length ≤ 32 := by
  unfold forsPkFromSig; dsimp only
  have hmap : ∀ indices,
      tsMapRange p.k (fun i => do
        let idx ← tsArrGet indices i; let t3 ← tsAdd p.a 1; let t4 ← tsMul i t3
        let sk ← block p sig t4; let t6 ← tsShl32 i p.a; let leaf ← tsAdd t6 idx
        let r8 ← withWord2 a 0; let r9 ← withWord3 r8 leaf
        let node ← hashF verifiedPrimitives p pkSeed r9 sk
        let t11 ← tsAdd p.a 1; let t12 ← tsMul i t11; let t13 ← tsAdd t12 1
        let authStart ← tsMul t13 p.n; let t15 ← tsMul p.a p.n; let t16 ← tsAdd authStart t15
        let auth ← tsBytesSlice sig authStart t16; climb verifiedPrimitives p node idx leaf auth p.a pkSeed a) =
      tsMapRange p.k (fun i => do
        let idx ← tsArrGet indices i; let t3 ← tsAdd p.a 1; let t4 ← tsMul i t3
        let sk ← block p sig t4; let t6 ← tsShl32 i p.a; let leaf ← tsAdd t6 idx
        let r8 ← withWord2 a 0; let r9 ← withWord3 r8 leaf
        let node ← hashF specPrimitives p pkSeed r9 sk
        let t11 ← tsAdd p.a 1; let t12 ← tsMul i t11; let t13 ← tsAdd t12 1
        let authStart ← tsMul t13 p.n; let t15 ← tsMul p.a p.n; let t16 ← tsAdd authStart t15
        let auth ← tsBytesSlice sig authStart t16; climb specPrimitives p node idx leaf auth p.a pkSeed a) ∧
      ∀ rs, tsMapRange p.k (fun i => do
        let idx ← tsArrGet indices i; let t3 ← tsAdd p.a 1; let t4 ← tsMul i t3
        let sk ← block p sig t4; let t6 ← tsShl32 i p.a; let leaf ← tsAdd t6 idx
        let r8 ← withWord2 a 0; let r9 ← withWord3 r8 leaf
        let node ← hashF specPrimitives p pkSeed r9 sk
        let t11 ← tsAdd p.a 1; let t12 ← tsMul i t11; let t13 ← tsAdd t12 1
        let authStart ← tsMul t13 p.n; let t15 ← tsMul p.a p.n; let t16 ← tsAdd authStart t15
        let auth ← tsBytesSlice sig authStart t16; climb specPrimitives p node idx leaf auth p.a pkSeed a) = .ok rs →
        rs.length = p.k ∧ ∀ r ∈ rs, r.length ≤ 32 := fun indices =>
    tsMapRange_congr p.k _ _ (fun (r : Bytes) => r.length ≤ 32) fun i _ =>
      ⟨bind_congr_id fun idx _ => bind_congr_id fun _ _ => bind_congr_id fun _ _ =>
        bind_congr_id fun sk hsk => bind_congr_id fun _ _ => bind_congr_id fun leaf _ =>
        bind_congr_id fun _ _ => bind_congr_id fun r9 _ => by
          have hskl : sk.length ≤ 32 := by have := block_len hsk; omega
          exact bind_congr_ok (hashF_congr p hn pkSeed r9 sk hpk (by omega)).1 fun node hnode =>
            bind_congr_id fun _ _ => bind_congr_id fun _ _ => bind_congr_id fun _ _ =>
            bind_congr_id fun _ _ => bind_congr_id fun _ _ => bind_congr_id fun _ _ =>
            bind_congr_id fun auth _ =>
              (climb_congr p hn node idx leaf auth p.a pkSeed a ((hashF_congr p hn pkSeed r9 sk hpk (by omega)).2 node hnode) hpk).1,
       fun r hr => by
         rcases bind_ok_elim hr with ⟨idx, _, hr⟩; rcases bind_ok_elim hr with ⟨_, _, hr⟩
         rcases bind_ok_elim hr with ⟨_, _, hr⟩; rcases bind_ok_elim hr with ⟨sk, hsk, hr⟩
         rcases bind_ok_elim hr with ⟨_, _, hr⟩; rcases bind_ok_elim hr with ⟨leaf, _, hr⟩
         rcases bind_ok_elim hr with ⟨_, _, hr⟩; rcases bind_ok_elim hr with ⟨r9, _, hr⟩
         rcases bind_ok_elim hr with ⟨node, hnode, hr⟩; rcases bind_ok_elim hr with ⟨_, _, hr⟩
         rcases bind_ok_elim hr with ⟨_, _, hr⟩; rcases bind_ok_elim hr with ⟨_, _, hr⟩
         rcases bind_ok_elim hr with ⟨_, _, hr⟩; rcases bind_ok_elim hr with ⟨_, _, hr⟩
         rcases bind_ok_elim hr with ⟨_, _, hr⟩; rcases bind_ok_elim hr with ⟨auth, _, hr⟩
         have hskl : sk.length ≤ 32 := by have := block_len hsk; omega
         exact (climb_congr p hn node idx leaf auth p.a pkSeed a ((hashF_congr p hn pkSeed r9 sk hpk (by omega)).2 node hnode) hpk).2 r hr⟩
  refine ⟨bind_congr_id fun indices _ => bind_congr_ok (hmap indices).1 fun rs hrs =>
    bind_congr_id fun _ _ => bind_congr_id fun a2 _ => bind_congr_id fun cat hcat => ?_, fun r hr => ?_⟩
  · have ⟨hl, hel⟩ := (hmap indices).2 rs hrs
    have hfl := list_flatten_len_le hl hel
    exact (hashT_congr p hn pkSeed a2 cat hpk (by rw [tsBytesConcat_len hcat]; omega)).1
  · rcases bind_ok_elim hr with ⟨indices, _, hr⟩; rcases bind_ok_elim hr with ⟨rs, hrs, hr⟩
    rcases bind_ok_elim hr with ⟨_, _, hr⟩; rcases bind_ok_elim hr with ⟨a2, _, hr⟩
    rcases bind_ok_elim hr with ⟨cat, hcat, hr⟩
    have ⟨hl, hel⟩ := (hmap indices).2 rs hrs
    have hfl := list_flatten_len_le hl hel
    exact (hashT_congr p hn pkSeed a2 cat hpk (by rw [tsBytesConcat_len hcat]; omega)).2 r hr

theorem htSign_congr (p : Parameters) (hn : p.n ≤ 32) (hlen : p.len ≤ 67)
    (msg skSeed pkSeed : Bytes) (idxTree idxLeaf : Nat)
    (hsk : skSeed.length ≤ 2 ^ 40) (hpk : pkSeed.length ≤ 2 ^ 40) :
    htSign verifiedPrimitives p msg skSeed pkSeed idxTree idxLeaf =
      htSign specPrimitives p msg skSeed pkSeed idxTree idxLeaf := by
  unfold htSign; dsimp only
  refine bind_congr_id fun hpBig _ => bind_congr_id fun _ _ => bind_congr_id fun leafMask _ =>
    bind_congr_ok ?_ fun _ _ => rfl
  refine (tsForRange_congr p.d (([] : List Bytes), msg, idxLeaf, idxTree) _ _ (fun _ => True) trivial fun j st _ _ => ?_).1
  rcases st with ⟨sc, root, leaf, tree⟩; dsimp only
  refine ⟨bind_congr_id fun adrs _ =>
    bind_congr_ok (xmssSign_congr p hn hlen root skSeed leaf pkSeed adrs hsk hpk) fun s _ =>
    bind_congr_id fun j1 _ => ?_, fun _ _ => trivial⟩
  by_cases hlt : j1 < p.d
  · simp only [hlt, ↓reduceIte]
    exact bind_congr_ok (xmssPkFromSig_congr p hn hlen leaf s root pkSeed adrs hpk).1 fun _ _ => rfl
  · simp only [hlt, ↓reduceIte]

theorem htVerify_congr (p : Parameters) (hn : p.n ≤ 32) (hlen : p.len ≤ 67)
    (msg sig pkSeed : Bytes) (idxTree idxLeaf : Nat) (pkRoot : Bytes)
    (hm : msg.length ≤ 32) (hpk : pkSeed.length ≤ 2 ^ 40) (hr : pkRoot.length ≤ MAX_SAFE_INT) :
    htVerify verifiedPrimitives p msg sig pkSeed idxTree idxLeaf pkRoot =
      htVerify specPrimitives p msg sig pkSeed idxTree idxLeaf pkRoot := by
  unfold htVerify; dsimp only
  refine bind_congr_id fun hpBig _ => bind_congr_id fun _ _ => bind_congr_id fun leafMask _ => ?_
  have hloop := tsForRange_congr p.d (msg, idxLeaf, idxTree)
    (fun (node, leaf, tree) j => do
      let adrs ← withLayerTree j tree; let off ← tsMul j p.xmssSignatureBytes
      let t6 ← tsAdd off p.xmssSignatureBytes; let s ← tsBytesSlice sig off t6
      let node ← xmssPkFromSig verifiedPrimitives p leaf s node pkSeed adrs
      let t9 ← tsBigBitAnd tree leafMask; let leaf ← tsNumOfBig t9
      let tree ← tsBigShr tree hpBig; pure (node, leaf, tree))
    (fun (node, leaf, tree) j => do
      let adrs ← withLayerTree j tree; let off ← tsMul j p.xmssSignatureBytes
      let t6 ← tsAdd off p.xmssSignatureBytes; let s ← tsBytesSlice sig off t6
      let node ← xmssPkFromSig specPrimitives p leaf s node pkSeed adrs
      let t9 ← tsBigBitAnd tree leafMask; let leaf ← tsNumOfBig t9
      let tree ← tsBigShr tree hpBig; pure (node, leaf, tree))
    (fun st => st.1.length ≤ 32) hm fun j st _ _ => by
      rcases st with ⟨node, leaf, tree⟩; dsimp only
      refine ⟨bind_congr_id fun adrs _ => bind_congr_id fun _ _ => bind_congr_id fun _ _ =>
        bind_congr_id fun s _ => bind_congr_ok (xmssPkFromSig_congr p hn hlen leaf s node pkSeed adrs hpk).1 fun _ _ => rfl,
        fun st' hst' => by
          rcases bind_ok_elim hst' with ⟨adrs, _, hst'⟩; rcases bind_ok_elim hst' with ⟨_, _, hst'⟩
          rcases bind_ok_elim hst' with ⟨_, _, hst'⟩; rcases bind_ok_elim hst' with ⟨s, _, hst'⟩
          rcases bind_ok_elim hst' with ⟨n', hn', hst'⟩; rcases bind_ok_elim hst' with ⟨_, _, hst'⟩
          rcases bind_ok_elim hst' with ⟨_, _, hst'⟩; rcases bind_ok_elim hst' with ⟨_, _, hok⟩
          cases hok; exact (xmssPkFromSig_congr p hn hlen leaf s node pkSeed adrs hpk).2 n' hn'⟩
  refine bind_congr_ok hloop.1 fun fin hfin => ?_
  have hfl := hloop.2 fin hfin
  rw [verified_bytesEqual fin.1 pkRoot (by unfold MAX_SAFE_INT; omega) hr]; rfl

/-! ## Top-level 5-function congruence -/

theorem keygenInternalCore_congr {p : Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (skSeed skPrf pkSeed : Bytes) (hsk : skSeed.length ≤ 2 ^ 40) (hpk : pkSeed.length ≤ 2 ^ 40) :
    keygenInternalCore verifiedPrimitives p skSeed skPrf pkSeed =
      keygenInternalCore specPrimitives p skSeed skPrf pkSeed := by
  have hn : p.n ≤ 32 := by rw [hp.n_eq]; exact valid_n_le hp.valid
  have hlen : p.len ≤ 67 := by rw [hp.len_eq]; exact valid_len_le hp.valid
  unfold keygenInternalCore; dsimp only
  exact bind_congr_id fun _ _ => bind_congr_id fun a _ =>
    bind_congr_ok (xmssNode_congr p hn hlen skSeed 0 p.hp pkSeed a hsk hpk).1 fun _ _ => rfl

theorem signInternalCore_congr {p : Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (msg sk addrnd : Bytes) (hm : msg.length ≤ 2 ^ 47) (haddr : addrnd.length ≤ 2 ^ 40) :
    signInternalCore verifiedPrimitives p msg sk addrnd =
      signInternalCore specPrimitives p msg sk addrnd := by
  have hn : p.n ≤ 32 := by rw [hp.n_eq]; exact valid_n_le hp.valid
  have hlen : p.len ≤ 67 := by rw [hp.len_eq]; exact valid_len_le hp.valid
  have hk : p.k ≤ 35 := by rw [hp.k_eq]; exact hp.valid.k_le
  have hm_le : p.m ≤ 72 := by rw [hp.m_eq]; exact valid_m_le hp.valid
  unfold signInternalCore; dsimp only
  refine bind_congr_id fun skSeed b0 => bind_congr_id fun skPrf b1 =>
    bind_congr_id fun pkSeed b2 => bind_congr_id fun pkRoot b3 => ?_
  have h0 : skSeed.length ≤ 2 ^ 40 := by have := block_len b0; omega
  have h1 : skPrf.length ≤ 2 ^ 40 := by have := block_len b1; omega
  have h2 : pkSeed.length ≤ 2 ^ 40 := by have := block_len b2; omega
  have h3 : pkRoot.length ≤ 2 ^ 40 := by have := block_len b3; omega
  refine bind_congr_ok (hashPRFmsg_congr p hn skPrf addrnd msg h1 haddr hm).1 fun r hr => ?_
  have hrl : r.length ≤ 2 ^ 40 := by have := (hashPRFmsg_congr p hn skPrf addrnd msg h1 haddr hm).2 r hr; omega
  refine bind_congr_ok (hashHmsg_congr p hm_le r pkSeed pkRoot msg hrl h2 h3 hm) fun dg _ =>
    bind_congr_id fun md _ => bind_congr_id fun idxTree _ => bind_congr_id fun idxLeaf _ =>
    bind_congr_id fun _ _ => bind_congr_id fun _ _ => bind_congr_id fun a2 _ =>
    bind_congr_ok (forsSign_congr p hn md skSeed pkSeed a2 h0 h2) fun sigFors _ =>
    bind_congr_ok (forsPkFromSig_congr p hn hk sigFors md pkSeed a2 h2).1 fun pkFors _ =>
    bind_congr_ok (htSign_congr p hn hlen pkFors skSeed pkSeed idxTree idxLeaf h0 h2) fun _ _ => rfl

theorem verifyInternalCore_congr {p : Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (msg sig pk : Bytes) (hm : msg.length ≤ 2 ^ 47) :
    verifyInternalCore verifiedPrimitives p msg sig pk =
      verifyInternalCore specPrimitives p msg sig pk := by
  have hn : p.n ≤ 32 := by rw [hp.n_eq]; exact valid_n_le hp.valid
  have hlen : p.len ≤ 67 := by rw [hp.len_eq]; exact valid_len_le hp.valid
  have hk : p.k ≤ 35 := by rw [hp.k_eq]; exact hp.valid.k_le
  have hm_le : p.m ≤ 72 := by rw [hp.m_eq]; exact valid_m_le hp.valid
  unfold verifyInternalCore; dsimp only
  refine bind_congr_id fun slen _ => ?_
  by_cases hne : (slen != p.signatureBytes) = true
  · simp [hne]
  · simp only [hne]
    refine bind_congr_id fun pkSeed b0 => bind_congr_id fun pkRoot b1 =>
      bind_congr_id fun r hr => bind_congr_id fun _ _ => bind_congr_id fun sigFors _ =>
      bind_congr_id fun _ _ => bind_congr_id fun _ _ => bind_congr_id fun sigHt _ => ?_
    have h0 : pkSeed.length ≤ 2 ^ 40 := by have := block_len b0; omega
    have h1 : pkRoot.length ≤ 2 ^ 40 := by have := block_len b1; omega
    have hrl : r.length ≤ 2 ^ 40 := by have := tsBytesSlice_len hr; omega
    refine bind_congr_ok (hashHmsg_congr p hm_le r pkSeed pkRoot msg hrl h0 h1 hm) fun dg _ =>
      bind_congr_id fun md _ => bind_congr_id fun idxTree _ => bind_congr_id fun idxLeaf _ =>
      bind_congr_id fun _ _ => bind_congr_id fun _ _ => bind_congr_id fun a2 _ =>
      bind_congr_ok (forsPkFromSig_congr p hn hk sigFors md pkSeed a2 h0).1 fun pkFors hfpk =>
        htVerify_congr p hn hlen pkFors sigHt pkSeed idxTree idxLeaf pkRoot
          ((forsPkFromSig_congr p hn hk sigFors md pkSeed a2 h0).2 pkFors hfpk) h0 (by unfold MAX_SAFE_INT; omega)

private theorem withContext_len_le {msg ctx m' : Bytes} (hcl : ctx.length ≤ 255)
    (hw : withContext msg ctx = .ok m') : m'.length ≤ msg.length + 257 := by
  unfold withContext at hw
  rcases bind_ok_elim hw with ⟨b0, hb0, hw⟩
  rcases bind_ok_elim hw with ⟨_, _, hw⟩
  rcases bind_ok_elim hw with ⟨b1, hb1, hw⟩
  have h0 := toByte_len hb0; have h1 := toByte_len hb1
  rw [tsBytesConcat_len hw]; simp [h0, h1]; omega

theorem signCore_congr {p : Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (msg ctx sk addrnd : Bytes) (hm : msg.length ≤ 2 ^ 46) (haddr : addrnd.length ≤ 2 ^ 40) :
    signCore verifiedPrimitives p msg ctx sk addrnd =
      signCore specPrimitives p msg ctx sk addrnd := by
  unfold signCore
  refine bind_congr_id fun clen hc => ?_
  have hcl : clen = ctx.length := by unfold tsBytesLen at hc; split at hc <;> cases hc; rfl
  by_cases hgt : clen > 255
  · simp [hgt]
  · simp only [hgt, ↓reduceIte]
    refine bind_congr_id fun m' hm' => ?_
    have hm'_le : m'.length ≤ 2 ^ 47 := by have := withContext_len_le (by omega) hm'; omega
    exact bind_congr_ok (signInternalCore_congr hp m' sk addrnd hm'_le haddr) fun _ _ => rfl

theorem verifyCore_congr {p : Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (msg sig ctx pk : Bytes) (hm : msg.length ≤ 2 ^ 46) :
    verifyCore verifiedPrimitives p msg sig ctx pk =
      verifyCore specPrimitives p msg sig ctx pk := by
  unfold verifyCore
  refine bind_congr_id fun clen hc => ?_
  have hcl : clen = ctx.length := by unfold tsBytesLen at hc; split at hc <;> cases hc; rfl
  by_cases hgt : clen > 255
  · simp [hgt]
  · simp only [hgt, ↓reduceIte]
    refine bind_congr_id fun m' hm' => ?_
    have hm'_le : m'.length ≤ 2 ^ 47 := by have := withContext_len_le (by omega) hm'; omega
    exact verifyInternalCore_congr hp m' sig pk hm'_le

end Proofs.VerifiedCore

