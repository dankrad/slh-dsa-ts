import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Core
import Proofs.Params
import Proofs.Bytes
import Proofs.Address

namespace Proofs.Hashes

open CoreTS
open Generated.Core
open Proofs.Params
open Proofs.Bytes
open Proofs.Address

/-! ## Output lengths of Spec hash functions -/

private theorem sha256_compress_length (st : List Spec.SHA256.Word) (b : Bytes) :
    (Spec.SHA256.compress st b).length = 8 := by
  simp [Spec.SHA256.compress]

private theorem sha256_fold_length (p : Bytes) (l : List Nat) (st : List Spec.SHA256.Word)
    (h : st.length = 8) :
    (l.foldl (fun s k => Spec.SHA256.compress s (Spec.SHA256.blockAt p k)) st).length = 8 := by
  induction l generalizing st with
  | nil => exact h
  | cons k rest ih => exact ih _ (sha256_compress_length _ _)

@[simp] theorem sha256_length (m : Bytes) : (Spec.sha256 m).length = 32 := by
  unfold Spec.sha256
  dsimp only
  have h8 : ((List.range ((Spec.SHA256.pad m).length / 64)).foldl
      (fun st k => Spec.SHA256.compress st (Spec.SHA256.blockAt (Spec.SHA256.pad m) k))
      Spec.SHA256.H0).length = 8 := sha256_fold_length _ _ _ rfl
  generalize ((List.range ((Spec.SHA256.pad m).length / 64)).foldl
      (fun st k => Spec.SHA256.compress st (Spec.SHA256.blockAt (Spec.SHA256.pad m) k))
      Spec.SHA256.H0) = st at h8 ⊢
  induction st with
  | nil => simp at h8
  | cons w ws ih =>
    have : ∀ (xs : List Spec.SHA256.Word), (xs.flatMap fun w => Spec.toByte w.toNat 4).length = 4 * xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons a t ih2 => simp [List.flatMap_cons, toByte_length, ih2]; omega
    rw [this (w :: ws), h8]

private theorem sha512_compress_length (st : List Spec.SHA512.Word) (b : Bytes) :
    (Spec.SHA512.compress st b).length = 8 := by
  simp [Spec.SHA512.compress]

private theorem sha512_fold_length (p : Bytes) (l : List Nat) (st : List Spec.SHA512.Word)
    (h : st.length = 8) :
    (l.foldl (fun s k => Spec.SHA512.compress s (Spec.SHA512.blockAt p k)) st).length = 8 := by
  induction l generalizing st with
  | nil => exact h
  | cons k rest ih => exact ih _ (sha512_compress_length _ _)

@[simp] theorem sha512_length (m : Bytes) : (Spec.sha512 m).length = 64 := by
  unfold Spec.sha512
  dsimp only
  have h8 : ((List.range ((Spec.SHA512.pad m).length / 128)).foldl
      (fun st k => Spec.SHA512.compress st (Spec.SHA512.blockAt (Spec.SHA512.pad m) k))
      Spec.SHA512.H0).length = 8 := sha512_fold_length _ _ _ rfl
  generalize ((List.range ((Spec.SHA512.pad m).length / 128)).foldl
      (fun st k => Spec.SHA512.compress st (Spec.SHA512.blockAt (Spec.SHA512.pad m) k))
      Spec.SHA512.H0) = st at h8 ⊢
  have : ∀ (xs : List Spec.SHA512.Word), (xs.flatMap fun w => Spec.toByte w.toNat 8).length = 8 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons a t ih2 => simp [List.flatMap_cons, toByte_length, ih2]; omega
  rw [this st, h8]

@[simp] theorem hmacSha256_length (k m : Bytes) : (Spec.hmacSha256 k m).length = 32 := by
  simp [Spec.hmacSha256]

@[simp] theorem hmacSha512_length (k m : Bytes) : (Spec.hmacSha512 k m).length = 64 := by
  simp [Spec.hmacSha512]

theorem toByte_zero_eq_replicate (n : Nat) : Spec.toByte 0 n = List.replicate n (0#8) := by
  simp only [Spec.toByte]
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

@[simp] theorem F_length {sp : Spec.Params} (hv : sp.Valid) (pkSeed : Bytes) (adrs : Spec.Adrs) (msg : Bytes) :
    (Spec.F sp pkSeed adrs msg).length = sp.n := by
  have hn := valid_n_le hv
  cases hf : sp.family <;> simp [Spec.F, hf, Nat.min_eq_left (by omega : sp.n ≤ 32)]

@[simp] theorem PRF_length {sp : Spec.Params} (hv : sp.Valid) (pkSeed skSeed : Bytes) (adrs : Spec.Adrs) :
    (Spec.PRF sp pkSeed skSeed adrs).length = sp.n := by
  have hn := valid_n_le hv
  cases hf : sp.family <;> simp [Spec.PRF, hf, Nat.min_eq_left (by omega : sp.n ≤ 32)]

@[simp] theorem H_length {sp : Spec.Params} (hv : sp.Valid) (pkSeed : Bytes) (adrs : Spec.Adrs) (msg : Bytes) :
    (Spec.H sp pkSeed adrs msg).length = sp.n := by
  have hn := valid_n_le hv
  cases hf : sp.family
  · simp only [Spec.H, hf]
    split <;> simp [Nat.min_eq_left (by omega : sp.n ≤ 32), Nat.min_eq_left (by omega : sp.n ≤ 64)]
  · simp [Spec.H, hf]

@[simp] theorem T_length {sp : Spec.Params} (hv : sp.Valid) (pkSeed : Bytes) (adrs : Spec.Adrs) (msg : Bytes) :
    (Spec.T sp pkSeed adrs msg).length = sp.n := by
  have hn := valid_n_le hv
  cases hf : sp.family
  · simp only [Spec.T, hf]
    split <;> simp [Nat.min_eq_left (by omega : sp.n ≤ 32), Nat.min_eq_left (by omega : sp.n ≤ 64)]
  · simp [Spec.T, hf]

@[simp] theorem PRFmsg_length {sp : Spec.Params} (hv : sp.Valid) (skPrf optRand msg : Bytes) :
    (Spec.PRFmsg sp skPrf optRand msg).length = sp.n := by
  have hn := valid_n_le hv
  cases hf : sp.family
  · simp only [Spec.PRFmsg, hf]
    split <;> simp [Nat.min_eq_left (by omega : sp.n ≤ 32), Nat.min_eq_left (by omega : sp.n ≤ 64)]
  · simp [Spec.PRFmsg, hf]

private theorem flatMap_const_length {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x ∈ l, (f x).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx]))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

@[simp] theorem mgf1_sha256_length (seed : Bytes) (l : Nat) :
    (Spec.mgf1 Spec.sha256 32 seed l).length = l := by
  simp only [Spec.mgf1, List.length_take]
  have hlen : ((List.range ((l + 32 - 1) / 32)).flatMap fun c => Spec.sha256 (seed ++ Spec.toByte c 4)).length =
      ((l + 32 - 1) / 32) * 32 := by
    rw [flatMap_const_length _ _ 32 (fun _ _ => sha256_length _), List.length_range]
  rw [hlen]
  exact Nat.min_eq_left (by omega)

@[simp] theorem mgf1_sha512_length (seed : Bytes) (l : Nat) :
    (Spec.mgf1 Spec.sha512 64 seed l).length = l := by
  simp only [Spec.mgf1, List.length_take]
  have hlen : ((List.range ((l + 64 - 1) / 64)).flatMap fun c => Spec.sha512 (seed ++ Spec.toByte c 4)).length =
      ((l + 64 - 1) / 64) * 64 := by
    rw [flatMap_const_length _ _ 64 (fun _ _ => sha512_length _), List.length_range]
  rw [hlen]
  exact Nat.min_eq_left (by omega)

@[simp] theorem Hmsg_length {sp : Spec.Params} (r pkSeed pkRoot msg : Bytes) :
    (Spec.Hmsg sp r pkSeed pkRoot msg).length = sp.m := by
  cases hf : sp.family
  · simp only [Spec.Hmsg, hf]; split <;> simp
  · simp [Spec.Hmsg, hf]

/-! ## Refinement proofs for hashF, hashPRF, hashH, hashT, hashPRFmsg, mgf1, hashHmsg -/

theorem hashF_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa) (pkSeed msg : Bytes) :
    hashF specPrimitives p pkSeed a msg = .ok (Spec.F sp pkSeed sa msg) := by
  have hn := hp.n_eq; have hn_le := valid_n_le hp.valid
  cases hfam : p.family
  · have hsp : sp.family = .sha2 := by rw [← hp.family_eq, hfam]; rfl
    simp only [hashF, hfam, beq_iff_eq, reduceCtorEq, ite_false, hn, Spec.F, hsp]
    rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
    rw [tsZeroBytes_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [encodeAdrsCompressed_correct ha, bind_ok]
    simp only [tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil, specPrimitives]
    rw [tsBytesSlice_ok (by omega) (by rw [sha256_length]; omega) (by unfold MAX_SAFE_INT; omega)]
    simp [toByte_zero_eq_replicate, List.append_assoc]
  · have hsp : sp.family = .shake := by rw [← hp.family_eq, hfam]; rfl
    simp only [hashF, hfam, beq_self_eq_true, ite_true, hn, Spec.F, hsp]
    rw [encodeAdrs_correct ha, bind_ok]
    simp [tsBytesConcat, specPrimitives, List.append_assoc]; rfl

theorem hashPRF_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa) (pkSeed skSeed : Bytes) :
    hashPRF specPrimitives p pkSeed skSeed a = .ok (Spec.PRF sp pkSeed skSeed sa) := by
  have hn := hp.n_eq; have hn_le := valid_n_le hp.valid
  cases hfam : p.family
  · have hsp : sp.family = .sha2 := by rw [← hp.family_eq, hfam]; rfl
    simp only [hashPRF, hfam, beq_iff_eq, reduceCtorEq, ite_false, hn, Spec.PRF, hsp]
    rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
    rw [tsZeroBytes_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
    rw [encodeAdrsCompressed_correct ha, bind_ok]
    simp only [tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil, specPrimitives]
    rw [tsBytesSlice_ok (by omega) (by rw [sha256_length]; omega) (by unfold MAX_SAFE_INT; omega)]
    simp [toByte_zero_eq_replicate, List.append_assoc]
  · have hsp : sp.family = .shake := by rw [← hp.family_eq, hfam]; rfl
    simp only [hashPRF, hfam, beq_self_eq_true, ite_true, hn, Spec.PRF, hsp]
    rw [encodeAdrs_correct ha, bind_ok]
    simp [tsBytesConcat, specPrimitives, List.append_assoc]; rfl

theorem hashH_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa) (pkSeed msg : Bytes) :
    hashH specPrimitives p pkSeed a msg = .ok (Spec.H sp pkSeed sa msg) := by
  have hn := hp.n_eq; have hn_le := valid_n_le hp.valid
  cases hfam : p.family
  · have hsp : sp.family = .sha2 := by rw [← hp.family_eq, hfam]; rfl
    simp only [hashH, hfam, beq_iff_eq, reduceCtorEq, ite_false, hn, Spec.H, hsp]
    by_cases h16 : sp.n = 16
    · simp only [h16, ite_true]
      rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
      rw [tsZeroBytes_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
      rw [encodeAdrsCompressed_correct ha, bind_ok]
      simp only [tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil, specPrimitives]
      rw [tsBytesSlice_ok (by omega) (by rw [sha256_length]; omega) (by unfold MAX_SAFE_INT; omega)]
      simp [toByte_zero_eq_replicate, List.append_assoc]
    · simp only [h16, ite_false]
      rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
      rw [tsZeroBytes_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
      rw [encodeAdrsCompressed_correct ha, bind_ok]
      simp only [tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil, specPrimitives]
      rw [tsBytesSlice_ok (by omega) (by rw [sha512_length]; omega) (by unfold MAX_SAFE_INT; omega)]
      simp [toByte_zero_eq_replicate, List.append_assoc]
  · have hsp : sp.family = .shake := by rw [← hp.family_eq, hfam]; rfl
    simp only [hashH, hfam, beq_self_eq_true, ite_true, hn, Spec.H, hsp]
    rw [encodeAdrs_correct ha, bind_ok]
    simp [tsBytesConcat, specPrimitives, List.append_assoc]; rfl

theorem hashT_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    {a : CoreTS.Adrs} {sa : Spec.Adrs} (ha : AdrsMatch a sa) (pkSeed msg : Bytes) :
    hashT specPrimitives p pkSeed a msg = .ok (Spec.T sp pkSeed sa msg) := by
  have hn := hp.n_eq; have hn_le := valid_n_le hp.valid
  cases hfam : p.family
  · have hsp : sp.family = .sha2 := by rw [← hp.family_eq, hfam]; rfl
    simp only [hashT, hfam, beq_iff_eq, reduceCtorEq, ite_false, hn, Spec.T, hsp]
    by_cases h16 : sp.n = 16
    · simp only [h16, ite_true]
      rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
      rw [tsZeroBytes_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
      rw [encodeAdrsCompressed_correct ha, bind_ok]
      simp only [tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil, specPrimitives]
      rw [tsBytesSlice_ok (by omega) (by rw [sha256_length]; omega) (by unfold MAX_SAFE_INT; omega)]
      simp [toByte_zero_eq_replicate, List.append_assoc]
    · simp only [h16, ite_false]
      rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
      rw [tsZeroBytes_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
      rw [encodeAdrsCompressed_correct ha, bind_ok]
      simp only [tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil, specPrimitives]
      rw [tsBytesSlice_ok (by omega) (by rw [sha512_length]; omega) (by unfold MAX_SAFE_INT; omega)]
      simp [toByte_zero_eq_replicate, List.append_assoc]
  · have hsp : sp.family = .shake := by rw [← hp.family_eq, hfam]; rfl
    simp only [hashT, hfam, beq_self_eq_true, ite_true, hn, Spec.T, hsp]
    rw [encodeAdrs_correct ha, bind_ok]
    simp [tsBytesConcat, specPrimitives, List.append_assoc]; rfl

theorem hashPRFmsg_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (skPrf optRand msg : Bytes) :
    hashPRFmsg specPrimitives p skPrf optRand msg = .ok (Spec.PRFmsg sp skPrf optRand msg) := by
  have hn := hp.n_eq; have hn_le := valid_n_le hp.valid
  cases hfam : p.family
  · have hsp : sp.family = .sha2 := by rw [← hp.family_eq, hfam]; rfl
    simp only [hashPRFmsg, hfam, beq_iff_eq, reduceCtorEq, ite_false, hn, Spec.PRFmsg, hsp]
    by_cases h16 : sp.n = 16
    · simp only [h16, ite_true, tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil, specPrimitives]
      rw [tsBytesSlice_ok (by omega) (by rw [hmacSha256_length]; omega) (by unfold MAX_SAFE_INT; omega)]
      simp
    · simp only [h16, ite_false, tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil, specPrimitives]
      rw [tsBytesSlice_ok (by omega) (by rw [hmacSha512_length]; omega) (by unfold MAX_SAFE_INT; omega)]
      simp
  · have hsp : sp.family = .shake := by rw [← hp.family_eq, hfam]; rfl
    simp [hashPRFmsg, hfam, Spec.PRFmsg, hsp, hn, tsBytesConcat, specPrimitives, List.append_assoc]; rfl

theorem mgf1Sha256_correct (seed : Bytes) (outLen : Nat) (hl : outLen ≤ 1024) :
    mgf1Sha256 specPrimitives seed outLen = .ok (Spec.mgf1 Spec.sha256 32 seed outLen) := by
  simp only [mgf1Sha256]
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
  have hmap : tsMapRange ((outLen + 31) / 32) (fun c => do
      let __r3 ← toByte c 4
      let __r4 ← tsBytesConcat [seed, __r3]
      let __p5 := specPrimitives.sha256 __r4
      pure __p5) =
      .ok ((List.range ((outLen + 31) / 32)).map (fun c => Spec.sha256 (seed ++ Spec.toByte c 4))) := by
    apply tsMapRange_eq_map _ _ _ (by unfold MAX_SAFE_INT; omega)
    intro c hc
    rw [toByte_correct c 4 (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
    simp [tsBytesConcat, specPrimitives, bind_ok, pure, Except.pure]
  rw [hmap, bind_ok]
  simp only [tsBytesConcat, bind_ok]
  have hflat : ((List.range ((outLen + 31) / 32)).map (fun c => Spec.sha256 (seed ++ Spec.toByte c 4))).flatten =
      (List.range ((outLen + 31) / 32)).flatMap (fun c => Spec.sha256 (seed ++ Spec.toByte c 4)) := by
    simp [List.flatMap]
  rw [hflat]
  have hlen : ((List.range ((outLen + 31) / 32)).flatMap (fun c => Spec.sha256 (seed ++ Spec.toByte c 4))).length =
      ((outLen + 31) / 32) * 32 := by
    rw [flatMap_const_length _ _ 32 (fun _ _ => sha256_length _), List.length_range]
  rw [tsBytesSlice_ok (by omega) (by rw [hlen]; omega) (by unfold MAX_SAFE_INT; omega)]
  simp [Spec.mgf1]

theorem mgf1Sha512_correct (seed : Bytes) (outLen : Nat) (hl : outLen ≤ 1024) :
    mgf1Sha512 specPrimitives seed outLen = .ok (Spec.mgf1 Spec.sha512 64 seed outLen) := by
  simp only [mgf1Sha512]
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
  have hmap : tsMapRange ((outLen + 63) / 64) (fun c => do
      let __r3 ← toByte c 4
      let __r4 ← tsBytesConcat [seed, __r3]
      let __p5 := specPrimitives.sha512 __r4
      pure __p5) =
      .ok ((List.range ((outLen + 63) / 64)).map (fun c => Spec.sha512 (seed ++ Spec.toByte c 4))) := by
    apply tsMapRange_eq_map _ _ _ (by unfold MAX_SAFE_INT; omega)
    intro c hc
    rw [toByte_correct c 4 (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
    simp [tsBytesConcat, specPrimitives, bind_ok, pure, Except.pure]
  rw [hmap, bind_ok]
  simp only [tsBytesConcat, bind_ok]
  have hflat : ((List.range ((outLen + 63) / 64)).map (fun c => Spec.sha512 (seed ++ Spec.toByte c 4))).flatten =
      (List.range ((outLen + 63) / 64)).flatMap (fun c => Spec.sha512 (seed ++ Spec.toByte c 4)) := by
    simp [List.flatMap]
  rw [hflat]
  have hlen : ((List.range ((outLen + 63) / 64)).flatMap (fun c => Spec.sha512 (seed ++ Spec.toByte c 4))).length =
      ((outLen + 63) / 64) * 64 := by
    rw [flatMap_const_length _ _ 64 (fun _ _ => sha512_length _), List.length_range]
  rw [tsBytesSlice_ok (by omega) (by rw [hlen]; omega) (by unfold MAX_SAFE_INT; omega)]
  simp [Spec.mgf1]

theorem hashHmsg_correct {p : CoreTS.Parameters} {sp : Spec.Params} (hp : ParamsMatch p sp)
    (r pkSeed pkRoot msg : Bytes) :
    hashHmsg specPrimitives p r pkSeed pkRoot msg = .ok (Spec.Hmsg sp r pkSeed pkRoot msg) := by
  have hn := hp.n_eq; have hm := hp.m_eq; have hm_le := valid_m_le hp.valid
  cases hfam : p.family
  · have hsp : sp.family = .sha2 := by rw [← hp.family_eq, hfam]; rfl
    simp only [hashHmsg, hfam, beq_iff_eq, reduceCtorEq, ite_false, hn, hm, Spec.Hmsg, hsp]
    by_cases h16 : sp.n = 16
    · simp only [h16, ite_true, tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [mgf1Sha256_correct _ sp.m (by omega)]
      simp [specPrimitives, List.append_assoc]
    · simp only [h16, ite_false, tsBytesConcat, bind_ok, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [mgf1Sha512_correct _ sp.m (by omega)]
      simp [specPrimitives, List.append_assoc]
  · have hsp : sp.family = .shake := by rw [← hp.family_eq, hfam]; rfl
    simp [hashHmsg, hfam, Spec.Hmsg, hsp, hm, tsBytesConcat, specPrimitives, List.append_assoc]; rfl

end Proofs.Hashes
