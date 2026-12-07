import CoreTS.Semantics
import Generated.Core
import Generated.DistAst
import Proofs.Primitives
import Proofs.Params
import CoreJS.Rules
import CoreJS.DistGlobals
import CoreJS.Tactics
import CoreJS.BridgePrimitives

namespace CoreJS.BridgeCore

open CoreTS
open CoreJS
open CoreJS.Rules
open CoreJS.DistGlobals
open CoreJS.Tactics
open CoreJS.BridgePrimitives
open Generated.DistAst
open Proofs.Primitives

/-! ## Parameter bounds implied by valid FIPS 205 parameters -/

structure ParamsBounds (p : Parameters) : Prop where
  n_le : p.n ≤ 64
  h_le : p.h ≤ 128
  d_le : p.d ≤ 32
  hp_lt : p.hp < 31
  a_lt : p.a < 31
  k_le : p.k ≤ 64
  lgw_le : p.lgw ≤ 16
  w_le : p.w ≤ 64
  m_le : p.m ≤ 64
  len1_le : p.len1 ≤ 128
  len2_le : p.len2 ≤ 16
  len_le : p.len ≤ 256
  sig_safe : p.signatureBytes ≤ MAX_SAFE

theorem paramsBounds_of_match {p : Parameters} {sp : Spec.Params}
    (hm : Proofs.Params.ParamsMatch p sp)
    (hn : sp.n ≤ 64) (hh : sp.h ≤ 128) (hd : sp.d ≤ 32) (hhp : sp.hp < 31)
    (ha : sp.a < 31) (hk : sp.k ≤ 64) (hm' : sp.m ≤ 64) (hlgw : sp.lgw = 4) :
    ParamsBounds p := by
  have h1 := hm.n_eq; have h2 := hm.h_eq; have h3 := hm.d_eq; have h4 := hm.hp_eq
  have h5 := hm.a_eq; have h6 := hm.k_eq; have h7 := hm.lgw_eq; have h8 := hm.w_eq
  have h9 := hm.m_eq; have h10 := hm.len1_eq; have h11 := hm.len2_eq; have h12 := hm.len_eq
  have h13 := hm.sigBytes_eq
  have hw : sp.w = 16 := by unfold Spec.Params.w; rw [hlgw]
  have hlen1 : sp.len1 ≤ 128 := by unfold Spec.Params.len1; rw [hlgw]; omega
  have hlen2 : sp.len2 ≤ 16 := by
    unfold Spec.Params.len2; rw [hlgw, hw]
    have hlog : Nat.log2 (sp.len1 * (16 - 1)) ≤ 12 := by
      by_cases hz : sp.len1 * (16 - 1) = 0
      · simp [hz]
      · have := (Nat.log2_lt hz).mpr (show sp.len1 * (16 - 1) < 2 ^ 13 by omega); omega
    omega
  have hlen : sp.len ≤ 256 := by unfold Spec.Params.len; omega
  have hsig : p.signatureBytes ≤ MAX_SAFE := by
    rw [h13]; unfold Spec.Params.sigBytes MAX_SAFE
    have hka : sp.k * (1 + sp.a) ≤ 64 * 32 := Nat.mul_le_mul hk (by omega)
    have hdl : sp.d * sp.len ≤ 32 * 256 := Nat.mul_le_mul hd hlen
    have : (1 + sp.k * (1 + sp.a) + sp.h + sp.d * sp.len) * sp.n ≤ (1 + 64 * 32 + 128 + 32 * 256) * 64 :=
      Nat.mul_le_mul (by omega) hn
    omega
  exact {
    n_le := by omega, h_le := by omega, d_le := by omega, hp_lt := by omega,
    a_lt := by omega, k_le := by omega, lgw_le := by omega,
    w_le := by omega, m_le := by omega,
    len1_le := by omega, len2_le := by omega, len_le := by omega, sig_safe := hsig
  }

/-! ## Method-call bridges for verifiedPrimsJS -/

theorem sha256Core_eq_verified (m : Bytes) (hm : m.length ≤ 2 ^ 49) :
    Generated.Primitives.sha256Core m = .ok (verifiedPrimitives.sha256 m) := by
  rw [Proofs.PrimSha256.sha256Core_correct m hm, verified_sha256 m hm]

theorem sha512Core_eq_verified (m : Bytes) (hm : m.length ≤ 2 ^ 49) :
    Generated.Primitives.sha512Core m = .ok (verifiedPrimitives.sha512 m) := by
  rw [Proofs.PrimSha512.sha512Core_correct m hm, verified_sha512 m hm]

theorem shake256Core_eq_verified (m : Bytes) (n : Nat) (hm : m.length ≤ 2 ^ 48) (hn : n ≤ 2 ^ 48) :
    Generated.Primitives.shake256Core m n = .ok (verifiedPrimitives.shake256 m n) := by
  rw [Proofs.PrimShake256.shake256Core_correct m n hm hn, verified_shake256 m n hm hn]

theorem hmacSha256Core_eq_verified (k m : Bytes) (hk : k.length ≤ 2 ^ 48) (hm : m.length ≤ 2 ^ 48) :
    Generated.Primitives.hmacSha256Core k m = .ok (verifiedPrimitives.hmacSha256 k m) := by
  rw [Proofs.PrimSha256.hmacSha256Core_correct k m hk hm, verified_hmacSha256 k m hk hm]

theorem hmacSha512Core_eq_verified (k m : Bytes) (hk : k.length ≤ 2 ^ 48) (hm : m.length ≤ 2 ^ 48) :
    Generated.Primitives.hmacSha512Core k m = .ok (verifiedPrimitives.hmacSha512 k m) := by
  rw [Proofs.PrimSha512.hmacSha512Core_correct k m hk hm, verified_hmacSha512 k m hk hm]

theorem bytesEqualCore_eq_verified (a b : Bytes) (ha : a.length ≤ MAX_SAFE_INT) (hb : b.length ≤ MAX_SAFE_INT) :
    Generated.Primitives.bytesEqualCore a b = .ok (verifiedPrimitives.bytesEqual a b) := by
  rw [Proofs.PrimSha256.bytesEqualCore_correct a b ha hb, verified_bytesEqual a b ha hb]

theorem eval_sha256 {env e1 msg}
    (hp : EvalTo distProgram distGlobals env (.var "prim") verifiedPrimsJS)
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes msg))
    (hm : msg.length ≤ 2 ^ 49) :
    EvalTo distProgram distGlobals env (.mcall (.var "prim") "sha256" [e1]) (.bytes (verifiedPrimitives.sha256 msg)) :=
  eval_mcall_var (by decide) (by decide) hp (evalList_cons h1 evalList_nil) rfl
    (sha256Core_runsTo msg _ (sha256Core_eq_verified msg hm))

theorem eval_sha512 {env e1 msg}
    (hp : EvalTo distProgram distGlobals env (.var "prim") verifiedPrimsJS)
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes msg))
    (hm : msg.length ≤ 2 ^ 49) :
    EvalTo distProgram distGlobals env (.mcall (.var "prim") "sha512" [e1]) (.bytes (verifiedPrimitives.sha512 msg)) :=
  eval_mcall_var (by decide) (by decide) hp (evalList_cons h1 evalList_nil) rfl
    (sha512Core_runsTo msg _ (sha512Core_eq_verified msg hm))

theorem eval_shake256 {env e1 e2 msg outLen}
    (hp : EvalTo distProgram distGlobals env (.var "prim") verifiedPrimsJS)
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes msg))
    (h2 : EvalTo distProgram distGlobals env e2 (jsNumOfNat outLen))
    (hm : msg.length ≤ 2 ^ 48) (hn : outLen ≤ 2 ^ 48) :
    EvalTo distProgram distGlobals env (.mcall (.var "prim") "shake256" [e1, e2]) (.bytes (verifiedPrimitives.shake256 msg outLen)) :=
  eval_mcall_var (by decide) (by decide) hp (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl
    (shake256Core_runsTo msg outLen _ (shake256Core_eq_verified msg outLen hm hn))

theorem eval_hmacSha256 {env e1 e2 key msg}
    (hp : EvalTo distProgram distGlobals env (.var "prim") verifiedPrimsJS)
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes key))
    (h2 : EvalTo distProgram distGlobals env e2 (.bytes msg))
    (hk : key.length ≤ 2 ^ 48) (hm : msg.length ≤ 2 ^ 48) :
    EvalTo distProgram distGlobals env (.mcall (.var "prim") "hmacSha256" [e1, e2]) (.bytes (verifiedPrimitives.hmacSha256 key msg)) :=
  eval_mcall_var (by decide) (by decide) hp (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl
    (hmacSha256Core_runsTo key msg _ (hmacSha256Core_eq_verified key msg hk hm))

theorem eval_hmacSha512 {env e1 e2 key msg}
    (hp : EvalTo distProgram distGlobals env (.var "prim") verifiedPrimsJS)
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes key))
    (h2 : EvalTo distProgram distGlobals env e2 (.bytes msg))
    (hk : key.length ≤ 2 ^ 48) (hm : msg.length ≤ 2 ^ 48) :
    EvalTo distProgram distGlobals env (.mcall (.var "prim") "hmacSha512" [e1, e2]) (.bytes (verifiedPrimitives.hmacSha512 key msg)) :=
  eval_mcall_var (by decide) (by decide) hp (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl
    (hmacSha512Core_runsTo key msg _ (hmacSha512Core_eq_verified key msg hk hm))

theorem eval_bytesEqual {env e1 e2 a b}
    (hp : EvalTo distProgram distGlobals env (.var "prim") verifiedPrimsJS)
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes a))
    (h2 : EvalTo distProgram distGlobals env e2 (.bytes b))
    (ha : a.length ≤ MAX_SAFE_INT) (hb : b.length ≤ MAX_SAFE_INT) :
    EvalTo distProgram distGlobals env (.mcall (.var "prim") "bytesEqual" [e1, e2]) (.bool (verifiedPrimitives.bytesEqual a b)) :=
  eval_mcall_var (by decide) (by decide) hp (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl
    (bytesEqualCore_runsTo a b _ (bytesEqualCore_eq_verified a b ha hb))

/-! ## Length helpers for CoreTS byte operations -/

theorem tsBytesConcat_len {parts out} (h : tsBytesConcat parts = .ok out) :
    out.length = (parts.map List.length).sum := by
  unfold tsBytesConcat at h; cases h; simp [List.length_flatten]

theorem tsZeroBytes_len {n out} (h : tsZeroBytes n = .ok out) : out.length = n := by
  unfold tsZeroBytes at h; split at h <;> cases h; simp

theorem tsBytesSlice_len {bs lo hi out} (h : tsBytesSlice bs lo hi = .ok out) : out.length = hi - lo := by
  unfold tsBytesSlice at h; split at h <;> cases h
  simp only [List.length_take, List.length_drop]; omega

theorem tsBytesFromNums_len {ns out} (h : tsBytesFromNums ns = .ok out) : out.length = ns.length := by
  unfold tsBytesFromNums at h; split at h <;> cases h; simp

private theorem tsMapRangeGo_len {α : Type} (step : Nat → TSM α) (rem idx : Nat) (res : List α)
    (h : tsMapRangeGo step idx rem = .ok res) : res.length = rem := by
  induction rem generalizing idx res with
  | zero => unfold tsMapRangeGo at h; cases h; rfl
  | succ rem ih =>
    unfold tsMapRangeGo at h
    rcases bind_ok_ts h with ⟨v, _, h⟩
    rcases bind_ok_ts h with ⟨vs, hvs, h⟩; cases h
    simp [ih (idx + 1) vs hvs]

theorem tsMapRange_len {α : Type} {n : Nat} {step : Nat → TSM α} {res : List α}
    (h : tsMapRange n step = .ok res) : res.length = n := by
  unfold tsMapRange at h; split at h
  · exact tsMapRangeGo_len step n 0 res h
  · cases h

theorem toByteBig_len {v len out} (h : Generated.Core.toByteBig v len = .ok out) : out.length = len := by
  unfold Generated.Core.toByteBig at h
  ts_step h nums hmap
  rw [tsBytesFromNums_len h, tsMapRange_len hmap]

theorem toByte_len {v len out} (h : Generated.Core.toByte v len = .ok out) : out.length = len := by
  unfold Generated.Core.toByte at h
  ts_step h b hb; exact toByteBig_len h

theorem encodeAdrs_len {a out} (h : Generated.Core.encodeAdrs a = .ok out) : out.length = 32 := by
  unfold Generated.Core.encodeAdrs at h
  ts_step h b1 h1; ts_step h b2 h2; ts_step h b3 h3; ts_step h b4 h4; ts_step h b5 h5; ts_step h b6 h6
  rw [tsBytesConcat_len h]; simp [toByte_len h1, toByteBig_len h2, toByte_len h3, toByte_len h4, toByte_len h5, toByte_len h6]

theorem encodeAdrsCompressed_len {a out} (h : Generated.Core.encodeAdrsCompressed a = .ok out) : out.length = 22 := by
  unfold Generated.Core.encodeAdrsCompressed at h
  ts_step h b1 h1; ts_step h b2 h2; ts_step h b3 h3; ts_step h b4 h4; ts_step h b5 h5; ts_step h b6 h6
  rw [tsBytesConcat_len h]; simp [toByte_len h1, toByteBig_len h2, toByte_len h3, toByte_len h4, toByte_len h5, toByte_len h6]

private theorem eval_family_eq_shake_sha2 {env p}
    (hp : EvalTo distProgram distGlobals env (.var "p") (encParams p)) (hf : p.family = .sha2) :
    EvalTo distProgram distGlobals env (.binop .eq (.prop (.var "p") "family") (.str "SHAKE")) (.bool false) := by
  have h1 : EvalTo distProgram distGlobals env (.prop (.var "p") "family") (.str "SHA2") := by
    have := eval_prop_params_family hp; simpa [hf, encFamily] using this
  exact eval_eq_str h1 (eval_str "SHAKE")

private theorem eval_family_eq_shake_shake {env p}
    (hp : EvalTo distProgram distGlobals env (.var "p") (encParams p)) (hf : p.family = .shake) :
    EvalTo distProgram distGlobals env (.binop .eq (.prop (.var "p") "family") (.str "SHAKE")) (.bool true) := by
  have h1 : EvalTo distProgram distGlobals env (.prop (.var "p") "family") (.str "SHAKE") := by
    have := eval_prop_params_family hp; simpa [hf, encFamily] using this
  exact eval_eq_str h1 (eval_str "SHAKE")

/-! ## 1-13. Core helpers & ADRS -/

theorem toByteBig_runsTo (value len : Nat) (out : Bytes)
    (hts : Generated.Core.toByteBig value len = .ok out) :
    RunsTo distProgram distGlobals "toByteBig" [.big (Int.ofNat value), jsNumOfNat len] (.bytes out) := by
  unfold Generated.Core.toByteBig at hts
  ts_step hts nums hmap
  apply runsTo_intro (f := fn_toByteBig) rfl rfl
  dsimp only [fn_toByteBig]
  js_straight
  refine exec_seq_forRange_tsMapRange
    (fun acc e => envLookup e "value" = some (.big (Int.ofNat value)) ∧
                  envLookup e "len" = some (jsNumOfNat len) ∧
                  envLookup e "out" = some (.arr (acc.map jsNumOfNat)))
    (by js_eval) hmap ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup⟩
  · intro i acc v e hi ⟨hv, hl, ho⟩ hstep
    ts_unwrap hstep
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  intro eFin ⟨_, _, hout⟩
  js_straight

private theorem eval_toByteBig {env e1 e2 v len out}
    (h1 : EvalTo distProgram distGlobals env e1 (.big (Int.ofNat v)))
    (h2 : EvalTo distProgram distGlobals env e2 (jsNumOfNat len))
    (hts : Generated.Core.toByteBig v len = .ok out) :
    EvalTo distProgram distGlobals env (.call "toByteBig" [e1, e2]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (toByteBig_runsTo v len out hts)

theorem toByte_runsTo (value len : Nat) (out : Bytes)
    (hts : Generated.Core.toByte value len = .ok out) :
    RunsTo distProgram distGlobals "toByte" [jsNumOfNat value, jsNumOfNat len] (.bytes out) := by
  unfold Generated.Core.toByte at hts
  ts_step hts b hb
  apply runsTo_intro (f := fn_toByte) rfl rfl
  dsimp only [fn_toByte]
  js_straight_with [eval_toByteBig]

private theorem eval_toByte {env e1 e2 v len out}
    (h1 : EvalTo distProgram distGlobals env e1 (jsNumOfNat v))
    (h2 : EvalTo distProgram distGlobals env e2 (jsNumOfNat len))
    (hts : Generated.Core.toByte v len = .ok out) :
    EvalTo distProgram distGlobals env (.call "toByte" [e1, e2]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (toByte_runsTo v len out hts)

theorem toInt_runsTo (bytes : Bytes) (out : Nat)
    (hts : Generated.Core.toInt bytes = .ok out) :
    RunsTo distProgram distGlobals "toInt" [.bytes bytes] (.big (Int.ofNat out)) := by
  unfold Generated.Core.toInt at hts
  ts_step hts len1 hlen1
  apply runsTo_intro (f := fn_toInt) rfl rfl
  dsimp only [fn_toInt]
  js_straight
  refine exec_seq_forRange_tsForRange
    (fun v e => envLookup e "bytes" = some (.bytes bytes) ∧ envLookup e "value" = some (.big (Int.ofNat v)))
    (by js_eval) hts ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup⟩
  · intro i v v' e hi ⟨hb, hv⟩ hstep
    clear hts
    ts_step hstep t2 ht2; ts_step hstep el3 hel3; ts_step hstep r4 hr4; ts_step hstep t5 ht5; cases hstep
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by js_lookup⟩
  intro eFin ⟨_, hv⟩
  js_straight

private theorem eval_toInt {env e1 bs out}
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes bs))
    (hts : Generated.Core.toInt bs = .ok out) :
    EvalTo distProgram distGlobals env (.call "toInt" [e1]) (.big (Int.ofNat out)) :=
  eval_call_fn (evalList_cons h1 evalList_nil) rfl (toInt_runsTo bs out hts)

private theorem tsWhileFill_safe {bytes b inp bits total inp' bits' total'}
    (hinpS : inp ≤ MAX_SAFE) (hbitsS : bits ≤ MAX_SAFE)
    (h : tsWhileFill bytes b inp bits total = .ok (inp', bits', total')) :
    inp' ≤ MAX_SAFE ∧ bits' ≤ MAX_SAFE := by
  suffices hgo : ∀ k inp bits total, b - bits ≤ k → inp ≤ MAX_SAFE → bits ≤ MAX_SAFE →
      tsWhileFill bytes b inp bits total = .ok (inp', bits', total') →
      inp' ≤ MAX_SAFE ∧ bits' ≤ MAX_SAFE from hgo (b - bits) inp bits total (Nat.le_refl _) hinpS hbitsS h
  intro k; induction k with
  | zero =>
    intro inp bits total hk hinpS hbitsS h
    rw [tsWhileFill] at h; simp only [show ¬(bits < b) by omega, ↓reduceIte] at h
    cases h; exact ⟨hinpS, hbitsS⟩
  | succ k ih =>
    intro inp bits total hk hinpS hbitsS h
    by_cases hlt : bits < b
    · rw [tsWhileFill] at h; simp only [hlt, ↓reduceIte] at h
      cases h1 : tsShl32 total 8 with | error _ => rw [h1] at h; cases h | ok s1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : tsBytesGet bytes inp with | error _ => rw [h2] at h; cases h | ok b1 =>
      rw [h2] at h; dsimp only at h
      cases h3 : tsAdd s1 b1 with | error _ => rw [h3] at h; cases h | ok t1 =>
      rw [h3] at h; dsimp only at h
      cases h4 : tsAdd inp 1 with | error _ => rw [h4] at h; cases h | ok inp1 =>
      rw [h4] at h; dsimp only at h
      cases h5 : tsAdd bits 8 with | error _ => rw [h5] at h; cases h | ok bits1 =>
      rw [h5] at h; dsimp only at h
      have hbi : bits1 = bits + 8 := by unfold tsAdd at h5; split at h5 <;> cases h5; rfl
      exact ih inp1 bits1 t1 (by omega) (safe_of_tsAdd h4) (safe_of_tsAdd h5) h
    · rw [tsWhileFill] at h; simp only [hlt, ↓reduceIte] at h; cases h; exact ⟨hinpS, hbitsS⟩

theorem base2b_runsTo (bytes : Bytes) (b count : Nat) (out : List Nat)
    (hb : b < 31)
    (hts : Generated.Core.base2b bytes b count = .ok out) :
    RunsTo distProgram distGlobals "base2b" [.bytes bytes, jsNumOfNat b, jsNumOfNat count] (.arr (out.map jsNumOfNat)) := by
  unfold Generated.Core.base2b at hts
  ts_step hts t1 ht1; ts_step hts mask hmask
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨totF, inpF, bitsF, digitsF⟩, hfor, hts⟩
  cases hts
  have hbS : b ≤ MAX_SAFE := by unfold MAX_SAFE; omega
  have hmaskLt : mask < I32_HALF := by
    unfold tsShl32 at ht1; split at ht1 <;> cases ht1
    unfold tsSub at hmask; split at hmask <;> cases hmask
    have hpow : 1 <<< b = 2 ^ b := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hlt : 2 ^ b < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) hb
    unfold I32_HALF; omega
  apply runsTo_intro (f := fn_base2b) rfl rfl
  dsimp only [fn_base2b]
  js_straight
  refine exec_seq_forRange_tsForRange
    (fun (s : Nat × Nat × Nat × List Nat) e =>
      let (tot, inp, bits, digits) := s
      inp ≤ MAX_SAFE ∧ bits ≤ MAX_SAFE ∧
      envLookup e "bytes" = some (.bytes bytes) ∧
      envLookup e "b" = some (jsNumOfNat b) ∧
      envLookup e "mask" = some (jsNumOfNat mask) ∧
      envLookup e "total" = some (jsNumOfNat tot) ∧
      envLookup e "inp" = some (jsNumOfNat inp) ∧
      envLookup e "bits" = some (jsNumOfNat bits) ∧
      envLookup e "digits" = some (.arr (digits.map jsNumOfNat)))
    (by js_eval) hfor ?_ ?_ ?_
  · exact ⟨by unfold MAX_SAFE; omega, by unfold MAX_SAFE; omega,
           by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro i ⟨tot, inp, bits, digits⟩ s' e hiLt ⟨hinpS, hbitsS, hbytes, hbVar, hmaskV, htot, hinp, hbits, hdig⟩ hstep
    clear hfor
    have _ht := bind_ok_ts hstep; clear hstep; rcases _ht with ⟨⟨inp1, bits1, tot1⟩, hwhile, hstep⟩
    ts_step hstep bits2 hbits2
    ts_step hstep t4 ht4; ts_step hstep t5 ht5
    ts_step hstep t6 ht6; ts_step hstep t7 ht7; ts_step hstep t8 ht8; cases hstep
    have ⟨hinp1S, hbits1S⟩ := tsWhileFill_safe hinpS hbitsS hwhile
    have hbits2S : bits2 ≤ MAX_SAFE := safe_of_tsSub hbits2
    have ht7Lt : t7 < I32_HALF := by
      unfold tsShl32 at ht6; split at ht6 <;> cases ht6
      rename_i hsh
      unfold tsSub at ht7; split at ht7 <;> cases ht7
      have hpow : 1 <<< bits2 = 2 ^ bits2 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hlt : 2 ^ bits2 ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
      unfold I32_HALF; omega
    have ht5I32 : t5 < I32_HALF := i32_of_tsBitAnd32_right ht5 hmaskLt
    have ht8I32 : t8 < I32_HALF := i32_of_tsBitAnd32_right ht8 ht7Lt
    have ⟨eMid, hwhileExec, hinpM, hbitsM, htotM, hpresM⟩ :=
      @exec_while_tsWhileFill distProgram distGlobals (envSet e "i" (jsNumOfNat i)) bytes b inp bits tot inp1 bits1 tot1
        hbS hinpS hbitsS (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) hwhile
    have hbytesM : envLookup eMid "bytes" = some (.bytes bytes) := by rw [hpresM "bytes" (by decide) (by decide) (by decide)]; js_lookup
    have hbM : envLookup eMid "b" = some (jsNumOfNat b) := by rw [hpresM "b" (by decide) (by decide) (by decide)]; js_lookup
    have hmaskM : envLookup eMid "mask" = some (jsNumOfNat mask) := by rw [hpresM "mask" (by decide) (by decide) (by decide)]; js_lookup
    have hdigM : envLookup eMid "digits" = some (.arr (digits.map jsNumOfNat)) := by rw [hpresM "digits" (by decide) (by decide) (by decide)]; js_lookup
    apply Exists.intro; constructor
    · refine exec_seq hwhileExec ?_
      js_straight
    · exact ⟨hinp1S, hbits2S, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  intro eFin ⟨_, _, _, _, _, _, _, _, hdigF⟩
  js_straight

theorem base2b_digits_lt {bytes b count out} (hb : b < 31)
    (h : Generated.Core.base2b bytes b count = .ok out) : ∀ x ∈ out, x < 2 ^ 31 := by
  unfold Generated.Core.base2b at h
  ts_step h t1 ht1; ts_step h mask hmask
  have _ht := bind_ok_ts h; clear h; rcases _ht with ⟨⟨_, _, _, digitsF⟩, hfor, h⟩; cases h
  have hmaskLt : mask < 2 ^ 31 := by
    unfold tsShl32 at ht1; split at ht1 <;> cases ht1
    unfold tsSub at hmask; split at hmask <;> cases hmask
    have : 1 <<< b = 2 ^ b := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have : 2 ^ b < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) hb
    omega
  let stepFn : (Nat × Nat × Nat × List Nat) → Nat → TSM (Nat × Nat × Nat × List Nat) :=
    fun (total, inp, bits, digits) _ => do
      let (inp, bits, total) ← tsWhileFill bytes b inp bits total
      let bits ← tsSub bits b
      let t4 ← tsUshr32 total bits
      let t5 ← tsBitAnd32 t4 mask
      let t6 ← tsShl32 1 bits
      let t7 ← tsSub t6 1
      let t8 ← tsBitAnd32 total t7
      pure (t8, inp, bits, digits ++ [t5])
  suffices hinv : ∀ rem idx (init res : Nat × Nat × Nat × List Nat),
      (∀ x ∈ init.2.2.2, x < 2 ^ 31) →
      tsForRangeGo stepFn idx rem init = .ok res →
      ∀ x ∈ res.2.2.2, x < 2 ^ 31 by
    unfold tsForRange at hfor; split at hfor
    · exact hinv count 0 (0, 0, 0, []) _ (by simp) hfor
    · cases hfor
  intro rem; induction rem with
  | zero => intro idx init res hi h; unfold tsForRangeGo at h; cases h; exact hi
  | succ rem ih =>
    intro idx ⟨tot, inp, bits, digits⟩ res hi h
    unfold tsForRangeGo at h
    rcases bind_ok_ts h with ⟨⟨tot', inp', bits', digits'⟩, hstep, hrest⟩
    dsimp only [stepFn] at hstep
    rcases bind_ok_ts hstep with ⟨⟨inp1, bits1, tot1⟩, _, hstep⟩
    ts_step hstep bits2 hbits2; ts_step hstep t4 ht4; ts_step hstep t5 ht5
    ts_step hstep t6 ht6; ts_step hstep t7 ht7; ts_step hstep t8 ht8; cases hstep
    have ht5Lt : t5 < 2 ^ 31 := by
      unfold tsBitAnd32 at ht5; split at ht5 <;> cases ht5
      have : (t4 &&& mask) ≤ mask := Nat.and_le_right; omega
    refine ih (idx + 1) _ res ?_ hrest
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hi x hx
    · exact ht5Lt

private theorem eval_base2b {env e1 e2 e3 bytes b count out}
    (hb : b < 31)
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes bytes))
    (h2 : EvalTo distProgram distGlobals env e2 (jsNumOfNat b))
    (h3 : EvalTo distProgram distGlobals env e3 (jsNumOfNat count))
    (hts : Generated.Core.base2b bytes b count = .ok out) :
    EvalTo distProgram distGlobals env (.call "base2b" [e1, e2, e3]) (.arr (out.map jsNumOfNat)) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 evalList_nil))) rfl (base2b_runsTo bytes b count out hb hts)

theorem block_runsTo (p : Parameters) (bytes : Bytes) (index : Nat) (out : Bytes)
    (hts : Generated.Core.block p bytes index = .ok out) :
    RunsTo distProgram distGlobals "block" [encParams p, .bytes bytes, jsNumOfNat index] (.bytes out) := by
  unfold Generated.Core.block at hts; ts_unwrap hts
  apply runsTo_intro (f := fn_block) rfl rfl; dsimp only [fn_block]
  js_straight

private theorem eval_block {env e1 e2 e3 p bytes idx out}
    (h1 : EvalTo distProgram distGlobals env e1 (encParams p))
    (h2 : EvalTo distProgram distGlobals env e2 (.bytes bytes))
    (h3 : EvalTo distProgram distGlobals env e3 (jsNumOfNat idx))
    (hts : Generated.Core.block p bytes idx = .ok out) :
    EvalTo distProgram distGlobals env (.call "block" [e1, e2, e3]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 evalList_nil))) rfl (block_runsTo p bytes idx out hts)

theorem zeroAdrs_runsTo (out : Adrs) (hts : Generated.Core.zeroAdrs = .ok out) :
    RunsTo distProgram distGlobals "zeroAdrs" [] (encAdrs out) := by
  unfold Generated.Core.zeroAdrs at hts; cases hts
  apply runsTo_intro (f := fn_zeroAdrs) rfl rfl; dsimp only [fn_zeroAdrs, encAdrs]
  js_straight

theorem setTypeAndClear_runsTo (adrs : Adrs) (typ : Nat) (out : Adrs)
    (hts : Generated.Core.setTypeAndClear adrs typ = .ok out) :
    RunsTo distProgram distGlobals "setTypeAndClear" [encAdrs adrs, jsNumOfNat typ] (encAdrs out) := by
  unfold Generated.Core.setTypeAndClear at hts; cases hts
  apply runsTo_intro (f := fn_setTypeAndClear) rfl rfl; dsimp only [fn_setTypeAndClear, encAdrs]
  js_straight

theorem withLayerTree_runsTo (layer tree : Nat) (out : Adrs)
    (hts : Generated.Core.withLayerTree layer tree = .ok out) :
    RunsTo distProgram distGlobals "withLayerTree" [jsNumOfNat layer, .big (Int.ofNat tree)] (encAdrs out) := by
  unfold Generated.Core.withLayerTree at hts; cases hts
  apply runsTo_intro (f := fn_withLayerTree) rfl rfl; dsimp only [fn_withLayerTree, encAdrs]
  js_straight

theorem withKeypair_runsTo (adrs : Adrs) (keypair : Nat) (out : Adrs)
    (hts : Generated.Core.withKeypair adrs keypair = .ok out) :
    RunsTo distProgram distGlobals "withKeypair" [encAdrs adrs, jsNumOfNat keypair] (encAdrs out) := by
  unfold Generated.Core.withKeypair at hts; cases hts
  apply runsTo_intro (f := fn_withKeypair) rfl rfl; dsimp only [fn_withKeypair, encAdrs]
  js_straight

theorem withWord2_runsTo (adrs : Adrs) (word2 : Nat) (out : Adrs)
    (hts : Generated.Core.withWord2 adrs word2 = .ok out) :
    RunsTo distProgram distGlobals "withWord2" [encAdrs adrs, jsNumOfNat word2] (encAdrs out) := by
  unfold Generated.Core.withWord2 at hts; cases hts
  apply runsTo_intro (f := fn_withWord2) rfl rfl; dsimp only [fn_withWord2, encAdrs]
  js_straight

theorem withWord3_runsTo (adrs : Adrs) (word3 : Nat) (out : Adrs)
    (hts : Generated.Core.withWord3 adrs word3 = .ok out) :
    RunsTo distProgram distGlobals "withWord3" [encAdrs adrs, jsNumOfNat word3] (encAdrs out) := by
  unfold Generated.Core.withWord3 at hts; cases hts
  apply runsTo_intro (f := fn_withWord3) rfl rfl; dsimp only [fn_withWord3, encAdrs]
  js_straight

theorem encodeAdrs_runsTo (adrs : Adrs) (out : Bytes)
    (hts : Generated.Core.encodeAdrs adrs = .ok out) :
    RunsTo distProgram distGlobals "encodeAdrs" [encAdrs adrs] (.bytes out) := by
  unfold Generated.Core.encodeAdrs at hts; ts_unwrap hts; ts_dedup
  apply runsTo_intro (f := fn_encodeAdrs) rfl rfl; dsimp only [fn_encodeAdrs]
  js_straight_with [eval_toByte, eval_toByteBig]

theorem encodeAdrsCompressed_runsTo (adrs : Adrs) (out : Bytes)
    (hts : Generated.Core.encodeAdrsCompressed adrs = .ok out) :
    RunsTo distProgram distGlobals "encodeAdrsCompressed" [encAdrs adrs] (.bytes out) := by
  unfold Generated.Core.encodeAdrsCompressed at hts; ts_unwrap hts; ts_dedup
  apply runsTo_intro (f := fn_encodeAdrsCompressed) rfl rfl; dsimp only [fn_encodeAdrsCompressed]
  js_straight_with [eval_toByte, eval_toByteBig]

private theorem eval_zeroAdrs {env out} (hts : Generated.Core.zeroAdrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "zeroAdrs" []) (encAdrs out) :=
  eval_call_fn evalList_nil rfl (zeroAdrs_runsTo out hts)
private theorem eval_setTypeAndClear {env e1 e2 a typ out}
    (h1 : EvalTo distProgram distGlobals env e1 (encAdrs a))
    (h2 : EvalTo distProgram distGlobals env e2 (jsNumOfNat typ))
    (hts : Generated.Core.setTypeAndClear a typ = .ok out) :
    EvalTo distProgram distGlobals env (.call "setTypeAndClear" [e1, e2]) (encAdrs out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (setTypeAndClear_runsTo a typ out hts)
private theorem eval_withLayerTree {env e1 e2 l t out}
    (h1 : EvalTo distProgram distGlobals env e1 (jsNumOfNat l))
    (h2 : EvalTo distProgram distGlobals env e2 (.big (Int.ofNat t)))
    (hts : Generated.Core.withLayerTree l t = .ok out) :
    EvalTo distProgram distGlobals env (.call "withLayerTree" [e1, e2]) (encAdrs out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (withLayerTree_runsTo l t out hts)
private theorem eval_withKeypair {env e1 e2 a k out}
    (h1 : EvalTo distProgram distGlobals env e1 (encAdrs a))
    (h2 : EvalTo distProgram distGlobals env e2 (jsNumOfNat k))
    (hts : Generated.Core.withKeypair a k = .ok out) :
    EvalTo distProgram distGlobals env (.call "withKeypair" [e1, e2]) (encAdrs out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (withKeypair_runsTo a k out hts)
private theorem eval_withWord2 {env e1 e2 a w out}
    (h1 : EvalTo distProgram distGlobals env e1 (encAdrs a))
    (h2 : EvalTo distProgram distGlobals env e2 (jsNumOfNat w))
    (hts : Generated.Core.withWord2 a w = .ok out) :
    EvalTo distProgram distGlobals env (.call "withWord2" [e1, e2]) (encAdrs out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (withWord2_runsTo a w out hts)
private theorem eval_withWord3 {env e1 e2 a w out}
    (h1 : EvalTo distProgram distGlobals env e1 (encAdrs a))
    (h2 : EvalTo distProgram distGlobals env e2 (jsNumOfNat w))
    (hts : Generated.Core.withWord3 a w = .ok out) :
    EvalTo distProgram distGlobals env (.call "withWord3" [e1, e2]) (encAdrs out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (withWord3_runsTo a w out hts)
private theorem eval_encodeAdrs {env e1 a out}
    (h1 : EvalTo distProgram distGlobals env e1 (encAdrs a))
    (hts : Generated.Core.encodeAdrs a = .ok out) :
    EvalTo distProgram distGlobals env (.call "encodeAdrs" [e1]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 evalList_nil) rfl (encodeAdrs_runsTo a out hts)
private theorem eval_encodeAdrsCompressed {env e1 a out}
    (h1 : EvalTo distProgram distGlobals env e1 (encAdrs a))
    (hts : Generated.Core.encodeAdrsCompressed a = .ok out) :
    EvalTo distProgram distGlobals env (.call "encodeAdrsCompressed" [e1]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 evalList_nil) rfl (encodeAdrsCompressed_runsTo a out hts)

/-! ## 14-21. Tweakable hash functions (wired to verifiedPrimsJS) -/

theorem hashF_runsTo (p : Parameters) (hpB : ParamsBounds p) (pkSeed : Bytes) (adrs : Adrs) (msg out : Bytes)
    (hpk : pkSeed.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.hashF verifiedPrimitives p pkSeed adrs msg = .ok out) :
    RunsTo distProgram distGlobals "hashF"
      [verifiedPrimsJS, encParams p, .bytes pkSeed, encAdrs adrs, .bytes msg] (.bytes out) := by
  unfold Generated.Core.hashF at hts
  have hnLe := hpB.n_le
  apply runsTo_intro (f := fn_hashF) rfl rfl; dsimp only [fn_hashF]
  cases hf : p.family
  · simp only [hf] at hts
    ts_step hts pad hpad; ts_step hts z hz; ts_step hts ea hea; ts_step hts cat hcat
    have hcatLen : cat.length ≤ 2 ^ 49 := by
      rw [tsBytesConcat_len hcat]; simp [tsZeroBytes_len hz, encodeAdrsCompressed_len hea]
      unfold tsSub at hpad; split at hpad <;> cases hpad; omega
    refine exec_seq (exec_if_false (eval_family_eq_shake_sha2 (by js_eval) hf) exec_nil) ?_
    refine exec_seq (exec_decl (eval_sha256 (by js_eval) (by js_eval_with [eval_encodeAdrsCompressed]) hcatLen)) ?_
    js_straight
  · simp only [hf] at hts
    ts_step hts ea hea; ts_step hts cat hcat; cases hts
    have hcatLen : cat.length ≤ 2 ^ 48 := by
      rw [tsBytesConcat_len hcat]; simp [encodeAdrs_len hea]; omega
    refine exec_seq_ret (exec_if_true (eval_family_eq_shake_shake (by js_eval) hf) ?_)
    exact exec_seq_ret (exec_ret (eval_shake256 (by js_eval) (by js_eval_with [eval_encodeAdrs]) (by js_eval) hcatLen (by omega)))

theorem hashPRF_runsTo (p : Parameters) (hpB : ParamsBounds p) (pkSeed skSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hpk : pkSeed.length ≤ 64) (hsk : skSeed.length ≤ 64)
    (hts : Generated.Core.hashPRF verifiedPrimitives p pkSeed skSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "hashPRF"
      [verifiedPrimsJS, encParams p, .bytes pkSeed, .bytes skSeed, encAdrs adrs] (.bytes out) := by
  unfold Generated.Core.hashPRF at hts
  have hnLe := hpB.n_le
  apply runsTo_intro (f := fn_hashPRF) rfl rfl; dsimp only [fn_hashPRF]
  cases hf : p.family
  · simp only [hf] at hts
    ts_step hts pad hpad; ts_step hts z hz; ts_step hts ea hea; ts_step hts cat hcat
    have hcatLen : cat.length ≤ 2 ^ 49 := by
      rw [tsBytesConcat_len hcat]; simp [tsZeroBytes_len hz, encodeAdrsCompressed_len hea]
      unfold tsSub at hpad; split at hpad <;> cases hpad; omega
    refine exec_seq (exec_if_false (eval_family_eq_shake_sha2 (by js_eval) hf) exec_nil) ?_
    refine exec_seq (exec_decl (eval_sha256 (by js_eval) (by js_eval_with [eval_encodeAdrsCompressed]) hcatLen)) ?_
    js_straight
  · simp only [hf] at hts
    ts_step hts ea hea; ts_step hts cat hcat; cases hts
    have hcatLen : cat.length ≤ 2 ^ 48 := by
      rw [tsBytesConcat_len hcat]; simp [encodeAdrs_len hea]; omega
    refine exec_seq_ret (exec_if_true (eval_family_eq_shake_shake (by js_eval) hf) ?_)
    exact exec_seq_ret (exec_ret (eval_shake256 (by js_eval) (by js_eval_with [eval_encodeAdrs]) (by js_eval) hcatLen (by omega)))

theorem hashH_runsTo (p : Parameters) (hpB : ParamsBounds p) (pkSeed : Bytes) (adrs : Adrs) (msg out : Bytes)
    (hpk : pkSeed.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.hashH verifiedPrimitives p pkSeed adrs msg = .ok out) :
    RunsTo distProgram distGlobals "hashH"
      [verifiedPrimsJS, encParams p, .bytes pkSeed, encAdrs adrs, .bytes msg] (.bytes out) := by
  unfold Generated.Core.hashH at hts
  have hnLe := hpB.n_le
  have hnS : p.n ≤ MAX_SAFE := by unfold MAX_SAFE; omega
  apply runsTo_intro (f := fn_hashH) rfl rfl; dsimp only [fn_hashH]
  cases hf : p.family
  · simp only [hf] at hts
    refine exec_seq (exec_if_false (eval_family_eq_shake_sha2 (by js_eval) hf) exec_nil) ?_
    by_cases h16 : p.n = 16
    · simp only [show (p.n == 16) = true by simp [h16], ↓reduceIte] at hts
      ts_step hts pad hpad; ts_step hts z hz; ts_step hts ea hea; ts_step hts cat hcat
      have hcatLen : cat.length ≤ 2 ^ 49 := by
        rw [tsBytesConcat_len hcat]; simp [tsZeroBytes_len hz, encodeAdrsCompressed_len hea]
        unfold tsSub at hpad; split at hpad <;> cases hpad; omega
      refine exec_seq_ret (exec_if_true (by rw [show true = (p.n == 16) by simp [h16]]; js_eval) ?_)
      refine exec_seq (exec_decl (eval_sha256 (by js_eval) (by js_eval_with [eval_encodeAdrsCompressed]) hcatLen)) ?_
      js_straight
    · have h16f : (p.n == 16) = false := beq_false_of_ne h16
      simp only [h16f, Bool.false_eq_true, ↓reduceIte] at hts
      ts_step hts pad hpad; ts_step hts z hz; ts_step hts ea hea; ts_step hts cat hcat
      have hcatLen : cat.length ≤ 2 ^ 49 := by
        rw [tsBytesConcat_len hcat]; simp [tsZeroBytes_len hz, encodeAdrsCompressed_len hea]
        unfold tsSub at hpad; split at hpad <;> cases hpad; omega
      refine exec_seq (exec_if_false (by rw [← h16f]; js_eval) exec_nil) ?_
      refine exec_seq (exec_decl (eval_sha512 (by js_eval) (by js_eval_with [eval_encodeAdrsCompressed]) hcatLen)) ?_
      js_straight
  · simp only [hf] at hts
    ts_step hts ea hea; ts_step hts cat hcat; cases hts
    have hcatLen : cat.length ≤ 2 ^ 48 := by
      rw [tsBytesConcat_len hcat]; simp [encodeAdrs_len hea]; omega
    refine exec_seq_ret (exec_if_true (eval_family_eq_shake_shake (by js_eval) hf) ?_)
    exact exec_seq_ret (exec_ret (eval_shake256 (by js_eval) (by js_eval_with [eval_encodeAdrs]) (by js_eval) hcatLen (by omega)))

theorem hashT_runsTo (p : Parameters) (hpB : ParamsBounds p) (pkSeed : Bytes) (adrs : Adrs) (msg out : Bytes)
    (hpk : pkSeed.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.hashT verifiedPrimitives p pkSeed adrs msg = .ok out) :
    RunsTo distProgram distGlobals "hashT"
      [verifiedPrimsJS, encParams p, .bytes pkSeed, encAdrs adrs, .bytes msg] (.bytes out) := by
  unfold Generated.Core.hashT at hts
  have hnLe := hpB.n_le
  have hnS : p.n ≤ MAX_SAFE := by unfold MAX_SAFE; omega
  apply runsTo_intro (f := fn_hashT) rfl rfl; dsimp only [fn_hashT]
  cases hf : p.family
  · simp only [hf] at hts
    refine exec_seq (exec_if_false (eval_family_eq_shake_sha2 (by js_eval) hf) exec_nil) ?_
    by_cases h16 : p.n = 16
    · simp only [show (p.n == 16) = true by simp [h16], ↓reduceIte] at hts
      ts_step hts pad hpad; ts_step hts z hz; ts_step hts ea hea; ts_step hts cat hcat
      have hcatLen : cat.length ≤ 2 ^ 49 := by
        rw [tsBytesConcat_len hcat]; simp [tsZeroBytes_len hz, encodeAdrsCompressed_len hea]
        unfold tsSub at hpad; split at hpad <;> cases hpad; omega
      refine exec_seq_ret (exec_if_true (by rw [show true = (p.n == 16) by simp [h16]]; js_eval) ?_)
      refine exec_seq (exec_decl (eval_sha256 (by js_eval) (by js_eval_with [eval_encodeAdrsCompressed]) hcatLen)) ?_
      js_straight
    · have h16f : (p.n == 16) = false := beq_false_of_ne h16
      simp only [h16f, Bool.false_eq_true, ↓reduceIte] at hts
      ts_step hts pad hpad; ts_step hts z hz; ts_step hts ea hea; ts_step hts cat hcat
      have hcatLen : cat.length ≤ 2 ^ 49 := by
        rw [tsBytesConcat_len hcat]; simp [tsZeroBytes_len hz, encodeAdrsCompressed_len hea]
        unfold tsSub at hpad; split at hpad <;> cases hpad; omega
      refine exec_seq (exec_if_false (by rw [← h16f]; js_eval) exec_nil) ?_
      refine exec_seq (exec_decl (eval_sha512 (by js_eval) (by js_eval_with [eval_encodeAdrsCompressed]) hcatLen)) ?_
      js_straight
  · simp only [hf] at hts
    ts_step hts ea hea; ts_step hts cat hcat; cases hts
    have hcatLen : cat.length ≤ 2 ^ 48 := by
      rw [tsBytesConcat_len hcat]; simp [encodeAdrs_len hea]; omega
    refine exec_seq_ret (exec_if_true (eval_family_eq_shake_shake (by js_eval) hf) ?_)
    exact exec_seq_ret (exec_ret (eval_shake256 (by js_eval) (by js_eval_with [eval_encodeAdrs]) (by js_eval) hcatLen (by omega)))

theorem hashPRFmsg_runsTo (p : Parameters) (hpB : ParamsBounds p) (skPrf optRand msg out : Bytes)
    (hsk : skPrf.length ≤ 64) (hopt : optRand.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.hashPRFmsg verifiedPrimitives p skPrf optRand msg = .ok out) :
    RunsTo distProgram distGlobals "hashPRFmsg"
      [verifiedPrimsJS, encParams p, .bytes skPrf, .bytes optRand, .bytes msg] (.bytes out) := by
  unfold Generated.Core.hashPRFmsg at hts
  have hnLe := hpB.n_le
  have hnS : p.n ≤ MAX_SAFE := by unfold MAX_SAFE; omega
  apply runsTo_intro (f := fn_hashPRFmsg) rfl rfl; dsimp only [fn_hashPRFmsg]
  cases hf : p.family
  · simp only [hf] at hts
    refine exec_seq (exec_if_false (eval_family_eq_shake_sha2 (by js_eval) hf) exec_nil) ?_
    by_cases h16 : p.n = 16
    · simp only [show (p.n == 16) = true by simp [h16], ↓reduceIte] at hts
      ts_step hts cat hcat
      have hcatLen : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp; omega
      refine exec_seq_ret (exec_if_true (by rw [show true = (p.n == 16) by simp [h16]]; js_eval) ?_)
      refine exec_seq (exec_decl (eval_hmacSha256 (by js_eval) (by js_eval) (by js_eval) (by omega) hcatLen)) ?_
      js_straight
    · have h16f : (p.n == 16) = false := beq_false_of_ne h16
      simp only [h16f, Bool.false_eq_true, ↓reduceIte] at hts
      ts_step hts cat hcat
      have hcatLen : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp; omega
      refine exec_seq (exec_if_false (by rw [← h16f]; js_eval) exec_nil) ?_
      refine exec_seq (exec_decl (eval_hmacSha512 (by js_eval) (by js_eval) (by js_eval) (by omega) hcatLen)) ?_
      js_straight
  · simp only [hf] at hts
    ts_step hts cat hcat; cases hts
    have hcatLen : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp; omega
    refine exec_seq_ret (exec_if_true (eval_family_eq_shake_shake (by js_eval) hf) ?_)
    exact exec_seq_ret (exec_ret (eval_shake256 (by js_eval) (by js_eval) (by js_eval) hcatLen (by omega)))

theorem mgf1Sha256_runsTo (seed : Bytes) (outLen : Nat) (out : Bytes)
    (hs : seed.length ≤ 2 ^ 48)
    (hts : Generated.Core.mgf1Sha256 verifiedPrimitives seed outLen = .ok out) :
    RunsTo distProgram distGlobals "mgf1Sha256"
      [verifiedPrimsJS, .bytes seed, jsNumOfNat outLen] (.bytes out) := by
  unfold Generated.Core.mgf1Sha256 at hts
  ts_step hts t1 ht1; ts_step hts blocks hblk; ts_step hts chunks hmap; ts_step hts cat hcat
  apply runsTo_intro (f := fn_mgf1Sha256) rfl rfl; dsimp only [fn_mgf1Sha256]
  js_straight
  refine exec_seq_forRange_tsMapRange
    (fun acc e => envLookup e "prim" = some verifiedPrimsJS ∧
                  envLookup e "seed" = some (.bytes seed) ∧
                  envLookup e "outLen" = some (jsNumOfNat outLen) ∧
                  envLookup e "chunks" = some (.arr (acc.map JSVal.bytes)))
    (by js_eval) hmap ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro c acc v e hc ⟨hpv, hsd, hol, hch⟩ hstep
    clear hmap
    ts_step hstep tb htb; ts_step hstep ccat hccat; cases hstep
    have hccatLen : ccat.length ≤ 2 ^ 49 := by
      rw [tsBytesConcat_len hccat]; simp [toByte_len htb]; omega
    apply Exists.intro; constructor
    · refine exec_seq (exec_push (eval_sha256 (by js_eval) (by js_eval_with [eval_toByte]) hccatLen) (by js_lookup)) exec_nil
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  intro eFin ⟨_, _, holF, hchF⟩
  js_straight

theorem mgf1Sha512_runsTo (seed : Bytes) (outLen : Nat) (out : Bytes)
    (hs : seed.length ≤ 2 ^ 48)
    (hts : Generated.Core.mgf1Sha512 verifiedPrimitives seed outLen = .ok out) :
    RunsTo distProgram distGlobals "mgf1Sha512"
      [verifiedPrimsJS, .bytes seed, jsNumOfNat outLen] (.bytes out) := by
  unfold Generated.Core.mgf1Sha512 at hts
  ts_step hts t1 ht1; ts_step hts blocks hblk; ts_step hts chunks hmap; ts_step hts cat hcat
  apply runsTo_intro (f := fn_mgf1Sha512) rfl rfl; dsimp only [fn_mgf1Sha512]
  js_straight
  refine exec_seq_forRange_tsMapRange
    (fun acc e => envLookup e "prim" = some verifiedPrimsJS ∧
                  envLookup e "seed" = some (.bytes seed) ∧
                  envLookup e "outLen" = some (jsNumOfNat outLen) ∧
                  envLookup e "chunks" = some (.arr (acc.map JSVal.bytes)))
    (by js_eval) hmap ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro c acc v e hc ⟨hpv, hsd, hol, hch⟩ hstep
    clear hmap
    ts_step hstep tb htb; ts_step hstep ccat hccat; cases hstep
    have hccatLen : ccat.length ≤ 2 ^ 49 := by
      rw [tsBytesConcat_len hccat]; simp [toByte_len htb]; omega
    apply Exists.intro; constructor
    · refine exec_seq (exec_push (eval_sha512 (by js_eval) (by js_eval_with [eval_toByte]) hccatLen) (by js_lookup)) exec_nil
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  intro eFin ⟨_, _, holF, hchF⟩
  js_straight

theorem hashHmsg_runsTo (p : Parameters) (hpB : ParamsBounds p) (r pkSeed pkRoot msg out : Bytes)
    (hr : r.length ≤ 64) (hpk : pkSeed.length ≤ 64) (hroot : pkRoot.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.hashHmsg verifiedPrimitives p r pkSeed pkRoot msg = .ok out) :
    RunsTo distProgram distGlobals "hashHmsg"
      [verifiedPrimsJS, encParams p, .bytes r, .bytes pkSeed, .bytes pkRoot, .bytes msg] (.bytes out) := by
  unfold Generated.Core.hashHmsg at hts
  have hnLe := hpB.n_le; have hmLe := hpB.m_le
  have hnS : p.n ≤ MAX_SAFE := by unfold MAX_SAFE; omega
  apply runsTo_intro (f := fn_hashHmsg) rfl rfl; dsimp only [fn_hashHmsg]
  cases hf : p.family
  · simp only [hf] at hts
    refine exec_seq (exec_if_false (eval_family_eq_shake_sha2 (by js_eval) hf) exec_nil) ?_
    by_cases h16 : p.n = 16
    · simp only [show (p.n == 16) = true by simp [h16], ↓reduceIte] at hts
      ts_step hts cat1 hcat1; ts_step hts cat2 hcat2
      have hcat1Len : cat1.length ≤ 2 ^ 49 := by rw [tsBytesConcat_len hcat1]; simp; omega
      have hinnerLen : (verifiedPrimitives.sha256 cat1).length = 32 := by
        rw [verified_sha256 cat1 hcat1Len]; exact Proofs.Hashes.sha256_length cat1
      have hcat2Len : cat2.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat2]; simp [hinnerLen]; omega
      refine exec_seq_ret (exec_if_true (by rw [show true = (p.n == 16) by simp [h16]]; js_eval) ?_)
      refine exec_seq (exec_decl (eval_sha256 (by js_eval) (by js_eval) hcat1Len)) ?_
      exact exec_seq_ret (exec_ret (eval_call_fn (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil))) rfl (mgf1Sha256_runsTo cat2 p.m out hcat2Len hts)))
    · have h16f : (p.n == 16) = false := beq_false_of_ne h16
      simp only [h16f, Bool.false_eq_true, ↓reduceIte] at hts
      ts_step hts cat1 hcat1; ts_step hts cat2 hcat2
      have hcat1Len : cat1.length ≤ 2 ^ 49 := by rw [tsBytesConcat_len hcat1]; simp; omega
      have hinnerLen : (verifiedPrimitives.sha512 cat1).length = 64 := by
        rw [verified_sha512 cat1 hcat1Len]; exact Proofs.Hashes.sha512_length cat1
      have hcat2Len : cat2.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat2]; simp [hinnerLen]; omega
      refine exec_seq (exec_if_false (by rw [← h16f]; js_eval) exec_nil) ?_
      refine exec_seq (exec_decl (eval_sha512 (by js_eval) (by js_eval) hcat1Len)) ?_
      exact exec_seq_ret (exec_ret (eval_call_fn (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil))) rfl (mgf1Sha512_runsTo cat2 p.m out hcat2Len hts)))
  · simp only [hf] at hts
    ts_step hts cat hcat; cases hts
    have hcatLen : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp; omega
    refine exec_seq_ret (exec_if_true (eval_family_eq_shake_shake (by js_eval) hf) ?_)
    exact exec_seq_ret (exec_ret (eval_shake256 (by js_eval) (by js_eval) (by js_eval) hcatLen (by omega)))

/-! ## Part 2: WOTS+, XMSS, Hypertree -/

private theorem eval_hashF {env e1 e2 e3 e4 e5 p pkSeed adrs msg out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes pkSeed))
    (h4 : EvalTo distProgram distGlobals env e4 (encAdrs adrs))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes msg))
    (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.hashF verifiedPrimitives p pkSeed adrs msg = .ok out) :
    EvalTo distProgram distGlobals env (.call "hashF" [e1, e2, e3, e4, e5]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 evalList_nil)))))
    rfl (hashF_runsTo p hpB pkSeed adrs msg out hpk hm hts)

private theorem eval_hashPRF {env e1 e2 e3 e4 e5 p pkSeed skSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes pkSeed))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes skSeed))
    (h5 : EvalTo distProgram distGlobals env e5 (encAdrs adrs))
    (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64) (hsk : skSeed.length ≤ 64)
    (hts : Generated.Core.hashPRF verifiedPrimitives p pkSeed skSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "hashPRF" [e1, e2, e3, e4, e5]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 evalList_nil)))))
    rfl (hashPRF_runsTo p hpB pkSeed skSeed adrs out hpk hsk hts)

private theorem eval_hashH {env e1 e2 e3 e4 e5 p pkSeed adrs msg out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes pkSeed))
    (h4 : EvalTo distProgram distGlobals env e4 (encAdrs adrs))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes msg))
    (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.hashH verifiedPrimitives p pkSeed adrs msg = .ok out) :
    EvalTo distProgram distGlobals env (.call "hashH" [e1, e2, e3, e4, e5]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 evalList_nil)))))
    rfl (hashH_runsTo p hpB pkSeed adrs msg out hpk hm hts)

private theorem eval_hashT {env e1 e2 e3 e4 e5 p pkSeed adrs msg out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes pkSeed))
    (h4 : EvalTo distProgram distGlobals env e4 (encAdrs adrs))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes msg))
    (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.hashT verifiedPrimitives p pkSeed adrs msg = .ok out) :
    EvalTo distProgram distGlobals env (.call "hashT" [e1, e2, e3, e4, e5]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 evalList_nil)))))
    rfl (hashT_runsTo p hpB pkSeed adrs msg out hpk hm hts)

private theorem eval_hashPRFmsg {env e1 e2 e3 e4 e5 p skPrf optRand msg out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes skPrf))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes optRand))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes msg))
    (hpB : ParamsBounds p) (hsk : skPrf.length ≤ 64) (hopt : optRand.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.hashPRFmsg verifiedPrimitives p skPrf optRand msg = .ok out) :
    EvalTo distProgram distGlobals env (.call "hashPRFmsg" [e1, e2, e3, e4, e5]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 evalList_nil)))))
    rfl (hashPRFmsg_runsTo p hpB skPrf optRand msg out hsk hopt hm hts)

private theorem eval_hashHmsg {env e1 e2 e3 e4 e5 e6 p r pkSeed pkRoot msg out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes r))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes pkSeed))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes pkRoot))
    (h6 : EvalTo distProgram distGlobals env e6 (.bytes msg))
    (hpB : ParamsBounds p) (hr : r.length ≤ 64) (hpk : pkSeed.length ≤ 64) (hroot : pkRoot.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.hashHmsg verifiedPrimitives p r pkSeed pkRoot msg = .ok out) :
    EvalTo distProgram distGlobals env (.call "hashHmsg" [e1, e2, e3, e4, e5, e6]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 evalList_nil))))))
    rfl (hashHmsg_runsTo p hpB r pkSeed pkRoot msg out hr hpk hroot hm hts)

/-! ### Length and bound lemmas -/

theorem block_len {p bytes idx out} (h : Generated.Core.block p bytes idx = .ok out) : out.length = p.n := by
  unfold Generated.Core.block at h
  ts_step h start hstart; ts_step h end_ hend
  rw [tsBytesSlice_len h]
  unfold tsAdd at hend; split at hend <;> cases hend; omega

theorem hashF_len {p pkSeed adrs msg out} (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (h : Generated.Core.hashF verifiedPrimitives p pkSeed adrs msg = .ok out) : out.length = p.n := by
  unfold Generated.Core.hashF at h; have hnLe := hpB.n_le
  cases hf : p.family <;> simp only [hf] at h
  · ts_step h pad hpad; ts_step h ea hea; ts_step h cat hcat
    rw [tsBytesSlice_len h]; omega
  · ts_step h ea hea; ts_step h cat hcat; cases h
    have hcatLen : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp [encodeAdrs_len hea]; omega
    rw [verified_shake256 cat p.n hcatLen (by omega)]; exact Spec.shake256_length cat p.n

theorem hashPRF_len {p pkSeed skSeed adrs out} (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64) (hsk : skSeed.length ≤ 64)
    (h : Generated.Core.hashPRF verifiedPrimitives p pkSeed skSeed adrs = .ok out) : out.length = p.n := by
  unfold Generated.Core.hashPRF at h; have hnLe := hpB.n_le
  cases hf : p.family <;> simp only [hf] at h
  · ts_step h pad hpad; ts_step h ea hea; ts_step h cat hcat
    rw [tsBytesSlice_len h]; omega
  · ts_step h ea hea; ts_step h cat hcat; cases h
    have hcatLen : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp [encodeAdrs_len hea]; omega
    rw [verified_shake256 cat p.n hcatLen (by omega)]; exact Spec.shake256_length cat p.n

theorem hashH_len {p pkSeed adrs msg out} (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (h : Generated.Core.hashH verifiedPrimitives p pkSeed adrs msg = .ok out) : out.length = p.n := by
  unfold Generated.Core.hashH at h; have hnLe := hpB.n_le
  cases hf : p.family <;> simp only [hf] at h
  · by_cases h16 : p.n = 16
    · simp only [show (p.n == 16) = true by simp [h16], ↓reduceIte] at h
      ts_step h pad hpad; ts_step h ea hea; ts_step h cat hcat; rw [tsBytesSlice_len h]; omega
    · simp only [beq_false_of_ne h16, Bool.false_eq_true, ↓reduceIte] at h
      ts_step h pad hpad; ts_step h ea hea; ts_step h cat hcat; rw [tsBytesSlice_len h]; omega
  · ts_step h ea hea; ts_step h cat hcat; cases h
    have hcatLen : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp [encodeAdrs_len hea]; omega
    rw [verified_shake256 cat p.n hcatLen (by omega)]; exact Spec.shake256_length cat p.n

theorem hashT_len {p pkSeed adrs msg out} (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64) (hm : msg.length ≤ 2 ^ 47)
    (h : Generated.Core.hashT verifiedPrimitives p pkSeed adrs msg = .ok out) : out.length = p.n := by
  unfold Generated.Core.hashT at h; have hnLe := hpB.n_le
  cases hf : p.family <;> simp only [hf] at h
  · by_cases h16 : p.n = 16
    · simp only [show (p.n == 16) = true by simp [h16], ↓reduceIte] at h
      ts_step h pad hpad; ts_step h ea hea; ts_step h cat hcat; rw [tsBytesSlice_len h]; omega
    · simp only [beq_false_of_ne h16, Bool.false_eq_true, ↓reduceIte] at h
      ts_step h pad hpad; ts_step h ea hea; ts_step h cat hcat; rw [tsBytesSlice_len h]; omega
  · ts_step h ea hea; ts_step h cat hcat; cases h
    have hcatLen : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp [encodeAdrs_len hea]; omega
    rw [verified_shake256 cat p.n hcatLen (by omega)]; exact Spec.shake256_length cat p.n

theorem hashPRFmsg_len {p skPrf optRand msg out} (hpB : ParamsBounds p) (hsk : skPrf.length ≤ 64) (hopt : optRand.length ≤ 64)
    (hm : msg.length ≤ 2 ^ 47) (h : Generated.Core.hashPRFmsg verifiedPrimitives p skPrf optRand msg = .ok out) : out.length = p.n := by
  unfold Generated.Core.hashPRFmsg at h; have hnLe := hpB.n_le
  cases hf : p.family <;> simp only [hf] at h
  · by_cases h16 : p.n = 16
    · simp only [show (p.n == 16) = true by simp [h16], ↓reduceIte] at h
      ts_step h cat hcat; rw [tsBytesSlice_len h]; omega
    · simp only [beq_false_of_ne h16, Bool.false_eq_true, ↓reduceIte] at h
      ts_step h cat hcat; rw [tsBytesSlice_len h]; omega
  · ts_step h cat hcat; cases h
    have hcatLen : cat.length ≤ 2 ^ 48 := by rw [tsBytesConcat_len hcat]; simp; omega
    rw [verified_shake256 cat p.n hcatLen (by omega)]; exact Spec.shake256_length cat p.n

private theorem sh_lt_of_ushr {idx j sh : Nat} (hidx : idx < 2 ^ 31) (h : tsUshr32 idx j = .ok sh) : sh < I32_HALF := by
  unfold tsUshr32 at h; split at h <;> cases h
  have hle : idx >>> j ≤ idx := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  unfold I32_HALF; omega

private theorem tsBigAnd_mask_lt {x k : Nat} (hk : k < 31) :
    (x &&& (2 ^ k - 1)) < 2 ^ 31 := by
  have hmod : x &&& (2 ^ k - 1) = x % 2 ^ k := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [hmod]
  have hlt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  omega


private theorem tsForRange_inv {α : Type} {n : Nat} {init res : α} {step : α → Nat → TSM α}
    (P : α → Prop) (h : tsForRange n init step = .ok res)
    (hinit : P init) (hstep : ∀ i st st', i < n → P st → step st i = .ok st' → P st') : P res := by
  unfold tsForRange at h; split at h
  · have hgo : ∀ rem idx st, idx + rem = n → P st → tsForRangeGo step idx rem st = .ok res → P res := by
      intro rem; induction rem with
      | zero => intro idx st _ hp hr; unfold tsForRangeGo at hr; cases hr; exact hp
      | succ rem ih =>
        intro idx st hsum hp hr; unfold tsForRangeGo at hr
        rcases bind_ok_ts hr with ⟨st', hst', hr⟩
        exact ih (idx + 1) st' (by omega) (hstep idx st st' (by omega) hp hst') hr
    exact hgo n 0 init (Nat.zero_add n) hinit h
  · cases h

private theorem tsMapRange_forall {α : Type} {n : Nat} {step : Nat → TSM α} {res : List α} {P : α → Prop}
    (h : tsMapRange n step = .ok res)
    (hstep : ∀ i v, i < n → step i = .ok v → P v) : ∀ v ∈ res, P v := by
  unfold tsMapRange at h; split at h
  · have hgo : ∀ rem idx xs, idx + rem = n → tsMapRangeGo step idx rem = .ok xs → ∀ v ∈ xs, P v := by
      intro rem; induction rem with
      | zero => intro idx xs _ hr; unfold tsMapRangeGo at hr; cases hr; simp
      | succ rem ih =>
        intro idx xs hsum hr; unfold tsMapRangeGo at hr
        rcases bind_ok_ts hr with ⟨v, hv, hr⟩
        rcases bind_ok_ts hr with ⟨vs, hvs, hr⟩; cases hr
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hstep idx _ (by omega) hv
        · exact ih (idx + 1) vs (by omega) hvs x hx
    exact hgo n 0 res (Nat.zero_add n) h
  · cases h

private theorem sum_length_le_of_forall {xs : List Bytes} {B : Nat}
    (h : ∀ b ∈ xs, b.length ≤ B) : (xs.map List.length).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun b hb => h b (by simp [hb]))
    simp [Nat.succ_mul]; omega

private theorem mem_of_tsArrGet {xs : List Nat} {i v : Nat} (h : tsArrGet xs i = .ok v) : v ∈ xs := by
  unfold tsArrGet at h; split at h <;> cases h
  exact List.getElem_mem _

private theorem xor1_lt_i32 {sh sib : Nat} (hsh : sh < I32_HALF) (h : tsBitXor32 sh 1 = .ok sib) :
    sib < I32_HALF := by
  unfold tsBitXor32 at h; split at h <;> cases h
  have : (sh ^^^ 1) < 2 ^ 31 := Nat.xor_lt_two_pow (by unfold I32_HALF at *; omega) (by decide)
  unfold I32_HALF; exact this

private theorem and1_lt_i32 {a r : Nat} (h : tsBitAnd32 a 1 = .ok r) : r < I32_HALF := by
  unfold tsBitAnd32 at h; split at h <;> cases h
  have : (a &&& 1) ≤ 1 := Nat.and_le_right
  unfold I32_HALF; omega

/-! ### WOTS+ functions -/

theorem chain_len {p x start steps pkSeed adrs out} (hpB : ParamsBounds p)
    (hx : x.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.chain verifiedPrimitives p x start steps pkSeed adrs = .ok out) :
    out.length ≤ 64 := by
  unfold Generated.Core.chain at hts
  dsimp only at hts
  have hnLe := hpB.n_le
  exact tsForRange_inv (fun b => b.length ≤ 64) hts hx (fun j st st' _ hst hb => by
    ts_step hb t1 ht1; ts_step hb a2 ha2; ts_step hb r3 hr3; cases hb
    have := hashF_len hpB hpk (by omega) hr3; omega)

theorem chain_runsTo (p : Parameters) (hpB : ParamsBounds p) (x : Bytes) (start steps : Nat) (pkSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hx : x.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.chain verifiedPrimitives p x start steps pkSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "chain"
      [verifiedPrimsJS, encParams p, .bytes x, jsNumOfNat start, jsNumOfNat steps, .bytes pkSeed, encAdrs adrs] (.bytes out) := by
  unfold Generated.Core.chain at hts
  dsimp only at hts
  have hnLe := hpB.n_le
  apply runsTo_intro (f := fn_chain) rfl rfl; dsimp only [fn_chain]
  js_straight
  let Inv : Bytes → Env → Prop := fun tmp e =>
    tmp.length ≤ 64 ∧
    envLookup e "prim" = some verifiedPrimsJS ∧
    envLookup e "p" = some (encParams p) ∧
    envLookup e "start" = some (jsNumOfNat start) ∧
    envLookup e "pkSeed" = some (.bytes pkSeed) ∧
    envLookup e "adrs" = some (encAdrs adrs) ∧
    envLookup e "tmp" = some (.bytes tmp)
  refine exec_seq_forRange_tsForRange (Inv := Inv) (by js_eval) hts
    ⟨hx, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro j tmp tmp' e _ ⟨htmpLen, hpr, hp, hst, hpks, had, htmp⟩ hb
    ts_step hb t1 ht1; ts_step hb a2 ha2; ts_step hb r3 hr3; cases hb
    have htmpLen' : tmp.length ≤ 2 ^ 47 := by omega
    have hnewLen : tmp'.length ≤ 64 := by rw [hashF_len hpB hpk htmpLen' hr3]; omega
    apply Exists.intro; constructor
    · js_straight_with [eval_hashF, eval_withWord3]
    · exact ⟨hnewLen, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro eFin ⟨_, _, _, _, _, _, htmp⟩
    js_straight

private theorem eval_chain {env e1 e2 e3 e4 e5 e6 e7 p x start steps pkSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes x))
    (h4 : EvalTo distProgram distGlobals env e4 (jsNumOfNat start))
    (h5 : EvalTo distProgram distGlobals env e5 (jsNumOfNat steps))
    (h6 : EvalTo distProgram distGlobals env e6 (.bytes pkSeed))
    (h7 : EvalTo distProgram distGlobals env e7 (encAdrs adrs))
    (hpB : ParamsBounds p) (hx : x.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.chain verifiedPrimitives p x start steps pkSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "chain" [e1, e2, e3, e4, e5, e6, e7]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 evalList_nil)))))))
    rfl (chain_runsTo p hpB x start steps pkSeed adrs out hx hpk hts)

theorem wotsDigits_runsTo (p : Parameters) (hpB : ParamsBounds p) (msg : Bytes) (out : List Nat)
    (hts : Generated.Core.wotsDigits p msg = .ok out) :
    RunsTo distProgram distGlobals "wotsDigits"
      [encParams p, .bytes msg] (.arr (out.map jsNumOfNat)) := by
  have hlgwLt : p.lgw < 31 := by have := hpB.lgw_le; omega
  unfold Generated.Core.wotsDigits at hts
  ts_step hts digits hdig; ts_step hts csumF hloop
  ts_unwrap hts; ts_dedup
  apply runsTo_intro (f := fn_wotsDigits) rfl rfl; dsimp only [fn_wotsDigits]
  js_straight_with [eval_base2b]
  let Inv : Nat → Env → Prop := fun csum e =>
    envLookup e "p" = some (encParams p) ∧
    envLookup e "digits" = some (.arr (digits.map jsNumOfNat)) ∧
    envLookup e "csum" = some (jsNumOfNat csum)
  refine exec_seq_forRange_tsForRange (Inv := Inv) (by js_eval) hloop
    ⟨by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro i csum csum' e hi ⟨hp, hdg, hcs⟩ hb
    have := hpB.len1_le
    ts_unwrap hb
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by js_lookup, by js_lookup⟩
  · intro eFin ⟨hp, hdg, hcs⟩
    rw [List.map_append]
    js_straight_with [eval_toByte, eval_base2b]

private theorem eval_wotsDigits {env e1 e2 p msg out}
    (h1 : EvalTo distProgram distGlobals env e1 (encParams p))
    (h2 : EvalTo distProgram distGlobals env e2 (.bytes msg))
    (hpB : ParamsBounds p)
    (hts : Generated.Core.wotsDigits p msg = .ok out) :
    EvalTo distProgram distGlobals env (.call "wotsDigits" [e1, e2]) (.arr (out.map jsNumOfNat)) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (wotsDigits_runsTo p hpB msg out hts)

theorem wotsSkAdrs_runsTo (adrs out : Adrs)
    (hts : Generated.Core.wotsSkAdrs adrs = .ok out) :
    RunsTo distProgram distGlobals "wotsSkAdrs" [encAdrs adrs] (encAdrs out) := by
  unfold Generated.Core.wotsSkAdrs at hts; ts_unwrap hts
  apply runsTo_intro (f := fn_wotsSkAdrs) rfl rfl; dsimp only [fn_wotsSkAdrs]
  js_straight_with [eval_setTypeAndClear, eval_withKeypair]

private theorem eval_wotsSkAdrs {env e1 a out}
    (h1 : EvalTo distProgram distGlobals env e1 (encAdrs a))
    (hts : Generated.Core.wotsSkAdrs a = .ok out) :
    EvalTo distProgram distGlobals env (.call "wotsSkAdrs" [e1]) (encAdrs out) :=
  eval_call_fn (evalList_cons h1 evalList_nil) rfl (wotsSkAdrs_runsTo a out hts)

theorem wotsPkAdrs_runsTo (adrs out : Adrs)
    (hts : Generated.Core.wotsPkAdrs adrs = .ok out) :
    RunsTo distProgram distGlobals "wotsPkAdrs" [encAdrs adrs] (encAdrs out) := by
  unfold Generated.Core.wotsPkAdrs at hts; ts_unwrap hts
  apply runsTo_intro (f := fn_wotsPkAdrs) rfl rfl; dsimp only [fn_wotsPkAdrs]
  js_straight_with [eval_setTypeAndClear, eval_withKeypair]

private theorem eval_wotsPkAdrs {env e1 a out}
    (h1 : EvalTo distProgram distGlobals env e1 (encAdrs a))
    (hts : Generated.Core.wotsPkAdrs a = .ok out) :
    EvalTo distProgram distGlobals env (.call "wotsPkAdrs" [e1]) (encAdrs out) :=
  eval_call_fn (evalList_cons h1 evalList_nil) rfl (wotsPkAdrs_runsTo a out hts)

theorem wotsPkGen_len {p skSeed pkSeed adrs out} (hpB : ParamsBounds p)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.wotsPkGen verifiedPrimitives p skSeed pkSeed adrs = .ok out) : out.length = p.n := by
  unfold Generated.Core.wotsPkGen at hts
  ts_step hts skBase hskBase; ts_step hts chunksF hloop
  ts_step hts pkAdrs hpkAdrs; ts_step hts cat hcat
  have hnLe := hpB.n_le; have hlenLe := hpB.len_le
  have hall : ∀ b ∈ chunksF, b.length ≤ 64 := tsMapRange_forall hloop (fun i v _ hb => by
    ts_step hb a2 ha2; ts_step hb sk hsk'; ts_step hb t4 ht4; ts_step hb a5 ha5
    have hskLen : sk.length ≤ 64 := by rw [hashPRF_len hpB hpk hsk hsk']; omega
    exact chain_len hpB hskLen hpk hb)
  have hcatLen : cat.length ≤ 2 ^ 47 := by
    rw [tsBytesConcat_len hcat]
    have := sum_length_le_of_forall hall
    rw [tsMapRange_len hloop] at this; omega
  exact hashT_len hpB hpk hcatLen hts

theorem wotsPkGen_runsTo (p : Parameters) (hpB : ParamsBounds p) (skSeed pkSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.wotsPkGen verifiedPrimitives p skSeed pkSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "wotsPkGen"
      [verifiedPrimsJS, encParams p, .bytes skSeed, .bytes pkSeed, encAdrs adrs] (.bytes out) := by
  unfold Generated.Core.wotsPkGen at hts
  ts_step hts skBase hskBase; ts_step hts chunksF hloop
  ts_step hts pkAdrs hpkAdrs; ts_step hts cat hcat
  have hnLe := hpB.n_le; have hlenLe := hpB.len_le
  have hall : ∀ b ∈ chunksF, b.length ≤ 64 := tsMapRange_forall hloop (fun i v _ hb => by
    ts_step hb a2 ha2; ts_step hb sk hsk'; ts_step hb t4 ht4; ts_step hb a5 ha5
    have hskLen : sk.length ≤ 64 := by rw [hashPRF_len hpB hpk hsk hsk']; omega
    exact chain_len hpB hskLen hpk hb)
  have hcatLen : cat.length ≤ 2 ^ 47 := by
    rw [tsBytesConcat_len hcat]
    have := sum_length_le_of_forall hall
    rw [tsMapRange_len hloop] at this; omega
  apply runsTo_intro (f := fn_wotsPkGen) rfl rfl; dsimp only [fn_wotsPkGen]
  js_straight_with [eval_wotsSkAdrs]
  let Inv : List Bytes → Env → Prop := fun ch e =>
    envLookup e "prim" = some verifiedPrimsJS ∧
    envLookup e "p" = some (encParams p) ∧
    envLookup e "skSeed" = some (.bytes skSeed) ∧
    envLookup e "pkSeed" = some (.bytes pkSeed) ∧
    envLookup e "adrs" = some (encAdrs adrs) ∧
    envLookup e "skBase" = some (encAdrs skBase) ∧
    envLookup e "chunks" = some (.arr (ch.map JSVal.bytes))
  refine exec_seq_forRange_tsMapRange (Inv := Inv) (by js_eval) hloop
    ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro i ch v e hi ⟨hpr, hp, hsks, hpks, had, hskb, hch⟩ hb
    have := hpB.len_le
    ts_step hb a2 ha2; ts_step hb sk hsk'; ts_step hb t4 ht4; ts_step hb a5 ha5
    have hskLen : sk.length ≤ 64 := by rw [hashPRF_len hpB hpk hsk hsk']; omega
    apply Exists.intro; constructor
    · js_straight_with [eval_withWord2, eval_hashPRF, eval_chain]
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  · intro eFin ⟨hpr, hp, hsks, hpks, had, hskb, hch⟩
    js_straight_with [eval_wotsPkAdrs, eval_hashT]

private theorem eval_wotsPkGen {env e1 e2 e3 e4 e5 p skSeed pkSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes skSeed))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes pkSeed))
    (h5 : EvalTo distProgram distGlobals env e5 (encAdrs adrs))
    (hpB : ParamsBounds p) (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.wotsPkGen verifiedPrimitives p skSeed pkSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "wotsPkGen" [e1, e2, e3, e4, e5]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 evalList_nil)))))
    rfl (wotsPkGen_runsTo p hpB skSeed pkSeed adrs out hsk hpk hts)

theorem wotsSign_runsTo (p : Parameters) (hpB : ParamsBounds p) (msg skSeed pkSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.wotsSign verifiedPrimitives p msg skSeed pkSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "wotsSign"
      [verifiedPrimsJS, encParams p, .bytes msg, .bytes skSeed, .bytes pkSeed, encAdrs adrs] (.bytes out) := by
  unfold Generated.Core.wotsSign at hts
  ts_step hts digits hdig; ts_step hts skBase hskBase; ts_step hts chunksF hloop
  have hnLe := hpB.n_le
  apply runsTo_intro (f := fn_wotsSign) rfl rfl; dsimp only [fn_wotsSign]
  js_straight_with [eval_wotsDigits, eval_wotsSkAdrs]
  let Inv : List Bytes → Env → Prop := fun ch e =>
    envLookup e "prim" = some verifiedPrimsJS ∧
    envLookup e "p" = some (encParams p) ∧
    envLookup e "digits" = some (.arr (digits.map jsNumOfNat)) ∧
    envLookup e "skSeed" = some (.bytes skSeed) ∧
    envLookup e "pkSeed" = some (.bytes pkSeed) ∧
    envLookup e "adrs" = some (encAdrs adrs) ∧
    envLookup e "skBase" = some (encAdrs skBase) ∧
    envLookup e "chunks" = some (.arr (ch.map JSVal.bytes))
  refine exec_seq_forRange_tsMapRange (Inv := Inv) (by js_eval) hloop
    ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro i ch v e hi ⟨hpr, hp, hdg, hsks, hpks, had, hskb, hch⟩ hb
    have := hpB.len_le
    ts_step hb a3 ha3; ts_step hb sk hsk'; ts_step hb el5 hel5; ts_step hb a6 ha6
    have hskLen : sk.length ≤ 64 := by rw [hashPRF_len hpB hpk hsk hsk']; omega
    apply Exists.intro; constructor
    · js_straight_with [eval_withWord2, eval_hashPRF, eval_chain]
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  · intro eFin ⟨_, _, _, _, _, _, _, hch⟩
    js_straight

private theorem eval_wotsSign {env e1 e2 e3 e4 e5 e6 p msg skSeed pkSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes msg))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes skSeed))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes pkSeed))
    (h6 : EvalTo distProgram distGlobals env e6 (encAdrs adrs))
    (hpB : ParamsBounds p) (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.wotsSign verifiedPrimitives p msg skSeed pkSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "wotsSign" [e1, e2, e3, e4, e5, e6]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 evalList_nil))))))
    rfl (wotsSign_runsTo p hpB msg skSeed pkSeed adrs out hsk hpk hts)

theorem wotsPkFromSig_len {p sig msg pkSeed adrs out} (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.wotsPkFromSig verifiedPrimitives p sig msg pkSeed adrs = .ok out) : out.length = p.n := by
  unfold Generated.Core.wotsPkFromSig at hts
  ts_step hts digits hdig; ts_step hts chunksF hloop
  ts_step hts pkAdrs hpkAdrs; ts_step hts cat hcat
  have hnLe := hpB.n_le; have hlenLe := hpB.len_le
  have hall : ∀ b ∈ chunksF, b.length ≤ 64 := tsMapRange_forall hloop (fun i v _ hb => by
    ts_step hb d hd; ts_step hb blk hblk; ts_step hb t4 ht4; ts_step hb t5 ht5; ts_step hb a6 ha6
    have hblkLen : blk.length ≤ 64 := by rw [block_len hblk]; omega
    exact chain_len hpB hblkLen hpk hb)
  have hcatLen : cat.length ≤ 2 ^ 47 := by
    rw [tsBytesConcat_len hcat]
    have := sum_length_le_of_forall hall
    rw [tsMapRange_len hloop] at this; omega
  exact hashT_len hpB hpk hcatLen hts

theorem wotsPkFromSig_runsTo (p : Parameters) (hpB : ParamsBounds p) (sig msg pkSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.wotsPkFromSig verifiedPrimitives p sig msg pkSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "wotsPkFromSig"
      [verifiedPrimsJS, encParams p, .bytes sig, .bytes msg, .bytes pkSeed, encAdrs adrs] (.bytes out) := by
  unfold Generated.Core.wotsPkFromSig at hts
  ts_step hts digits hdig; ts_step hts chunksF hloop
  ts_step hts pkAdrs hpkAdrs; ts_step hts cat hcat
  have hnLe := hpB.n_le; have hlenLe := hpB.len_le
  have hall : ∀ b ∈ chunksF, b.length ≤ 64 := tsMapRange_forall hloop (fun i v _ hb => by
    ts_step hb d hd; ts_step hb blk hblk; ts_step hb t4 ht4; ts_step hb t5 ht5; ts_step hb a6 ha6
    have hblkLen : blk.length ≤ 64 := by rw [block_len hblk]; omega
    exact chain_len hpB hblkLen hpk hb)
  have hcatLen : cat.length ≤ 2 ^ 47 := by
    rw [tsBytesConcat_len hcat]
    have := sum_length_le_of_forall hall
    rw [tsMapRange_len hloop] at this; omega
  apply runsTo_intro (f := fn_wotsPkFromSig) rfl rfl; dsimp only [fn_wotsPkFromSig]
  js_straight_with [eval_wotsDigits]
  let Inv : List Bytes → Env → Prop := fun ch e =>
    envLookup e "prim" = some verifiedPrimsJS ∧
    envLookup e "p" = some (encParams p) ∧
    envLookup e "sig" = some (.bytes sig) ∧
    envLookup e "digits" = some (.arr (digits.map jsNumOfNat)) ∧
    envLookup e "pkSeed" = some (.bytes pkSeed) ∧
    envLookup e "adrs" = some (encAdrs adrs) ∧
    envLookup e "chunks" = some (.arr (ch.map JSVal.bytes))
  refine exec_seq_forRange_tsMapRange (Inv := Inv) (by js_eval) hloop
    ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro i ch v e hi ⟨hpr, hp, hsig, hdg, hpks, had, hch⟩ hb
    ts_step hb d hd; ts_step hb blk hblk; ts_step hb t4 ht4; ts_step hb t5 ht5; ts_step hb a6 ha6
    have hblkLen : blk.length ≤ 64 := by rw [block_len hblk]; omega
    apply Exists.intro; constructor
    · js_straight_with [eval_block, eval_withWord2, eval_chain]
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  · intro eFin ⟨hpr, hp, _, _, hpks, had, hch⟩
    js_straight_with [eval_wotsPkAdrs, eval_hashT]

private theorem eval_wotsPkFromSig {env e1 e2 e3 e4 e5 e6 p sig msg pkSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes sig))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes msg))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes pkSeed))
    (h6 : EvalTo distProgram distGlobals env e6 (encAdrs adrs))
    (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.wotsPkFromSig verifiedPrimitives p sig msg pkSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "wotsPkFromSig" [e1, e2, e3, e4, e5, e6]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 evalList_nil))))))
    rfl (wotsPkFromSig_runsTo p hpB sig msg pkSeed adrs out hpk hts)

/-! ### XMSS & climb -/

theorem xmssNode_len {p skSeed index height pkSeed adrs out} (hpB : ParamsBounds p)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.xmssNode verifiedPrimitives p skSeed index height pkSeed adrs = .ok out) :
    out.length = p.n := by
  induction height generalizing index out with
  | zero =>
    unfold Generated.Core.xmssNode at hts
    simp only [beq_self_eq_true, ↓reduceIte] at hts
    ts_step hts a1 ha1; ts_step hts a2 ha2
    exact wotsPkGen_len hpB hsk hpk hts
  | succ h ih =>
    unfold Generated.Core.xmssNode at hts
    simp only [show ((h + 1) == 0) = false by simp, Bool.false_eq_true, ↓reduceIte] at hts
    cases hsub : tsSub (h + 1) 1 with
    | error e => rw [hsub] at hts; cases hts
    | ok hPrev =>
      rw [hsub] at hts
      have hhPrev : hPrev = h := by unfold tsSub at hsub; split at hsub <;> cases hsub; omega
      subst hPrev
      ts_step hts t4 ht4; ts_step hts lnode hlnode
      ts_step hts t6 ht6; ts_step hts t7 ht7; ts_step hts rnode hrnode
      ts_step hts a9 ha9; ts_step hts a10 ha10; ts_step hts treeAdrs hta; ts_step hts cat hcat
      have hlLen : lnode.length = p.n := ih hlnode
      have hrLen : rnode.length = p.n := ih hrnode
      have hnLe := hpB.n_le
      have hcatLen : cat.length ≤ 2 ^ 47 := by rw [tsBytesConcat_len hcat]; simp [hlLen, hrLen]; omega
      exact hashH_len hpB hpk hcatLen hts

theorem xmssNode_runsTo (p : Parameters) (hpB : ParamsBounds p) (skSeed : Bytes) (index height : Nat) (pkSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.xmssNode verifiedPrimitives p skSeed index height pkSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "xmssNode"
      [verifiedPrimsJS, encParams p, .bytes skSeed, jsNumOfNat index, jsNumOfNat height, .bytes pkSeed, encAdrs adrs] (.bytes out) := by
  induction height generalizing index out with
  | zero =>
    unfold Generated.Core.xmssNode at hts
    simp only [beq_self_eq_true, ↓reduceIte] at hts
    ts_step hts a1 ha1; ts_step hts a2 ha2
    apply runsTo_intro (f := fn_xmssNode) rfl rfl; dsimp only [fn_xmssNode]
    refine exec_seq_ret (exec_if_true (by rw [show true = (0 == 0) by rfl]; exact eval_eq_nat (by js_eval) (by js_eval) (by unfold MAX_SAFE; omega) (by unfold MAX_SAFE; omega)) ?_)
    js_straight_with [eval_setTypeAndClear, eval_withKeypair, eval_wotsPkGen]
  | succ h ih =>
    unfold Generated.Core.xmssNode at hts
    simp only [show ((h + 1) == 0) = false by simp, Bool.false_eq_true, ↓reduceIte] at hts
    cases hsub : tsSub (h + 1) 1 with
    | error e => rw [hsub] at hts; cases hts
    | ok hPrev =>
      rw [hsub] at hts
      have hsafeH : h + 1 ≤ MAX_SAFE := by
        unfold tsSub at hsub; split at hsub <;> cases hsub
        unfold MAX_SAFE MAX_SAFE_INT at *; omega
      have hhPrev : hPrev = h := by unfold tsSub at hsub; split at hsub <;> cases hsub; omega
      subst hPrev
      ts_step hts t4 ht4; ts_step hts lnode hlnode
      ts_step hts t6 ht6; ts_step hts t7 ht7; ts_step hts rnode hrnode
      ts_step hts a9 ha9; ts_step hts a10 ha10; ts_step hts treeAdrs hta; ts_step hts cat hcat
      have hlr := ih t4 lnode hlnode
      have hrr := ih t7 rnode hrnode
      have hlLen : lnode.length = p.n := xmssNode_len hpB hsk hpk hlnode
      have hrLen : rnode.length = p.n := xmssNode_len hpB hsk hpk hrnode
      have hnLe := hpB.n_le
      have hcatLen : cat.length ≤ 2 ^ 47 := by rw [tsBytesConcat_len hcat]; simp [hlLen, hrLen]; omega
      have eval_l : ∀ {env e1 e2 e3 e4 e5 e6 e7},
          EvalTo distProgram distGlobals env e1 verifiedPrimsJS →
          EvalTo distProgram distGlobals env e2 (encParams p) →
          EvalTo distProgram distGlobals env e3 (.bytes skSeed) →
          EvalTo distProgram distGlobals env e4 (jsNumOfNat t4) →
          EvalTo distProgram distGlobals env e5 (jsNumOfNat h) →
          EvalTo distProgram distGlobals env e6 (.bytes pkSeed) →
          EvalTo distProgram distGlobals env e7 (encAdrs adrs) →
          EvalTo distProgram distGlobals env (.call "xmssNode" [e1, e2, e3, e4, e5, e6, e7]) (.bytes lnode) :=
        fun h1 h2 h3 h4 h5 h6 h7 =>
          eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 evalList_nil))))))) rfl hlr
      have eval_r : ∀ {env e1 e2 e3 e4 e5 e6 e7},
          EvalTo distProgram distGlobals env e1 verifiedPrimsJS →
          EvalTo distProgram distGlobals env e2 (encParams p) →
          EvalTo distProgram distGlobals env e3 (.bytes skSeed) →
          EvalTo distProgram distGlobals env e4 (jsNumOfNat t7) →
          EvalTo distProgram distGlobals env e5 (jsNumOfNat h) →
          EvalTo distProgram distGlobals env e6 (.bytes pkSeed) →
          EvalTo distProgram distGlobals env e7 (encAdrs adrs) →
          EvalTo distProgram distGlobals env (.call "xmssNode" [e1, e2, e3, e4, e5, e6, e7]) (.bytes rnode) :=
        fun h1 h2 h3 h4 h5 h6 h7 =>
          eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 evalList_nil))))))) rfl hrr
      apply runsTo_intro (f := fn_xmssNode) rfl rfl; dsimp only [fn_xmssNode]
      refine exec_seq (exec_if_false (by
        have hne : ((h + 1) == 0) = false := by simp
        rw [← hne]; exact eval_eq_nat (by js_eval) (by js_eval) hsafeH (by unfold MAX_SAFE; omega)) exec_nil) ?_
      ts_dedup
      apply exec_seq (exec_decl (eval_l (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval)))
      apply exec_seq (exec_decl (eval_r (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval)))
      js_straight_with [eval_setTypeAndClear, eval_withWord2, eval_withWord3, eval_hashH]

private theorem eval_xmssNode {env e1 e2 e3 e4 e5 e6 e7 p skSeed idx h pkSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes skSeed))
    (h4 : EvalTo distProgram distGlobals env e4 (jsNumOfNat idx))
    (h5 : EvalTo distProgram distGlobals env e5 (jsNumOfNat h))
    (h6 : EvalTo distProgram distGlobals env e6 (.bytes pkSeed))
    (h7 : EvalTo distProgram distGlobals env e7 (encAdrs adrs))
    (hpB : ParamsBounds p) (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.xmssNode verifiedPrimitives p skSeed idx h pkSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "xmssNode" [e1, e2, e3, e4, e5, e6, e7]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 evalList_nil)))))))
    rfl (xmssNode_runsTo p hpB skSeed idx h pkSeed adrs out hsk hpk hts)

theorem climb_len {p startNode idx startTreeIdx auth height pkSeed adrs out} (hpB : ParamsBounds p)
    (hsn : startNode.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.climb verifiedPrimitives p startNode idx startTreeIdx auth height pkSeed adrs = .ok out) :
    out.length ≤ 64 := by
  unfold Generated.Core.climb at hts
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨tiF, nodeF⟩, hloop, hts⟩; cases hts
  have hnLe := hpB.n_le
  exact tsForRange_inv (fun s => s.2.length ≤ 64) hloop hsn (fun j ⟨ti, node⟩ ⟨ti', node'⟩ _ hnodeLen hb => by
    ts_step hb sibling hsib; ts_step hb sh hsh; ts_step hb bit hbit
    have hsibLen : sibling.length = p.n := block_len hsib
    by_cases h0 : bit = 0
    · simp only [show (bit == 0) = true by simp [h0], ↓reduceIte] at hb
      ts_step hb ti1 hti1; ts_step hb t5 ht5; ts_step hb a6 ha6; ts_step hb a7 ha7; ts_step hb cat hcat
      ts_step hb n9 hn9; cases hb
      have hcatLen : cat.length ≤ 2 ^ 47 := by dsimp only at hnodeLen; rw [tsBytesConcat_len hcat]; simp [hsibLen]; omega
      rw [hashH_len hpB hpk hcatLen hn9]; omega
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hb
      ts_step hb t10 ht10; ts_step hb ti1 hti1; ts_step hb t12 ht12; ts_step hb a13 ha13; ts_step hb a14 ha14; ts_step hb cat hcat
      ts_step hb n16 hn16; cases hb
      have hcatLen : cat.length ≤ 2 ^ 47 := by dsimp only at hnodeLen; rw [tsBytesConcat_len hcat]; simp [hsibLen]; omega
      rw [hashH_len hpB hpk hcatLen hn16]; omega)

private theorem exec_single {prog globals env s env'} (h : ExecStmtTo prog globals env s (.cont env')) :
    ExecTo prog globals env [s] (.cont env') := exec_seq h exec_nil

private theorem exec_seq_ex {prog globals env s rest env1} {Post : Env → Prop}
    (h1 : ExecStmtTo prog globals env s (.cont env1))
    (h2 : ∃ eOut, ExecTo prog globals env1 rest (.cont eOut) ∧ Post eOut) :
    ∃ eOut, ExecTo prog globals env (s :: rest) (.cont eOut) ∧ Post eOut := by
  rcases h2 with ⟨eOut, ht, hp⟩; exact ⟨eOut, exec_seq h1 ht, hp⟩

private theorem exec_seq_forRange_tsMapRange_ex {α : Type} {prog globals env idxVar bound body rest}
    {n : Nat} {res : List α} {step : Nat → TSM α} {Post : Env → Prop}
    (Inv : List α → Env → Prop)
    (hb : EvalTo prog globals env bound (jsNumOfNat n))
    (hts : tsMapRange n step = .ok res)
    (hinit : Inv [] (envDecl env idxVar (jsNumOfNat 0)))
    (hbody : ∀ (i : Nat) (acc : List α) (v : α) (e : Env), i < n → Inv acc e → step i = .ok v →
      ∃ e', ExecTo prog globals (envSet e idxVar (jsNumOfNat i)) body (.cont e') ∧ Inv (acc ++ [v]) e')
    (hrest : ∀ eFin, Inv res eFin → ∃ eOut, ExecTo prog globals eFin rest (.cont eOut) ∧ Post eOut) :
    ∃ eOut, ExecTo prog globals env (.forRange idxVar bound body :: rest) (.cont eOut) ∧ Post eOut := by
  have ⟨eFin, hfor, hinv⟩ := exec_forRange_tsMapRange Inv hb hts hinit hbody
  have ⟨eOut, htail, hpost⟩ := hrest eFin hinv
  exact ⟨eOut, exec_seq hfor htail, hpost⟩

theorem climb_runsTo (p : Parameters) (hpB : ParamsBounds p) (startNode : Bytes) (idx startTreeIdx : Nat) (auth : Bytes)
    (height : Nat) (pkSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hsn : startNode.length ≤ 64) (hpk : pkSeed.length ≤ 64) (_hidx : idx < 2 ^ 31)
    (hts : Generated.Core.climb verifiedPrimitives p startNode idx startTreeIdx auth height pkSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "climb"
      [verifiedPrimsJS, encParams p, .bytes startNode, jsNumOfNat idx, jsNumOfNat startTreeIdx, .bytes auth, jsNumOfNat height, .bytes pkSeed, encAdrs adrs] (.bytes out) := by
  unfold Generated.Core.climb at hts
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨tiF, nodeF⟩, hloop, hts⟩; cases hts
  have hnLe := hpB.n_le
  apply runsTo_intro (f := fn_climb) rfl rfl; dsimp only [fn_climb]
  js_straight
  let Inv : (Nat × Bytes) → Env → Prop := fun st e =>
    st.2.length ≤ 64 ∧
    envLookup e "prim" = some verifiedPrimsJS ∧
    envLookup e "p" = some (encParams p) ∧
    envLookup e "idx" = some (jsNumOfNat idx) ∧
    envLookup e "auth" = some (.bytes auth) ∧
    envLookup e "pkSeed" = some (.bytes pkSeed) ∧
    envLookup e "adrs" = some (encAdrs adrs) ∧
    envLookup e "ti" = some (jsNumOfNat st.1) ∧
    envLookup e "node" = some (.bytes st.2)
  refine exec_seq_forRange_tsForRange (Inv := Inv) (by js_eval) hloop
    ⟨hsn, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro j ⟨ti, node⟩ ⟨ti', node'⟩ e _ ⟨hnodeLen, hpr, hp, hi, hau, hpks, had, hti, hnd⟩ hb
    ts_step hb sibling hsib; ts_step hb sh hsh; ts_step hb bit hbit
    have hsibLen : sibling.length = p.n := block_len hsib
    have hbitLt : bit < I32_HALF := and1_lt_i32 hbit
    have hbitSafe : bit ≤ MAX_SAFE := by unfold MAX_SAFE I32_HALF at *; omega
    by_cases h0 : bit = 0
    · simp only [show (bit == 0) = true by simp [h0], ↓reduceIte] at hb
      ts_step hb ti1 hti1; ts_step hb t5 ht5; ts_step hb a6 ha6; ts_step hb a7 ha7; ts_step hb cat hcat
      ts_step hb n9 hn9; cases hb
      have hcatLen : cat.length ≤ 2 ^ 47 := by dsimp only at hnodeLen; rw [tsBytesConcat_len hcat]; simp [hsibLen]; omega
      have hnewLen : n9.length ≤ 64 := by rw [hashH_len hpB hpk hcatLen hn9]; omega
      apply Exists.intro; constructor
      · apply exec_seq (exec_decl (by js_eval_with [eval_block]))
        apply exec_single
        apply exec_if_true
        · rw [show true = (bit == 0) by simp [h0]]
          exact eval_eq_nat (by js_eval) (by js_eval) hbitSafe (by unfold MAX_SAFE; omega)
        · js_straight_with [eval_withWord2, eval_withWord3, eval_hashH]
      · dsimp only; exact ⟨hnewLen, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hb
      ts_step hb t10 ht10; ts_step hb ti1 hti1; ts_step hb t12 ht12; ts_step hb a13 ha13; ts_step hb a14 ha14; ts_step hb cat hcat
      ts_step hb n16 hn16; cases hb
      have hcatLen : cat.length ≤ 2 ^ 47 := by dsimp only at hnodeLen; rw [tsBytesConcat_len hcat]; simp [hsibLen]; omega
      have hnewLen : n16.length ≤ 64 := by rw [hashH_len hpB hpk hcatLen hn16]; omega
      apply Exists.intro; constructor
      · apply exec_seq (exec_decl (by js_eval_with [eval_block]))
        apply exec_single
        apply exec_if_false
        · rw [show false = (bit == 0) by exact (beq_false_of_ne h0).symm]
          exact eval_eq_nat (by js_eval) (by js_eval) hbitSafe (by unfold MAX_SAFE; omega)
        · js_straight_with [eval_withWord2, eval_withWord3, eval_hashH]
      · dsimp only; exact ⟨hnewLen, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro eFin ⟨_, _, _, _, _, _, _, _, hnd⟩
    js_straight

private theorem eval_climb {env e1 e2 e3 e4 e5 e6 e7 e8 e9 p sn idx sti auth h pkSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes sn))
    (h4 : EvalTo distProgram distGlobals env e4 (jsNumOfNat idx))
    (h5 : EvalTo distProgram distGlobals env e5 (jsNumOfNat sti))
    (h6 : EvalTo distProgram distGlobals env e6 (.bytes auth))
    (h7 : EvalTo distProgram distGlobals env e7 (jsNumOfNat h))
    (h8 : EvalTo distProgram distGlobals env e8 (.bytes pkSeed))
    (h9 : EvalTo distProgram distGlobals env e9 (encAdrs adrs))
    (hpB : ParamsBounds p) (hsn : sn.length ≤ 64) (hpk : pkSeed.length ≤ 64) (hidx : idx < 2 ^ 31)
    (hts : Generated.Core.climb verifiedPrimitives p sn idx sti auth h pkSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "climb" [e1, e2, e3, e4, e5, e6, e7, e8, e9]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 (evalList_cons h8 (evalList_cons h9 evalList_nil)))))))))
    rfl (climb_runsTo p hpB sn idx sti auth h pkSeed adrs out hsn hpk hidx hts)

theorem xmssSign_runsTo (p : Parameters) (hpB : ParamsBounds p) (msg skSeed : Bytes) (idx : Nat) (pkSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64) (hidx : idx < 2 ^ 31)
    (hts : Generated.Core.xmssSign verifiedPrimitives p msg skSeed idx pkSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "xmssSign"
      [verifiedPrimsJS, encParams p, .bytes msg, .bytes skSeed, jsNumOfNat idx, .bytes pkSeed, encAdrs adrs] (.bytes out) := by
  unfold Generated.Core.xmssSign at hts
  ts_step hts authChunks hloop
  ts_step hts a4 ha4; ts_step hts a5 ha5; ts_step hts wsig hwsig
  ts_step hts authCat hauthCat
  apply runsTo_intro (f := fn_xmssSign) rfl rfl; dsimp only [fn_xmssSign]
  js_straight
  let Inv : List Bytes → Env → Prop := fun ch e =>
    envLookup e "prim" = some verifiedPrimsJS ∧
    envLookup e "p" = some (encParams p) ∧
    envLookup e "msg" = some (.bytes msg) ∧
    envLookup e "skSeed" = some (.bytes skSeed) ∧
    envLookup e "idx" = some (jsNumOfNat idx) ∧
    envLookup e "pkSeed" = some (.bytes pkSeed) ∧
    envLookup e "adrs" = some (encAdrs adrs) ∧
    envLookup e "authChunks" = some (.arr (ch.map JSVal.bytes)) ∧
    envLookup e "WOTS_HASH" = none
  refine exec_seq_forRange_tsMapRange (Inv := Inv) (by js_eval) hloop
    ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none⟩ ?_ ?_
  · intro j ch v e hj ⟨hpr, hp, hm, hsks, hi, hpks, had, hch, hwh⟩ hb
    have := hpB.hp_lt
    ts_step hb sh hsh; ts_step hb sib hsib
    have hshLt : sh < I32_HALF := sh_lt_of_ushr hidx hsh
    have hsibLt : sib < I32_HALF := xor1_lt_i32 hshLt hsib
    apply Exists.intro; constructor
    · js_straight_with [eval_xmssNode]
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none⟩
  · intro eFin ⟨hpr, hp, hm, hsks, hi, hpks, had, hch, hwh⟩
    js_straight_with [eval_setTypeAndClear, eval_withKeypair, eval_wotsSign]

private theorem eval_xmssSign {env e1 e2 e3 e4 e5 e6 e7 p msg skSeed idx pkSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes msg))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes skSeed))
    (h5 : EvalTo distProgram distGlobals env e5 (jsNumOfNat idx))
    (h6 : EvalTo distProgram distGlobals env e6 (.bytes pkSeed))
    (h7 : EvalTo distProgram distGlobals env e7 (encAdrs adrs))
    (hpB : ParamsBounds p) (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64) (hidx : idx < 2 ^ 31)
    (hts : Generated.Core.xmssSign verifiedPrimitives p msg skSeed idx pkSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "xmssSign" [e1, e2, e3, e4, e5, e6, e7]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 evalList_nil)))))))
    rfl (xmssSign_runsTo p hpB msg skSeed idx pkSeed adrs out hsk hpk hidx hts)

theorem xmssPkFromSig_len {p idx sig msg pkSeed adrs out} (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.xmssPkFromSig verifiedPrimitives p idx sig msg pkSeed adrs = .ok out) :
    out.length ≤ 64 := by
  unfold Generated.Core.xmssPkFromSig at hts
  ts_step hts wsigLen h1; ts_step hts wsig h2; ts_step hts t3 h3; ts_step hts t4 h4; ts_step hts auth h5
  ts_step hts a6 h6; ts_step hts a7 h7; ts_step hts node hnode; ts_step hts a9 h9
  have hnLe := hpB.n_le
  have hnodeLen : node.length ≤ 64 := by rw [wotsPkFromSig_len hpB hpk hnode]; omega
  exact climb_len hpB hnodeLen hpk hts

theorem xmssPkFromSig_runsTo (p : Parameters) (hpB : ParamsBounds p) (idx : Nat) (sig msg pkSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hpk : pkSeed.length ≤ 64) (hidx : idx < 2 ^ 31)
    (hts : Generated.Core.xmssPkFromSig verifiedPrimitives p idx sig msg pkSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "xmssPkFromSig"
      [verifiedPrimsJS, encParams p, jsNumOfNat idx, .bytes sig, .bytes msg, .bytes pkSeed, encAdrs adrs] (.bytes out) := by
  unfold Generated.Core.xmssPkFromSig at hts
  ts_step hts wsigLen h1; ts_step hts wsig h2; ts_step hts t3 h3; ts_step hts t4 h4; ts_step hts auth h5
  ts_step hts a6 h6; ts_step hts a7 h7; ts_step hts node hnode; ts_step hts a9 h9
  have hnLe := hpB.n_le
  have hnodeLen : node.length ≤ 64 := by rw [wotsPkFromSig_len hpB hpk hnode]; omega
  apply runsTo_intro (f := fn_xmssPkFromSig) rfl rfl; dsimp only [fn_xmssPkFromSig]
  js_straight_with [eval_setTypeAndClear, eval_withKeypair, eval_wotsPkFromSig, eval_climb]

private theorem eval_xmssPkFromSig {env e1 e2 e3 e4 e5 e6 e7 p idx sig msg pkSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (jsNumOfNat idx))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes sig))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes msg))
    (h6 : EvalTo distProgram distGlobals env e6 (.bytes pkSeed))
    (h7 : EvalTo distProgram distGlobals env e7 (encAdrs adrs))
    (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64) (hidx : idx < 2 ^ 31)
    (hts : Generated.Core.xmssPkFromSig verifiedPrimitives p idx sig msg pkSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "xmssPkFromSig" [e1, e2, e3, e4, e5, e6, e7]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 evalList_nil)))))))
    rfl (xmssPkFromSig_runsTo p hpB idx sig msg pkSeed adrs out hpk hidx hts)

/-! ### Hypertree -/

theorem htSign_runsTo (p : Parameters) (hpB : ParamsBounds p) (msg skSeed pkSeed : Bytes) (idxTree idxLeaf : Nat) (out : Bytes)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64) (hleaf : idxLeaf < 2 ^ 31)
    (hts : Generated.Core.htSign verifiedPrimitives p msg skSeed pkSeed idxTree idxLeaf = .ok out) :
    RunsTo distProgram distGlobals "htSign"
      [verifiedPrimsJS, encParams p, .bytes msg, .bytes skSeed, .bytes pkSeed, .big (Int.ofNat idxTree), jsNumOfNat idxLeaf] (.bytes out) := by
  unfold Generated.Core.htSign at hts
  ts_step hts hpBig hhpBig; ts_step hts t2 ht2; ts_step hts leafMask hlm
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨sigChunksF, rootF, leafF, treeF⟩, hloop, hcat⟩
  have hhpEq : hpBig = p.hp := by unfold tsBigOfNum at hhpBig; split at hhpBig <;> cases hhpBig; rfl
  have hlmEq : leafMask = 2 ^ p.hp - 1 := by
    subst hhpEq; unfold tsBigShl at ht2; cases ht2
    unfold tsBigSub at hlm; split at hlm <;> cases hlm
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hdSafe : p.d ≤ MAX_SAFE := by have := hpB.d_le; unfold MAX_SAFE; omega
  apply runsTo_intro (f := fn_htSign) rfl rfl; dsimp only [fn_htSign]
  js_straight
  let Inv : (List Bytes × Bytes × Nat × Nat) → Env → Prop := fun st e =>
    st.2.2.1 < 2 ^ 31 ∧
    envLookup e "prim" = some verifiedPrimsJS ∧
    envLookup e "p" = some (encParams p) ∧
    envLookup e "skSeed" = some (.bytes skSeed) ∧
    envLookup e "pkSeed" = some (.bytes pkSeed) ∧
    envLookup e "hpBig" = some (.big (Int.ofNat hpBig)) ∧
    envLookup e "leafMask" = some (.big (Int.ofNat leafMask)) ∧
    envLookup e "sigChunks" = some (.arr (st.1.map JSVal.bytes)) ∧
    envLookup e "root" = some (.bytes st.2.1) ∧
    envLookup e "leaf" = some (jsNumOfNat st.2.2.1) ∧
    envLookup e "tree" = some (.big (Int.ofNat st.2.2.2))
  refine exec_seq_forRange_tsForRange (Inv := Inv) (by js_eval) hloop
    ⟨hleaf, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro j ⟨ch, rt, lf, tr⟩ ⟨ch', rt', lf', tr'⟩ e hj ⟨hlfLt, hpr, hp, hsks, hpks, hhpb, hlmb, hch, hrt, hlf, htr⟩ hb
    ts_step hb adrs hadrs; ts_step hb s hs; ts_step hb t6 ht6
    have ht6Safe : t6 ≤ MAX_SAFE := by unfold tsAdd at ht6; split at ht6 <;> cases ht6; unfold MAX_SAFE MAX_SAFE_INT at *; omega
    by_cases hlt : t6 < p.d
    · simp only [hlt, ↓reduceIte] at hb
      ts_step hb rt1 hrt1; ts_step hb t8 ht8; ts_step hb lf1 hlf1; ts_step hb tr1 htr1; cases hb
      have hlf1Lt : lf1 < 2 ^ 31 := by
        unfold tsNumOfBig at hlf1; split at hlf1 <;> cases hlf1
        unfold tsBigBitAnd at ht8; cases ht8; rw [hlmEq]
        exact tsBigAnd_mask_lt hpB.hp_lt
      apply Exists.intro; constructor
      · apply exec_seq (exec_decl (by js_eval_with [eval_withLayerTree]))
        apply exec_seq (exec_decl (by js_eval_with [eval_xmssSign]))
        apply exec_seq (exec_push (by js_eval) (by js_lookup))
        apply exec_single
        apply exec_if_true
        · rw [show true = decide (t6 < p.d) by simp [hlt]]
          exact eval_lt_nat (by js_eval) (by js_eval) ht6Safe hdSafe
        · js_straight_with [eval_xmssPkFromSig]
      · dsimp only; exact ⟨hlf1Lt, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
    · simp only [hlt, ↓reduceIte] at hb; cases hb
      apply Exists.intro; constructor
      · apply exec_seq (exec_decl (by js_eval_with [eval_withLayerTree]))
        apply exec_seq (exec_decl (by js_eval_with [eval_xmssSign]))
        apply exec_seq (exec_push (by js_eval) (by js_lookup))
        refine exec_seq (exec_if_false ?_ exec_nil) exec_nil
        rw [show false = decide (t6 < p.d) by simp [hlt]]
        exact eval_lt_nat (by js_eval) (by js_eval) ht6Safe hdSafe
      · dsimp only; exact ⟨hlfLt, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro eFin ⟨_, _, _, _, _, _, _, hch, _, _, _⟩
    js_straight

private theorem eval_htSign {env e1 e2 e3 e4 e5 e6 e7 p msg skSeed pkSeed idxTree idxLeaf out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes msg))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes skSeed))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes pkSeed))
    (h6 : EvalTo distProgram distGlobals env e6 (.big (Int.ofNat idxTree)))
    (h7 : EvalTo distProgram distGlobals env e7 (jsNumOfNat idxLeaf))
    (hpB : ParamsBounds p) (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64) (hleaf : idxLeaf < 2 ^ 31)
    (hts : Generated.Core.htSign verifiedPrimitives p msg skSeed pkSeed idxTree idxLeaf = .ok out) :
    EvalTo distProgram distGlobals env (.call "htSign" [e1, e2, e3, e4, e5, e6, e7]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 evalList_nil)))))))
    rfl (htSign_runsTo p hpB msg skSeed pkSeed idxTree idxLeaf out hsk hpk hleaf hts)

theorem htVerify_runsTo (p : Parameters) (hpB : ParamsBounds p) (msg sig pkSeed : Bytes) (idxTree idxLeaf : Nat) (pkRoot : Bytes) (out : Bool)
    (hm : msg.length ≤ 64) (hpk : pkSeed.length ≤ 64) (hroot : pkRoot.length ≤ 64) (hleaf : idxLeaf < 2 ^ 31)
    (hts : Generated.Core.htVerify verifiedPrimitives p msg sig pkSeed idxTree idxLeaf pkRoot = .ok out) :
    RunsTo distProgram distGlobals "htVerify"
      [verifiedPrimsJS, encParams p, .bytes msg, .bytes sig, .bytes pkSeed, .big (Int.ofNat idxTree), jsNumOfNat idxLeaf, .bytes pkRoot] (.bool out) := by
  unfold Generated.Core.htVerify at hts
  ts_step hts hpBig hhpBig; ts_step hts t2 ht2; ts_step hts leafMask hlm
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨nodeF, leafF, treeF⟩, hloop, hts⟩; cases hts
  have hhpEq : hpBig = p.hp := by unfold tsBigOfNum at hhpBig; split at hhpBig <;> cases hhpBig; rfl
  have hlmEq : leafMask = 2 ^ p.hp - 1 := by
    subst hhpEq; unfold tsBigShl at ht2; cases ht2
    unfold tsBigSub at hlm; split at hlm <;> cases hlm
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  apply runsTo_intro (f := fn_htVerify) rfl rfl; dsimp only [fn_htVerify]
  js_straight
  let Inv : (Bytes × Nat × Nat) → Env → Prop := fun st e =>
    st.1.length ≤ 64 ∧ st.2.1 < 2 ^ 31 ∧
    envLookup e "prim" = some verifiedPrimsJS ∧
    envLookup e "p" = some (encParams p) ∧
    envLookup e "sig" = some (.bytes sig) ∧
    envLookup e "pkSeed" = some (.bytes pkSeed) ∧
    envLookup e "pkRoot" = some (.bytes pkRoot) ∧
    envLookup e "hpBig" = some (.big (Int.ofNat hpBig)) ∧
    envLookup e "leafMask" = some (.big (Int.ofNat leafMask)) ∧
    envLookup e "node" = some (.bytes st.1) ∧
    envLookup e "leaf" = some (jsNumOfNat st.2.1) ∧
    envLookup e "tree" = some (.big (Int.ofNat st.2.2))
  refine exec_seq_forRange_tsForRange (Inv := Inv) (by js_eval) hloop
    ⟨hm, hleaf, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro j ⟨nd, lf, tr⟩ ⟨nd', lf', tr'⟩ e _ ⟨_, hlfLt, hpr, hp, hsig, hpks, hpkr, hhpb, hlmb, hnd, hlf, htr⟩ hb
    ts_step hb adrs hadrs; ts_step hb off hoff; ts_step hb hi hhi; ts_step hb s hs
    ts_step hb nd1 hnd1; ts_step hb t9 ht9; ts_step hb lf1 hlf1; ts_step hb tr1 htr1; cases hb
    have hnd1Len : nd'.length ≤ 64 := xmssPkFromSig_len hpB hpk hnd1
    have hlf1Lt : lf' < 2 ^ 31 := by
      unfold tsNumOfBig at hlf1; split at hlf1 <;> cases hlf1
      unfold tsBigBitAnd at ht9; cases ht9; rw [hlmEq]
      exact tsBigAnd_mask_lt hpB.hp_lt
    apply Exists.intro; constructor
    · js_straight_with [eval_withLayerTree, eval_xmssPkFromSig]
    · exact ⟨hnd1Len, hlf1Lt, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro eFin ⟨hndLen, _, hpr, _, _, _, hpkr, _, _, hnd, _, _⟩
    have h1 : nodeF.length ≤ MAX_SAFE_INT := by dsimp only at hndLen; unfold MAX_SAFE_INT; omega
    have h2 : pkRoot.length ≤ MAX_SAFE_INT := by unfold MAX_SAFE_INT; omega
    exact exec_seq_ret (exec_ret (eval_bytesEqual (by js_eval) (by js_eval) (by js_eval) h1 h2))

private theorem eval_htVerify {env e1 e2 e3 e4 e5 e6 e7 e8 p msg sig pkSeed idxTree idxLeaf pkRoot out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes msg))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes sig))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes pkSeed))
    (h6 : EvalTo distProgram distGlobals env e6 (.big (Int.ofNat idxTree)))
    (h7 : EvalTo distProgram distGlobals env e7 (jsNumOfNat idxLeaf))
    (h8 : EvalTo distProgram distGlobals env e8 (.bytes pkRoot))
    (hpB : ParamsBounds p) (hm : msg.length ≤ 64) (hpk : pkSeed.length ≤ 64) (hroot : pkRoot.length ≤ 64) (hleaf : idxLeaf < 2 ^ 31)
    (hts : Generated.Core.htVerify verifiedPrimitives p msg sig pkSeed idxTree idxLeaf pkRoot = .ok out) :
    EvalTo distProgram distGlobals env (.call "htVerify" [e1, e2, e3, e4, e5, e6, e7, e8]) (.bool out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 (evalList_cons h8 evalList_nil))))))))
    rfl (htVerify_runsTo p hpB msg sig pkSeed idxTree idxLeaf pkRoot out hm hpk hroot hleaf hts)

/-! ## Part 3: FORS, digest helpers, and Top-level SLH-DSA -/

theorem forsSkGen_len {p skSeed pkSeed adrs idx out} (hpB : ParamsBounds p)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.forsSkGen verifiedPrimitives p skSeed pkSeed adrs idx = .ok out) :
    out.length = p.n := by
  unfold Generated.Core.forsSkGen at hts
  ts_step hts a1 h1; ts_step hts a2 h2; ts_step hts a3 h3
  exact hashPRF_len hpB hpk hsk hts

theorem forsSkGen_runsTo (p : Parameters) (hpB : ParamsBounds p) (skSeed pkSeed : Bytes) (adrs : Adrs) (idx : Nat) (out : Bytes)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.forsSkGen verifiedPrimitives p skSeed pkSeed adrs idx = .ok out) :
    RunsTo distProgram distGlobals "forsSkGen"
      [verifiedPrimsJS, encParams p, .bytes skSeed, .bytes pkSeed, encAdrs adrs, jsNumOfNat idx] (.bytes out) := by
  unfold Generated.Core.forsSkGen at hts
  ts_step hts a1 h1; ts_step hts a2 h2; ts_step hts a3 h3
  apply runsTo_intro (f := fn_forsSkGen) rfl rfl; dsimp only [fn_forsSkGen]
  js_straight_with [eval_setTypeAndClear, eval_withKeypair, eval_withWord3, eval_hashPRF]

private theorem eval_forsSkGen {env e1 e2 e3 e4 e5 e6 p skSeed pkSeed adrs idx out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes skSeed))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes pkSeed))
    (h5 : EvalTo distProgram distGlobals env e5 (encAdrs adrs))
    (h6 : EvalTo distProgram distGlobals env e6 (jsNumOfNat idx))
    (hpB : ParamsBounds p) (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.forsSkGen verifiedPrimitives p skSeed pkSeed adrs idx = .ok out) :
    EvalTo distProgram distGlobals env (.call "forsSkGen" [e1, e2, e3, e4, e5, e6]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 evalList_nil))))))
    rfl (forsSkGen_runsTo p hpB skSeed pkSeed adrs idx out hsk hpk hts)

theorem forsNode_len {p skSeed index height pkSeed adrs out} (hpB : ParamsBounds p)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.forsNode verifiedPrimitives p skSeed index height pkSeed adrs = .ok out) :
    out.length = p.n := by
  induction height generalizing index out with
  | zero =>
    unfold Generated.Core.forsNode at hts
    simp only [beq_self_eq_true, ↓reduceIte] at hts
    ts_step hts sk hsk'; ts_step hts a2 ha2; ts_step hts a3 ha3
    have hnLe := hpB.n_le
    have hskLen : sk.length ≤ 2 ^ 47 := by rw [forsSkGen_len hpB hsk hpk hsk']; omega
    exact hashF_len hpB hpk hskLen hts
  | succ h ih =>
    unfold Generated.Core.forsNode at hts
    simp only [show ((h + 1) == 0) = false by simp, Bool.false_eq_true, ↓reduceIte] at hts
    cases hsub : tsSub (h + 1) 1 with
    | error e => rw [hsub] at hts; cases hts
    | ok hPrev =>
      rw [hsub] at hts
      have hhPrev : hPrev = h := by unfold tsSub at hsub; split at hsub <;> cases hsub; omega
      subst hPrev
      ts_step hts t5 ht5; ts_step hts lnode hlnode
      ts_step hts t7 ht7; ts_step hts t8 ht8; ts_step hts rnode hrnode
      ts_step hts a10 ha10; ts_step hts a11 ha11; ts_step hts cat hcat
      have hlLen : lnode.length = p.n := ih hlnode
      have hrLen : rnode.length = p.n := ih hrnode
      have hnLe := hpB.n_le
      have hcatLen : cat.length ≤ 2 ^ 47 := by rw [tsBytesConcat_len hcat]; simp [hlLen, hrLen]; omega
      exact hashH_len hpB hpk hcatLen hts

theorem forsNode_runsTo (p : Parameters) (hpB : ParamsBounds p) (skSeed : Bytes) (index height : Nat) (pkSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.forsNode verifiedPrimitives p skSeed index height pkSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "forsNode"
      [verifiedPrimsJS, encParams p, .bytes skSeed, jsNumOfNat index, jsNumOfNat height, .bytes pkSeed, encAdrs adrs] (.bytes out) := by
  induction height generalizing index out with
  | zero =>
    unfold Generated.Core.forsNode at hts
    simp only [beq_self_eq_true, ↓reduceIte] at hts
    ts_step hts sk hsk'; ts_step hts a2 ha2; ts_step hts a3 ha3
    have hnLe := hpB.n_le
    have hskLen : sk.length ≤ 2 ^ 47 := by rw [forsSkGen_len hpB hsk hpk hsk']; omega
    apply runsTo_intro (f := fn_forsNode) rfl rfl; dsimp only [fn_forsNode]
    refine exec_seq_ret (exec_if_true (by rw [show true = (0 == 0) by rfl]; exact eval_eq_nat (by js_eval) (by js_eval) (by unfold MAX_SAFE; omega) (by unfold MAX_SAFE; omega)) ?_)
    js_straight_with [eval_forsSkGen, eval_withWord2, eval_withWord3, eval_hashF]
  | succ h ih =>
    unfold Generated.Core.forsNode at hts
    simp only [show ((h + 1) == 0) = false by simp, Bool.false_eq_true, ↓reduceIte] at hts
    cases hsub : tsSub (h + 1) 1 with
    | error e => rw [hsub] at hts; cases hts
    | ok hPrev =>
      rw [hsub] at hts
      have hsafeH : h + 1 ≤ MAX_SAFE := by
        unfold tsSub at hsub; split at hsub <;> cases hsub
        unfold MAX_SAFE MAX_SAFE_INT at *; omega
      have hhPrev : hPrev = h := by unfold tsSub at hsub; split at hsub <;> cases hsub; omega
      subst hPrev
      ts_step hts t5 ht5; ts_step hts lnode hlnode
      ts_step hts t7 ht7; ts_step hts t8 ht8; ts_step hts rnode hrnode
      ts_step hts a10 ha10; ts_step hts a11 ha11; ts_step hts cat hcat
      have hlr := ih t5 lnode hlnode
      have hrr := ih t8 rnode hrnode
      have hlLen : lnode.length = p.n := forsNode_len hpB hsk hpk hlnode
      have hrLen : rnode.length = p.n := forsNode_len hpB hsk hpk hrnode
      have hnLe := hpB.n_le
      have hcatLen : cat.length ≤ 2 ^ 47 := by rw [tsBytesConcat_len hcat]; simp [hlLen, hrLen]; omega
      have eval_l : ∀ {env e1 e2 e3 e4 e5 e6 e7},
          EvalTo distProgram distGlobals env e1 verifiedPrimsJS →
          EvalTo distProgram distGlobals env e2 (encParams p) →
          EvalTo distProgram distGlobals env e3 (.bytes skSeed) →
          EvalTo distProgram distGlobals env e4 (jsNumOfNat t5) →
          EvalTo distProgram distGlobals env e5 (jsNumOfNat h) →
          EvalTo distProgram distGlobals env e6 (.bytes pkSeed) →
          EvalTo distProgram distGlobals env e7 (encAdrs adrs) →
          EvalTo distProgram distGlobals env (.call "forsNode" [e1, e2, e3, e4, e5, e6, e7]) (.bytes lnode) :=
        fun h1 h2 h3 h4 h5 h6 h7 =>
          eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 evalList_nil))))))) rfl hlr
      have eval_r : ∀ {env e1 e2 e3 e4 e5 e6 e7},
          EvalTo distProgram distGlobals env e1 verifiedPrimsJS →
          EvalTo distProgram distGlobals env e2 (encParams p) →
          EvalTo distProgram distGlobals env e3 (.bytes skSeed) →
          EvalTo distProgram distGlobals env e4 (jsNumOfNat t8) →
          EvalTo distProgram distGlobals env e5 (jsNumOfNat h) →
          EvalTo distProgram distGlobals env e6 (.bytes pkSeed) →
          EvalTo distProgram distGlobals env e7 (encAdrs adrs) →
          EvalTo distProgram distGlobals env (.call "forsNode" [e1, e2, e3, e4, e5, e6, e7]) (.bytes rnode) :=
        fun h1 h2 h3 h4 h5 h6 h7 =>
          eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 evalList_nil))))))) rfl hrr
      apply runsTo_intro (f := fn_forsNode) rfl rfl; dsimp only [fn_forsNode]
      refine exec_seq (exec_if_false (by
        have hne : ((h + 1) == 0) = false := by simp
        rw [← hne]; exact eval_eq_nat (by js_eval) (by js_eval) hsafeH (by unfold MAX_SAFE; omega)) exec_nil) ?_
      ts_dedup
      apply exec_seq (exec_decl (eval_l (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval)))
      apply exec_seq (exec_decl (eval_r (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval) (by js_eval)))
      js_straight_with [eval_withWord2, eval_withWord3, eval_hashH]

private theorem eval_forsNode {env e1 e2 e3 e4 e5 e6 e7 p skSeed idx h pkSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes skSeed))
    (h4 : EvalTo distProgram distGlobals env e4 (jsNumOfNat idx))
    (h5 : EvalTo distProgram distGlobals env e5 (jsNumOfNat h))
    (h6 : EvalTo distProgram distGlobals env e6 (.bytes pkSeed))
    (h7 : EvalTo distProgram distGlobals env e7 (encAdrs adrs))
    (hpB : ParamsBounds p) (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.forsNode verifiedPrimitives p skSeed idx h pkSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "forsNode" [e1, e2, e3, e4, e5, e6, e7]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 evalList_nil)))))))
    rfl (forsNode_runsTo p hpB skSeed idx h pkSeed adrs out hsk hpk hts)

theorem forsSign_runsTo (p : Parameters) (hpB : ParamsBounds p) (md skSeed pkSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.forsSign verifiedPrimitives p md skSeed pkSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "forsSign"
      [verifiedPrimsJS, encParams p, .bytes md, .bytes skSeed, .bytes pkSeed, encAdrs adrs] (.bytes out) := by
  have haLt := hpB.a_lt
  unfold Generated.Core.forsSign at hts
  ts_step hts indices hidx; ts_step hts treeChunksF hloop
  have hidxLt := base2b_digits_lt haLt hidx
  apply runsTo_intro (f := fn_forsSign) rfl rfl; dsimp only [fn_forsSign]
  js_straight_with [eval_base2b]
  let InvO : List Bytes → Env → Prop := fun tc e =>
    envLookup e "prim" = some verifiedPrimsJS ∧
    envLookup e "p" = some (encParams p) ∧
    envLookup e "indices" = some (.arr (indices.map jsNumOfNat)) ∧
    envLookup e "skSeed" = some (.bytes skSeed) ∧
    envLookup e "pkSeed" = some (.bytes pkSeed) ∧
    envLookup e "adrs" = some (encAdrs adrs) ∧
    envLookup e "treeChunks" = some (.arr (tc.map JSVal.bytes))
  refine exec_seq_forRange_tsMapRange (Inv := InvO) (by js_eval) hloop
    ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro i tc v e hi ⟨hpr, hp, hids, hsks, hpks, had, htc⟩ hb
    have hkLe := hpB.k_le
    ts_step hb idx hget; ts_step hb t3 ht3; ts_step hb t4 ht4; ts_step hb secret hsec
    ts_step hb authChunksF hainner; ts_step hb authCat hauthCat
    have hidxValLt : idx < 2 ^ 31 := hidxLt idx (mem_of_tsArrGet hget)
    let InvI : List Bytes → Env → Prop := fun ac e' =>
      envLookup e' "prim" = some verifiedPrimsJS ∧
      envLookup e' "p" = some (encParams p) ∧
      envLookup e' "indices" = some (.arr (indices.map jsNumOfNat)) ∧
      envLookup e' "skSeed" = some (.bytes skSeed) ∧
      envLookup e' "pkSeed" = some (.bytes pkSeed) ∧
      envLookup e' "adrs" = some (encAdrs adrs) ∧
      envLookup e' "treeChunks" = some (.arr (tc.map JSVal.bytes)) ∧
      envLookup e' "i" = some (jsNumOfNat i) ∧
      envLookup e' "idx" = some (jsNumOfNat idx) ∧
      envLookup e' "secret" = some (.bytes secret) ∧
      envLookup e' "authChunks" = some (.arr (ac.map JSVal.bytes))
    refine exec_seq_ex (exec_decl (by js_eval)) ?_
    refine exec_seq_ex (exec_decl (by js_eval_with [eval_forsSkGen])) ?_
    refine exec_seq_ex (exec_decl (by js_eval)) ?_
    refine exec_seq_forRange_tsMapRange_ex (Inv := InvI) (by js_eval) hainner
      ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
    · intro j ac w e' hj ⟨hpr', hp', hids', hsks', hpks', had', htc', hi', hidx', hsec', hac'⟩ hb'
      ts_step hb' sh hsh; ts_step hb' sib hsib; ts_step hb' t8 ht8; ts_step hb' t9 ht9; ts_step hb' t10 ht10
      have hshLt : sh < I32_HALF := sh_lt_of_ushr hidxValLt hsh
      have hsibLt : sib < I32_HALF := xor1_lt_i32 hshLt hsib
      apply Exists.intro; constructor
      · js_straight_with [eval_forsNode]
      · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
    · intro eFin ⟨hpr', hp', hids', hsks', hpks', had', htc', _, _, hsec', hac'⟩
      apply Exists.intro; constructor
      · exact exec_single (exec_push (by js_eval) (by js_lookup))
      · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  · intro eFin ⟨_, _, _, _, _, _, htc⟩
    js_straight

private theorem eval_forsSign {env e1 e2 e3 e4 e5 e6 p md skSeed pkSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes md))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes skSeed))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes pkSeed))
    (h6 : EvalTo distProgram distGlobals env e6 (encAdrs adrs))
    (hpB : ParamsBounds p) (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.forsSign verifiedPrimitives p md skSeed pkSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "forsSign" [e1, e2, e3, e4, e5, e6]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 evalList_nil))))))
    rfl (forsSign_runsTo p hpB md skSeed pkSeed adrs out hsk hpk hts)

theorem forsPkFromSig_len {p sig md pkSeed adrs out} (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.forsPkFromSig verifiedPrimitives p sig md pkSeed adrs = .ok out) : out.length = p.n := by
  unfold Generated.Core.forsPkFromSig at hts
  ts_step hts indices hidx; ts_step hts rootChunksF hloop
  ts_step hts a19 ha19; ts_step hts rootsAdrs hra; ts_step hts cat hcat
  have hnLe := hpB.n_le; have hkLe := hpB.k_le
  have hall : ∀ b ∈ rootChunksF, b.length ≤ 64 := tsMapRange_forall hloop (fun i v _ hb => by
    ts_step hb idx hget; ts_step hb t3 ht3; ts_step hb t4 ht4; ts_step hb sk hblk
    ts_step hb t6 ht6; ts_step hb leaf hleaf; ts_step hb a8 ha8; ts_step hb a9 ha9; ts_step hb node hnode
    ts_step hb t11 ht11; ts_step hb t12 ht12; ts_step hb t13 ht13; ts_step hb authStart has
    ts_step hb t15 ht15; ts_step hb t16 ht16; ts_step hb auth hauth
    have hskLen : sk.length ≤ 2 ^ 47 := by rw [block_len hblk]; omega
    have hnodeLen : node.length ≤ 64 := by rw [hashF_len hpB hpk hskLen hnode]; omega
    exact climb_len hpB hnodeLen hpk hb)
  have hcatLen : cat.length ≤ 2 ^ 47 := by
    rw [tsBytesConcat_len hcat]
    have := sum_length_le_of_forall hall
    rw [tsMapRange_len hloop] at this; omega
  exact hashT_len hpB hpk hcatLen hts

theorem forsPkFromSig_runsTo (p : Parameters) (hpB : ParamsBounds p) (sig md pkSeed : Bytes) (adrs : Adrs) (out : Bytes)
    (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.forsPkFromSig verifiedPrimitives p sig md pkSeed adrs = .ok out) :
    RunsTo distProgram distGlobals "forsPkFromSig"
      [verifiedPrimsJS, encParams p, .bytes sig, .bytes md, .bytes pkSeed, encAdrs adrs] (.bytes out) := by
  have haLt := hpB.a_lt; have hnLe := hpB.n_le; have hkLe := hpB.k_le
  unfold Generated.Core.forsPkFromSig at hts
  ts_step hts indices hidx; ts_step hts rootChunksF hloop
  ts_step hts a19 ha19; ts_step hts rootsAdrs hra; ts_step hts cat hcat
  have hidxLt := base2b_digits_lt haLt hidx
  have hall : ∀ b ∈ rootChunksF, b.length ≤ 64 := tsMapRange_forall hloop (fun i v _ hb => by
    ts_step hb idx hget; ts_step hb t3 ht3; ts_step hb t4 ht4; ts_step hb sk hblk
    ts_step hb t6 ht6; ts_step hb leaf hleaf; ts_step hb a8 ha8; ts_step hb a9 ha9; ts_step hb node hnode
    ts_step hb t11 ht11; ts_step hb t12 ht12; ts_step hb t13 ht13; ts_step hb authStart has
    ts_step hb t15 ht15; ts_step hb t16 ht16; ts_step hb auth hauth
    have hskLen : sk.length ≤ 2 ^ 47 := by rw [block_len hblk]; omega
    have hnodeLen : node.length ≤ 64 := by rw [hashF_len hpB hpk hskLen hnode]; omega
    exact climb_len hpB hnodeLen hpk hb)
  have hcatLen : cat.length ≤ 2 ^ 47 := by
    rw [tsBytesConcat_len hcat]
    have := sum_length_le_of_forall hall
    rw [tsMapRange_len hloop] at this; omega
  apply runsTo_intro (f := fn_forsPkFromSig) rfl rfl; dsimp only [fn_forsPkFromSig]
  js_straight_with [eval_base2b]
  let Inv : List Bytes → Env → Prop := fun rc e =>
    envLookup e "prim" = some verifiedPrimsJS ∧
    envLookup e "p" = some (encParams p) ∧
    envLookup e "sig" = some (.bytes sig) ∧
    envLookup e "indices" = some (.arr (indices.map jsNumOfNat)) ∧
    envLookup e "pkSeed" = some (.bytes pkSeed) ∧
    envLookup e "adrs" = some (encAdrs adrs) ∧
    envLookup e "rootChunks" = some (.arr (rc.map JSVal.bytes)) ∧
    envLookup e "FORS_ROOTS" = none
  refine exec_seq_forRange_tsMapRange (Inv := Inv) (by js_eval) hloop
    ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none⟩ ?_ ?_
  · intro i rc v e hi ⟨hpr, hp, hsig, hids, hpks, had, hrc, hfr⟩ hb
    ts_step hb idx hget; ts_step hb t3 ht3; ts_step hb t4 ht4; ts_step hb sk hblk
    ts_step hb t6 ht6; ts_step hb leaf hleaf; ts_step hb a8 ha8; ts_step hb a9 ha9; ts_step hb node hnode
    ts_step hb t11 ht11; ts_step hb t12 ht12; ts_step hb t13 ht13; ts_step hb authStart has
    ts_step hb t15 ht15; ts_step hb t16 ht16; ts_step hb auth hauth
    have hidxValLt : idx < 2 ^ 31 := hidxLt idx (mem_of_tsArrGet hget)
    have hskLen : sk.length ≤ 2 ^ 47 := by rw [block_len hblk]; omega
    have hnodeLen : node.length ≤ 64 := by rw [hashF_len hpB hpk hskLen hnode]; omega
    ts_dedup
    apply Exists.intro; constructor
    · js_straight_with [eval_block, eval_withWord2, eval_withWord3, eval_hashF, eval_climb]
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none⟩
  · intro eFin ⟨hpr, hp, _, _, hpks, had, hrc, hfr⟩
    js_straight_with [eval_setTypeAndClear, eval_withKeypair, eval_hashT]

private theorem eval_forsPkFromSig {env e1 e2 e3 e4 e5 e6 p sig md pkSeed adrs out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes sig))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes md))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes pkSeed))
    (h6 : EvalTo distProgram distGlobals env e6 (encAdrs adrs))
    (hpB : ParamsBounds p) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.forsPkFromSig verifiedPrimitives p sig md pkSeed adrs = .ok out) :
    EvalTo distProgram distGlobals env (.call "forsPkFromSig" [e1, e2, e3, e4, e5, e6]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 evalList_nil))))))
    rfl (forsPkFromSig_runsTo p hpB sig md pkSeed adrs out hpk hts)

/-! ### Digest helpers -/

theorem digestTree_runsTo (p : Parameters) (digest : Bytes) (out : Nat)
    (hts : Generated.Core.digestTree p digest = .ok out) :
    RunsTo distProgram distGlobals "digestTree" [encParams p, .bytes digest] (.big (Int.ofNat out)) := by
  unfold Generated.Core.digestTree at hts
  ts_step hts t1 h1; ts_step hts sl h2; ts_step hts raw h3
  ts_step hts t4 h4; ts_step hts b5 h5; ts_step hts t6 h6; ts_step hts mask h7
  apply runsTo_intro (f := fn_digestTree) rfl rfl; dsimp only [fn_digestTree]
  js_straight_with [eval_toInt]

private theorem eval_digestTree {env e1 e2 p digest out}
    (h1 : EvalTo distProgram distGlobals env e1 (encParams p))
    (h2 : EvalTo distProgram distGlobals env e2 (.bytes digest))
    (hts : Generated.Core.digestTree p digest = .ok out) :
    EvalTo distProgram distGlobals env (.call "digestTree" [e1, e2]) (.big (Int.ofNat out)) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (digestTree_runsTo p digest out hts)

theorem digestLeaf_lt {p digest out} (hpB : ParamsBounds p)
    (hts : Generated.Core.digestLeaf p digest = .ok out) : out < 2 ^ 31 := by
  unfold Generated.Core.digestLeaf at hts
  ts_step hts st h1; ts_step hts ed h2; ts_step hts sl h3; ts_step hts raw h4
  ts_step hts hpB' h5; ts_step hts sh h6; ts_step hts mask h7; ts_step hts masked h8
  have hhpEq : hpB' = p.hp := by unfold tsBigOfNum at h5; split at h5 <;> cases h5; rfl
  have hmaskEq : mask = 2 ^ p.hp - 1 := by
    subst hhpEq; unfold tsBigShl at h6; cases h6
    unfold tsBigSub at h7; split at h7 <;> cases h7
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  unfold tsNumOfBig at hts; split at hts <;> cases hts
  unfold tsBigBitAnd at h8; cases h8; rw [hmaskEq]
  exact tsBigAnd_mask_lt hpB.hp_lt

theorem digestLeaf_runsTo (p : Parameters) (digest : Bytes) (out : Nat)
    (hts : Generated.Core.digestLeaf p digest = .ok out) :
    RunsTo distProgram distGlobals "digestLeaf" [encParams p, .bytes digest] (jsNumOfNat out) := by
  unfold Generated.Core.digestLeaf at hts
  ts_step hts st h1; ts_step hts ed h2; ts_step hts sl h3; ts_step hts raw h4
  ts_step hts hpB' h5; ts_step hts sh h6; ts_step hts mask h7; ts_step hts masked h8
  apply runsTo_intro (f := fn_digestLeaf) rfl rfl; dsimp only [fn_digestLeaf]
  js_straight_with [eval_toInt]

private theorem eval_digestLeaf {env e1 e2 p digest out}
    (h1 : EvalTo distProgram distGlobals env e1 (encParams p))
    (h2 : EvalTo distProgram distGlobals env e2 (.bytes digest))
    (hts : Generated.Core.digestLeaf p digest = .ok out) :
    EvalTo distProgram distGlobals env (.call "digestLeaf" [e1, e2]) (jsNumOfNat out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (digestLeaf_runsTo p digest out hts)

/-! ### Top-level SLH-DSA functions -/

theorem keygenInternalCore_runsTo (p : Parameters) (hpB : ParamsBounds p) (skSeed skPrf pkSeed : Bytes) (out : CoreKeyPair)
    (hsk : skSeed.length ≤ 64) (hpk : pkSeed.length ≤ 64)
    (hts : Generated.Core.keygenInternalCore verifiedPrimitives p skSeed skPrf pkSeed = .ok out) :
    RunsTo distProgram distGlobals "keygenInternalCore"
      [verifiedPrimsJS, encParams p, .bytes skSeed, .bytes skPrf, .bytes pkSeed] (encKeyPair out) := by
  unfold Generated.Core.keygenInternalCore at hts
  ts_step hts t1 ht1; ts_step hts adrs hadrs; ts_step hts pkRoot hroot
  ts_step hts skBytes hskCat; ts_step hts pkBytes hpkCat; cases hts
  apply runsTo_intro (f := fn_keygenInternalCore) rfl rfl; dsimp only [fn_keygenInternalCore, encKeyPair]
  js_straight_with [eval_withLayerTree, eval_xmssNode]

theorem signInternalCore_runsTo (p : Parameters) (hpB : ParamsBounds p) (msg sk addrnd : Bytes) (out : Bytes)
    (hm : msg.length ≤ 2 ^ 47) (hadd : addrnd.length ≤ 64)
    (hts : Generated.Core.signInternalCore verifiedPrimitives p msg sk addrnd = .ok out) :
    RunsTo distProgram distGlobals "signInternalCore"
      [verifiedPrimsJS, encParams p, .bytes msg, .bytes sk, .bytes addrnd] (.bytes out) := by
  unfold Generated.Core.signInternalCore at hts
  ts_step hts skSeed hb0; ts_step hts skPrf hb1; ts_step hts pkSeed hb2; ts_step hts pkRoot hb3
  ts_step hts r hr; ts_step hts digest hdig; ts_step hts md hmd
  ts_step hts idxTree hdt; ts_step hts idxLeaf hdl
  ts_step hts a10 ha10; ts_step hts a11 ha11; ts_step hts adrs hadrs
  ts_step hts sigFors hfs; ts_step hts pkFors hfp; ts_step hts sigHt hht
  have hnLe := hpB.n_le
  have hskSeedLen : skSeed.length ≤ 64 := by rw [block_len hb0]; omega
  have hskPrfLen : skPrf.length ≤ 64 := by rw [block_len hb1]; omega
  have hpkSeedLen : pkSeed.length ≤ 64 := by rw [block_len hb2]; omega
  have hpkRootLen : pkRoot.length ≤ 64 := by rw [block_len hb3]; omega
  have hrLen : r.length ≤ 64 := by rw [hashPRFmsg_len hpB hskPrfLen hadd hm hr]; omega
  have hleafLt : idxLeaf < 2 ^ 31 := digestLeaf_lt hpB hdl
  apply runsTo_intro (f := fn_signInternalCore) rfl rfl; dsimp only [fn_signInternalCore]
  js_straight_with [eval_block, eval_hashPRFmsg, eval_hashHmsg, eval_digestTree, eval_digestLeaf,
    eval_withLayerTree, eval_setTypeAndClear, eval_withKeypair, eval_forsSign, eval_forsPkFromSig, eval_htSign]

private theorem eval_signInternalCore {env e1 e2 e3 e4 e5 p msg sk addrnd out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes msg))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes sk))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes addrnd))
    (hpB : ParamsBounds p) (hm : msg.length ≤ 2 ^ 47) (hadd : addrnd.length ≤ 64)
    (hts : Generated.Core.signInternalCore verifiedPrimitives p msg sk addrnd = .ok out) :
    EvalTo distProgram distGlobals env (.call "signInternalCore" [e1, e2, e3, e4, e5]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 evalList_nil)))))
    rfl (signInternalCore_runsTo p hpB msg sk addrnd out hm hadd hts)

theorem verifyInternalCore_runsTo (p : Parameters) (hpB : ParamsBounds p) (msg sig pk : Bytes) (out : Bool)
    (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.verifyInternalCore verifiedPrimitives p msg sig pk = .ok out) :
    RunsTo distProgram distGlobals "verifyInternalCore"
      [verifiedPrimsJS, encParams p, .bytes msg, .bytes sig, .bytes pk] (.bool out) := by
  unfold Generated.Core.verifyInternalCore at hts
  ts_step hts sigLen hlen
  have hlenSafe : sigLen ≤ MAX_SAFE := by
    unfold tsBytesLen at hlen; split at hlen <;> cases hlen; unfold MAX_SAFE MAX_SAFE_INT at *; omega
  have hsigSafe := hpB.sig_safe
  apply runsTo_intro (f := fn_verifyInternalCore) rfl rfl; dsimp only [fn_verifyInternalCore]
  by_cases hne : sigLen ≠ p.signatureBytes
  · simp only [show (sigLen != p.signatureBytes) = true by simp [bne_iff_ne, hne], ↓reduceIte] at hts; cases hts
    refine exec_seq_ret (exec_if_true ?_ (exec_seq_ret (exec_ret (by js_eval))))
    rw [show true = (sigLen != p.signatureBytes) by simp [bne_iff_ne, hne]]
    exact eval_neq_nat (by js_eval) (by js_eval) hlenSafe hsigSafe
  · have heq : sigLen = p.signatureBytes := Classical.byContradiction hne
    simp only [show (sigLen != p.signatureBytes) = false by simp [heq], Bool.false_eq_true, ↓reduceIte] at hts
    ts_step hts pkSeed hb0; ts_step hts pkRoot hb1
    ts_step hts r hr; ts_step hts t5 ht5; ts_step hts sigFors hsf
    ts_step hts t7 ht7; ts_step hts len8 hlen8; ts_step hts sigHt hsh
    ts_step hts digest hdig; ts_step hts md hmd
    ts_step hts idxTree hdt; ts_step hts idxLeaf hdl
    ts_step hts a14 ha14; ts_step hts a15 ha15; ts_step hts adrs hadrs
    ts_step hts pkFors hfp
    have hnLe := hpB.n_le
    have hpkSeedLen : pkSeed.length ≤ 64 := by rw [block_len hb0]; omega
    have hpkRootLen : pkRoot.length ≤ 64 := by rw [block_len hb1]; omega
    have hrLen : r.length ≤ 64 := by rw [tsBytesSlice_len hr]; omega
    have hleafLt : idxLeaf < 2 ^ 31 := digestLeaf_lt hpB hdl
    have hpkForsLen : pkFors.length ≤ 64 := by rw [forsPkFromSig_len hpB hpkSeedLen hfp]; omega
    refine exec_seq (exec_if_false ?_ exec_nil) ?_
    · rw [show false = (sigLen != p.signatureBytes) by simp [heq]]
      exact eval_neq_nat (by js_eval) (by js_eval) hlenSafe hsigSafe
    · ts_dedup
      js_straight_with [eval_block, eval_hashHmsg, eval_digestTree, eval_digestLeaf,
        eval_withLayerTree, eval_setTypeAndClear, eval_withKeypair, eval_forsPkFromSig, eval_htVerify]

private theorem eval_verifyInternalCore {env e1 e2 e3 e4 e5 p msg sig pk out}
    (h1 : EvalTo distProgram distGlobals env e1 verifiedPrimsJS)
    (h2 : EvalTo distProgram distGlobals env e2 (encParams p))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes msg))
    (h4 : EvalTo distProgram distGlobals env e4 (.bytes sig))
    (h5 : EvalTo distProgram distGlobals env e5 (.bytes pk))
    (hpB : ParamsBounds p) (hm : msg.length ≤ 2 ^ 47)
    (hts : Generated.Core.verifyInternalCore verifiedPrimitives p msg sig pk = .ok out) :
    EvalTo distProgram distGlobals env (.call "verifyInternalCore" [e1, e2, e3, e4, e5]) (.bool out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 evalList_nil)))))
    rfl (verifyInternalCore_runsTo p hpB msg sig pk out hm hts)

theorem withContext_len {msg ctx out} (hts : Generated.Core.withContext msg ctx = .ok out) :
    out.length = 2 + ctx.length + msg.length := by
  unfold Generated.Core.withContext at hts
  ts_step hts b0 h0; ts_step hts clen hlen; ts_step hts b1 h1
  rw [tsBytesConcat_len hts]; simp [toByte_len h0, toByte_len h1]; omega

theorem withContext_runsTo (msg ctx out : Bytes)
    (hts : Generated.Core.withContext msg ctx = .ok out) :
    RunsTo distProgram distGlobals "withContext" [.bytes msg, .bytes ctx] (.bytes out) := by
  unfold Generated.Core.withContext at hts
  ts_step hts b0 h0; ts_step hts clen hlen; ts_step hts b1 h1
  apply runsTo_intro (f := fn_withContext) rfl rfl; dsimp only [fn_withContext]
  js_straight_with [eval_toByte]

private theorem eval_withContext {env e1 e2 msg ctx out}
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes msg))
    (h2 : EvalTo distProgram distGlobals env e2 (.bytes ctx))
    (hts : Generated.Core.withContext msg ctx = .ok out) :
    EvalTo distProgram distGlobals env (.call "withContext" [e1, e2]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (withContext_runsTo msg ctx out hts)

theorem signCore_runsTo (p : Parameters) (hpB : ParamsBounds p) (msg ctx sk addrnd : Bytes) (out : Option Bytes)
    (hm : msg.length ≤ 2 ^ 46) (hadd : addrnd.length ≤ 64)
    (hts : Generated.Core.signCore verifiedPrimitives p msg ctx sk addrnd = .ok out) :
    RunsTo distProgram distGlobals "signCore"
      [verifiedPrimsJS, encParams p, .bytes msg, .bytes ctx, .bytes sk, .bytes addrnd] (encOptBytes out) := by
  unfold Generated.Core.signCore at hts
  ts_step hts clen hlen
  have hlenEq : clen = ctx.length := by unfold tsBytesLen at hlen; split at hlen <;> cases hlen; rfl
  have hlenSafe : clen ≤ MAX_SAFE := by unfold tsBytesLen at hlen; split at hlen <;> cases hlen; unfold MAX_SAFE MAX_SAFE_INT at *; omega
  apply runsTo_intro (f := fn_signCore) rfl rfl; dsimp only [fn_signCore]
  by_cases hgt : clen > 255
  · simp only [hgt, ↓reduceIte] at hts; cases hts
    dsimp only [encOptBytes]
    refine exec_seq_ret (exec_if_true ?_ (exec_seq_ret (exec_ret (by js_eval))))
    rw [show true = decide (clen > 255) by simp [hgt]]
    exact eval_gt_nat (by js_eval) (by js_eval) hlenSafe (by unfold MAX_SAFE; omega)
  · simp only [hgt, ↓reduceIte] at hts
    ts_step hts mPrime hwc; ts_step hts sig hsi; cases hts
    have hmPrime : mPrime.length ≤ 2 ^ 47 := by rw [withContext_len hwc]; omega
    refine exec_seq (exec_if_false ?_ exec_nil) ?_
    · rw [show false = decide (clen > 255) by simp [hgt]]
      exact eval_gt_nat (by js_eval) (by js_eval) hlenSafe (by unfold MAX_SAFE; omega)
    · dsimp only [encOptBytes]
      js_straight_with [eval_withContext, eval_signInternalCore]

theorem verifyCore_runsTo (p : Parameters) (hpB : ParamsBounds p) (msg sig ctx pk : Bytes) (out : Bool)
    (hm : msg.length ≤ 2 ^ 46)
    (hts : Generated.Core.verifyCore verifiedPrimitives p msg sig ctx pk = .ok out) :
    RunsTo distProgram distGlobals "verifyCore"
      [verifiedPrimsJS, encParams p, .bytes msg, .bytes sig, .bytes ctx, .bytes pk] (.bool out) := by
  unfold Generated.Core.verifyCore at hts
  ts_step hts clen hlen
  have hlenEq : clen = ctx.length := by unfold tsBytesLen at hlen; split at hlen <;> cases hlen; rfl
  have hlenSafe : clen ≤ MAX_SAFE := by unfold tsBytesLen at hlen; split at hlen <;> cases hlen; unfold MAX_SAFE MAX_SAFE_INT at *; omega
  apply runsTo_intro (f := fn_verifyCore) rfl rfl; dsimp only [fn_verifyCore]
  by_cases hgt : clen > 255
  · simp only [hgt, ↓reduceIte] at hts; cases hts
    refine exec_seq_ret (exec_if_true ?_ (exec_seq_ret (exec_ret (by js_eval))))
    rw [show true = decide (clen > 255) by simp [hgt]]
    exact eval_gt_nat (by js_eval) (by js_eval) hlenSafe (by unfold MAX_SAFE; omega)
  · simp only [hgt, ↓reduceIte] at hts
    ts_step hts mPrime hwc
    have hmPrime : mPrime.length ≤ 2 ^ 47 := by rw [withContext_len hwc]; omega
    refine exec_seq (exec_if_false ?_ exec_nil) ?_
    · rw [show false = decide (clen > 255) by simp [hgt]]
      exact eval_gt_nat (by js_eval) (by js_eval) hlenSafe (by unfold MAX_SAFE; omega)
    · js_straight_with [eval_withContext, eval_verifyInternalCore]

end CoreJS.BridgeCore

