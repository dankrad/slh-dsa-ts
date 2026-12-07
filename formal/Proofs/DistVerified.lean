import CoreJS.BridgeCore
import Proofs.SlhDsa

/-!
# End-to-End Compiled JavaScript Verification (`dist/{params,primitives,core}.js`)

Connects the deep-embedded ECMA-262 operational semantics (`CoreJS`) executing the compiled
JavaScript AST (`Generated.DistAst.distProgram`) directly to the vendored FIPS 205 specification
(`Spec`) for all 12 parameter sets, with zero external hash-function assumptions and zero
intermediate `CoreTS` mention in the final theorem statements.
-/

namespace Proofs.DistVerified

open CoreTS
open CoreJS
open CoreJS.Rules
open CoreJS.DistGlobals
open CoreJS.BridgeCore
open Generated.DistAst
open Proofs.Params
open Proofs.SlhDsa

/-- End-to-end functional correctness and round-trip completeness of compiled
`dist/{params,primitives,core}.js` (`distProgram`) executed under `CoreJS` semantics
against the FIPS 205 `Spec` for parameter constant `constName`. -/
def DistVerified (constName : String) (sp : Spec.Params) : Prop :=
  ∃ globals primVal paramVal,
    (∃ fuel, evalConsts distProgram fuel = .ok globals) ∧
    envLookup globals "VERIFIED_PRIMITIVES" = some primVal ∧
    envLookup globals constName = some paramVal ∧
    -- 1. Keygen (internal)
    (∀ skSeed skPrf pkSeed, skSeed.length = sp.n → skPrf.length = sp.n → pkSeed.length = sp.n →
      let (sk, pk) := Spec.slhKeygenInternal sp skSeed skPrf pkSeed
      RunsTo distProgram globals "keygenInternalCore"
        [primVal, paramVal, .bytes skSeed, .bytes skPrf, .bytes pkSeed]
        (.obj [("secretKey", .bytes sk), ("publicKey", .bytes pk)])) ∧
    -- 2. Sign (internal)
    (∀ msg sk addrnd, msg.length ≤ 2 ^ 47 → sk.length = 4 * sp.n → addrnd.length = sp.n →
      RunsTo distProgram globals "signInternalCore"
        [primVal, paramVal, .bytes msg, .bytes sk, .bytes addrnd]
        (.bytes (Spec.slhSignInternal sp msg sk addrnd))) ∧
    -- 3. Verify (internal)
    (∀ msg sig pk, msg.length ≤ 2 ^ 47 → sig.length ≤ MAX_SAFE_INT → pk.length = 2 * sp.n →
      RunsTo distProgram globals "verifyInternalCore"
        [primVal, paramVal, .bytes msg, .bytes sig, .bytes pk]
        (.bool (Spec.slhVerifyInternal sp msg sig pk))) ∧
    -- 4. Sign (FIPS 205 pure external with context)
    (∀ msg ctx sk addrnd, msg.length ≤ 2 ^ 46 → ctx.length ≤ MAX_SAFE_INT → sk.length = 4 * sp.n → addrnd.length = sp.n →
      RunsTo distProgram globals "signCore"
        [primVal, paramVal, .bytes msg, .bytes ctx, .bytes sk, .bytes addrnd]
        (encOptBytes (Spec.slhSign sp msg ctx sk addrnd))) ∧
    -- 5. Verify (FIPS 205 pure external with context)
    (∀ msg sig ctx pk, msg.length ≤ 2 ^ 46 → ctx.length ≤ MAX_SAFE_INT → sig.length ≤ MAX_SAFE_INT → pk.length = 2 * sp.n →
      RunsTo distProgram globals "verifyCore"
        [primVal, paramVal, .bytes msg, .bytes sig, .bytes ctx, .bytes pk]
        (.bool (Spec.slhVerify sp msg sig ctx pk))) ∧
    -- 6. End-to-end round-trip completeness (internal) directly in CoreJS
    (∀ skSeed skPrf pkSeed msg addrnd,
      skSeed.length = sp.n → skPrf.length = sp.n → pkSeed.length = sp.n →
      msg.length ≤ 2 ^ 47 → addrnd.length = sp.n →
      ∃ sk pk sig,
        RunsTo distProgram globals "keygenInternalCore"
          [primVal, paramVal, .bytes skSeed, .bytes skPrf, .bytes pkSeed]
          (.obj [("secretKey", .bytes sk), ("publicKey", .bytes pk)]) ∧
        RunsTo distProgram globals "signInternalCore"
          [primVal, paramVal, .bytes msg, .bytes sk, .bytes addrnd]
          (.bytes sig) ∧
        RunsTo distProgram globals "verifyInternalCore"
          [primVal, paramVal, .bytes msg, .bytes sig, .bytes pk]
          (.bool true)) ∧
    -- 7. End-to-end round-trip completeness (pure external, ctx.length ≤ 255) directly in CoreJS
    (∀ skSeed skPrf pkSeed msg ctx addrnd,
      skSeed.length = sp.n → skPrf.length = sp.n → pkSeed.length = sp.n →
      msg.length ≤ 2 ^ 46 → ctx.length ≤ 255 → addrnd.length = sp.n →
      ∃ sk pk sig,
        RunsTo distProgram globals "keygenInternalCore"
          [primVal, paramVal, .bytes skSeed, .bytes skPrf, .bytes pkSeed]
          (.obj [("secretKey", .bytes sk), ("publicKey", .bytes pk)]) ∧
        RunsTo distProgram globals "signCore"
          [primVal, paramVal, .bytes msg, .bytes ctx, .bytes sk, .bytes addrnd]
          (.bytes sig) ∧
        RunsTo distProgram globals "verifyCore"
          [primVal, paramVal, .bytes msg, .bytes sig, .bytes ctx, .bytes pk]
          (.bool true))

private theorem mk_dist_verified
    (constName : String) (genParam : TSM Parameters) (sp : Spec.Params)
    (hconst : envLookup distGlobals constName = some (encParamsTSM genParam))
    (hmEx : ∃ p, genParam = .ok p ∧ ParamsMatch p sp)
    (hsc : SelfContainedCorrect genParam sp)
    (hn : sp.n ≤ 64) (hh : sp.h ≤ 128) (hd : sp.d ≤ 32) (hhp : sp.hp < 31)
    (ha : sp.a < 31) (hk : sp.k ≤ 64) (hm' : sp.m ≤ 64) (hlgw : sp.lgw = 4) :
    DistVerified constName sp := by
  rcases hmEx with ⟨p, hok, hm⟩
  rcases hsc with ⟨p', hok', hkg, hsi, hvi, hs, hv, hrtInt, hrtExt⟩
  have hpEq : p' = p := by rw [hok] at hok'; cases hok'; rfl
  subst p'
  have hpB : ParamsBounds p := paramsBounds_of_match hm hn hh hd hhp ha hk hm' hlgw
  have hparamLookup : envLookup distGlobals constName = some (encParams p) := by
    rw [hconst]; simp [encParamsTSM, hok]
  refine ⟨distGlobals, verifiedPrimsJS, encParams p, evalConsts_distProgram,
    distGlobals_VERIFIED_PRIMITIVES, hparamLookup, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro skSeed skPrf pkSeed h1 h2 h3
    exact keygenInternalCore_runsTo p hpB skSeed skPrf pkSeed _ (by omega) (by omega)
      (hkg skSeed skPrf pkSeed h1 h2 h3)
  · intro msg sk addrnd hmsg hsk hadd
    exact signInternalCore_runsTo p hpB msg sk addrnd _ hmsg (by omega)
      (hsi msg sk addrnd hmsg hsk hadd)
  · intro msg sig pk hmsg hsig hpk
    exact verifyInternalCore_runsTo p hpB msg sig pk _ hmsg
      (hvi msg sig pk hmsg hsig hpk)
  · intro msg ctx sk addrnd hmsg hctx hsk hadd
    exact signCore_runsTo p hpB msg ctx sk addrnd _ hmsg (by omega)
      (hs msg ctx sk addrnd hmsg hctx hsk hadd)
  · intro msg sig ctx pk hmsg hctx hsig hpk
    exact verifyCore_runsTo p hpB msg sig ctx pk _ hmsg
      (hv msg sig ctx pk hmsg hctx hsig hpk)
  · intro skSeed skPrf pkSeed msg addrnd h1 h2 h3 hmsg hadd
    rcases hrtInt skSeed skPrf pkSeed msg addrnd h1 h2 h3 hmsg hadd with ⟨kp, sig, hkgR, hsiR, hviR⟩
    exact ⟨kp.secretKey, kp.publicKey, sig,
      keygenInternalCore_runsTo p hpB skSeed skPrf pkSeed kp (by omega) (by omega) hkgR,
      signInternalCore_runsTo p hpB msg kp.secretKey addrnd sig hmsg (by omega) hsiR,
      verifyInternalCore_runsTo p hpB msg sig kp.publicKey true hmsg hviR⟩
  · intro skSeed skPrf pkSeed msg ctx addrnd h1 h2 h3 hmsg hctx hadd
    rcases hrtExt skSeed skPrf pkSeed msg ctx addrnd h1 h2 h3 hmsg hctx hadd with ⟨kp, sig, hkgR, hsR, hvR⟩
    exact ⟨kp.secretKey, kp.publicKey, sig,
      keygenInternalCore_runsTo p hpB skSeed skPrf pkSeed kp (by omega) (by omega) hkgR,
      signCore_runsTo p hpB msg ctx kp.secretKey addrnd (some sig) hmsg (by omega) hsR,
      verifyCore_runsTo p hpB msg sig ctx kp.publicKey true hmsg hvR⟩

theorem dist_slh_dsa_sha2_128s_verified : DistVerified "SLH_DSA_SHA2_128S" Spec.sha2_128s :=
  mk_dist_verified _ _ _ rfl sha2_128s_matches slh_dsa_sha2_128s_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

theorem dist_slh_dsa_sha2_128f_verified : DistVerified "SLH_DSA_SHA2_128F" Spec.sha2_128f :=
  mk_dist_verified _ _ _ rfl sha2_128f_matches slh_dsa_sha2_128f_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

theorem dist_slh_dsa_sha2_192s_verified : DistVerified "SLH_DSA_SHA2_192S" Spec.sha2_192s :=
  mk_dist_verified _ _ _ rfl sha2_192s_matches slh_dsa_sha2_192s_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

theorem dist_slh_dsa_sha2_192f_verified : DistVerified "SLH_DSA_SHA2_192F" Spec.sha2_192f :=
  mk_dist_verified _ _ _ rfl sha2_192f_matches slh_dsa_sha2_192f_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

theorem dist_slh_dsa_sha2_256s_verified : DistVerified "SLH_DSA_SHA2_256S" Spec.sha2_256s :=
  mk_dist_verified _ _ _ rfl sha2_256s_matches slh_dsa_sha2_256s_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

theorem dist_slh_dsa_sha2_256f_verified : DistVerified "SLH_DSA_SHA2_256F" Spec.sha2_256f :=
  mk_dist_verified _ _ _ rfl sha2_256f_matches slh_dsa_sha2_256f_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

theorem dist_slh_dsa_shake_128s_verified : DistVerified "SLH_DSA_SHAKE_128S" Spec.shake_128s :=
  mk_dist_verified _ _ _ rfl shake_128s_matches slh_dsa_shake_128s_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

theorem dist_slh_dsa_shake_128f_verified : DistVerified "SLH_DSA_SHAKE_128F" Spec.shake_128f :=
  mk_dist_verified _ _ _ rfl shake_128f_matches slh_dsa_shake_128f_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

theorem dist_slh_dsa_shake_192s_verified : DistVerified "SLH_DSA_SHAKE_192S" Spec.shake_192s :=
  mk_dist_verified _ _ _ rfl shake_192s_matches slh_dsa_shake_192s_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

theorem dist_slh_dsa_shake_192f_verified : DistVerified "SLH_DSA_SHAKE_192F" Spec.shake_192f :=
  mk_dist_verified _ _ _ rfl shake_192f_matches slh_dsa_shake_192f_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

theorem dist_slh_dsa_shake_256s_verified : DistVerified "SLH_DSA_SHAKE_256S" Spec.shake_256s :=
  mk_dist_verified _ _ _ rfl shake_256s_matches slh_dsa_shake_256s_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

theorem dist_slh_dsa_shake_256f_verified : DistVerified "SLH_DSA_SHAKE_256F" Spec.shake_256f :=
  mk_dist_verified _ _ _ rfl shake_256f_matches slh_dsa_shake_256f_self_contained
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

end Proofs.DistVerified

