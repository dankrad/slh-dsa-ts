import Wasm.ProofSlhDsa
import PublicJS.ApiProofs

/-!
# End-to-End Verification of the Public SLH-DSA API (`dist/params.js` + `dist/index.js` + Wasm)

Instantiates every theorem in `PublicJS.ApiProofs` with the proved 42-function static-memory
WebAssembly module contract (`Wasm.ProofSlhDsa.slhDsaWasmContract`). The resulting theorems
have zero unproved contract parameters:
- Verified binary Wasm codec round-trip on the emitted `SLH_DSA_WASM_BYTES`.
- Module boot (`new WebAssembly.Module` + `new WebAssembly.Instance` + `PARAMETERS` + `memView`).
- Functional correctness against vendored FIPS 205 `Spec` for all 12 parameter sets and all
  messages up to `MAX_SAFE` (`2^53 - 1` bytes) via fixed-memory 64 KiB streaming.
- Universal constant-time leakage (`WasmLeak` traces independent of secret keys, randomness,
  and secret message contents) for `keygenInternal`, `signInternal`, and `sign`.
- Persistent `WebAssembly.Memory` hygiene (`SlhConstantsOK` + full scratch and I/O wipe via
  `try/finally`) across consecutive calls, plus `TypeError` / `RangeError` / `false` rejections.
- End-to-end sequential round-trip completeness over one persistent `PubState`.
-/

namespace Proofs.PublicDistVerified

open CoreJS
open PublicJS
open PublicJS.Rules
open PublicJS.ApiProofs
open Generated.PublicDistAst
open Wasm
open Wasm.SlhDsaModule
open Wasm.SlhRules
open Wasm.ProofSlhDsa

/-- The emitted `SLH_DSA_WASM_BYTES` decodes back to `slhDsaModule.stripNames`. -/
theorem slhDsaWasm_codec_verified :
    Wasm.Decode.decodeModule (slhDsaWasmBitVecs.map UInt8.ofBitVec) =
      .ok slhDsaModule.stripNames :=
  slhDsaWasmBitVecs_roundtrip

/-- Top-level module boot establishes `PubStateOK` (decoded Wasm module, valid constants,
zeroed scratch & I/O, 4-page memory). -/
theorem publicDist_boots_verified (rngTape : List (List (BitVec 8))) :
    PBootsTo publicDistProgram slhDsaWasmBitVecs rngTape
      (bootedGenv slhDsaWasmBitVecs) (bootedState rngTape) ∧
    PubStateOK (bootedState rngTape) :=
  publicDist_boots rngTape

/-- `getParameters` returns the frozen parameter object for all 12 FIPS 205 parameter sets. -/
theorem publicDist_getParameters_verified (st : PubState) (pid : Nat) (hpid : pid < 12) :
    PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "getParameters"
      [.str (paramNameOfId pid)] st (.val (paramObjVal pid) st) :=
  getParameters_valid slhDsaWasmBitVecs st pid hpid

/-- `getParameters` throws `RangeError` for any unknown parameter name. -/
theorem publicDist_getParameters_unknown_throws (st : PubState) (s : String)
    (hunk : pObjGet parametersTableFields s = none) :
    PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "getParameters" [.str s] st
      (.thrown .rangeError ("Unknown SLH-DSA parameter set: " ++ s) st) :=
  getParameters_unknown_str slhDsaWasmBitVecs st s hunk

/-- `keygenInternal` in `dist/index.js` matches `Spec.slhKeygenInternal`, preserves `PubStateOK`,
and emits a secret-independent `WasmLeak` trace. -/
theorem publicDist_keygenInternal_verified
    (pid : Nat) (hpid : pid < 12)
    (skSeed skPrf pkSeed : Spec.Bytes)
    (h1 : skSeed.length = (paramOfId pid).n)
    (h2 : skPrf.length = (paramOfId pid).n)
    (h3 : pkSeed.length = (paramOfId pid).n)
    (st : PubState) (hst : PubStateOK st) :
    ∃ mem',
      let kp := Spec.slhKeygenInternal (paramOfId pid) skSeed skPrf pkSeed
      PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "keygenInternal"
        [.str (paramNameOfId pid), .bytes skSeed, .bytes skPrf, .bytes pkSeed] st
        (.val (.obj [("secretKey", .bytes kp.1), ("publicKey", .bytes kp.2)])
          { st with wasmMem := mem', leak := st.leak ++ keygenInternalTrace slhDsaWasmContract pid }) ∧
      PubStateOK { st with wasmMem := mem', leak := st.leak ++ keygenInternalTrace slhDsaWasmContract pid } :=
  keygenInternal_verified slhDsaWasmContract slhDsaWasmBitVecs pid hpid skSeed skPrf pkSeed h1 h2 h3 st hst

/-- `keygen` in `dist/index.js` fills 3 × `n` bytes directly into Wasm linear memory via
`randomFillSync` (zero JS-heap seed allocation), matches `Spec.slhKeygenInternal`, and
preserves `PubStateOK` (full scratch & I/O wipe). -/
theorem publicDist_keygen_verified
    (pid : Nat) (hpid : pid < 12)
    (skSeed skPrf pkSeed : Spec.Bytes) (restRng : List (List (BitVec 8)))
    (h1 : skSeed.length = (paramOfId pid).n)
    (h2 : skPrf.length = (paramOfId pid).n)
    (h3 : pkSeed.length = (paramOfId pid).n)
    (st : PubState) (hst : PubStateOK st)
    (htape : st.rngTape = skSeed :: skPrf :: pkSeed :: restRng) :
    ∃ mem',
      let kp := Spec.slhKeygenInternal (paramOfId pid) skSeed skPrf pkSeed
      let st' : PubState := { st with wasmMem := mem', rngTape := restRng, leak := st.leak ++ keygenInternalTrace slhDsaWasmContract pid }
      PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "keygen" [.str (paramNameOfId pid)] st
        (.val (.obj [("secretKey", .bytes kp.1), ("publicKey", .bytes kp.2)]) st') ∧
      PubStateOK st' :=
  keygen_verified slhDsaWasmContract slhDsaWasmBitVecs pid hpid skSeed skPrf pkSeed restRng h1 h2 h3 st hst htape

/-- `signInternal` in `dist/index.js` matches `Spec.slhSignInternal` for all messages up to
`MAX_SAFE` bytes (streaming in 64 KiB chunks), preserves `PubStateOK`, and is constant-time. -/
theorem publicDist_signInternal_verified
    (pid : Nat) (hpid : pid < 12)
    (msg sk : Spec.Bytes) (optRand : Option Spec.Bytes)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hsk : sk.length = 4 * (paramOfId pid).n)
    (hrand : ∀ r, optRand = some r → r.length = (paramOfId pid).n)
    (st : PubState) (hst : PubStateOK st) :
    let p := paramOfId pid
    let addrnd := optRand.getD (Spec.block p sk 2)
    let optArg : PVal := optRandVal optRand
    ∃ mem',
      let st' : PubState := { st with wasmMem := mem', leak := st.leak ++ signInternalTrace slhDsaWasmContract pid msg.length }
      PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "signInternal"
        [.str (paramNameOfId pid), .bytes msg, .bytes sk, optArg] st
        (.val (.bytes (Spec.slhSignInternal p msg sk addrnd)) st') ∧
      PubStateOK st' :=
  signInternal_verified slhDsaWasmContract slhDsaWasmBitVecs pid hpid msg sk optRand hmsg hsk hrand st hst

/-- `sign` in `dist/index.js` (deterministic, hedged, or explicit randomness, with optional
`context ≤ 255` bytes) matches `Spec.slhSign` for all messages up to `MAX_SAFE` bytes. -/
theorem publicDist_sign_verified
    (pid : Nat) (hpid : pid < 12)
    (msg sk : Spec.Bytes) (ctxOpt : Option Spec.Bytes) (rmode : SignRandMode)
    (optsFields : List (String × PVal))
    (hOptCtx : pObjGet optsFields "context" = ctxOpt.map PVal.bytes)
    (hOptRand : pObjGet optsFields "randomness" = rmode.val)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hsk : sk.length = 4 * (paramOfId pid).n)
    (hctx : (ctxOpt.getD []).length ≤ 255)
    (st : PubState) (hst : PubStateOK st)
    (hrm : rmode.Valid (paramOfId pid) st) :
    let p := paramOfId pid
    let ctx := ctxOpt.getD []
    let addrnd := rmode.addrnd p sk
    ∃ mem' sig,
      Spec.slhSign p msg ctx sk addrnd = some sig ∧
      let st' : PubState := { st with
        wasmMem := mem',
        rngTape := rmode.nextRng st,
        leak := st.leak ++ signTrace slhDsaWasmContract pid ctx.length msg.length }
      PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "sign"
        [.str (paramNameOfId pid), .bytes msg, .bytes sk, .obj optsFields] st
        (.val (.bytes sig) st') ∧
      PubStateOK st' :=
  sign_verified slhDsaWasmContract slhDsaWasmBitVecs pid hpid msg sk ctxOpt rmode optsFields
    hOptCtx hOptRand hmsg hsk hctx st hst hrm

/-- `sign` throws `RangeError` when `context.length > 255`. -/
theorem publicDist_sign_context_too_long
    (pid : Nat) (hpid : pid < 12)
    (msg sk ctx : Spec.Bytes) (optsFields : List (String × PVal))
    (hOptCtx : pObjGet optsFields "context" = some (.bytes ctx))
    (hsk : sk.length = 4 * (paramOfId pid).n)
    (hctxS : ctx.length ≤ MAX_SAFE) (hctxBig : ctx.length > 255)
    (st : PubState) :
    PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "sign"
      [.str (paramNameOfId pid), .bytes msg, .bytes sk, .obj optsFields] st
      (.thrown .rangeError "context must contain at most 255 bytes" st) :=
  sign_context_too_long slhDsaWasmBitVecs pid hpid msg sk ctx optsFields hOptCtx hsk hctxS hctxBig st

/-- `verifyInternal` in `dist/index.js` matches `Spec.slhVerifyInternal` for all messages up to
`MAX_SAFE` bytes and preserves `PubStateOK`. -/
theorem publicDist_verifyInternal_verified
    (pid : Nat) (hpid : pid < 12)
    (msg sig pk : Spec.Bytes)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hsig : sig.length = (paramOfId pid).sigBytes)
    (hpk : pk.length = 2 * (paramOfId pid).n)
    (st : PubState) (hst : PubStateOK st) :
    let p := paramOfId pid
    ∃ mem' tr,
      let st' : PubState := { st with wasmMem := mem', leak := st.leak ++ tr }
      PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "verifyInternal"
        [.str (paramNameOfId pid), .bytes msg, .bytes sig, .bytes pk] st
        (.val (.bool (Spec.slhVerifyInternal p msg sig pk)) st') ∧
      PubStateOK st' :=
  verifyInternal_verified slhDsaWasmContract slhDsaWasmBitVecs pid hpid msg sig pk hmsg hsig hpk st hst

/-- `verifyInternal` returns `false` on malformed or wrong-length inputs without modifying state. -/
theorem publicDist_verifyInternal_rejects_bad_inputs
    (pid : Nat) (hpid : pid < 12)
    (vMsg vSig vPk : PVal)
    (hbad :
      (∀ bs, vMsg ≠ .bytes bs) ∨
      (∀ bs, vSig ≠ .bytes bs) ∨
      (∀ bs, vPk ≠ .bytes bs) ∨
      (∃ bs, vPk = .bytes bs ∧ bs.length ≤ MAX_SAFE ∧ bs.length ≠ 2 * (paramOfId pid).n) ∨
      (∃ bs, vSig = .bytes bs ∧ bs.length ≤ MAX_SAFE ∧ bs.length ≠ (paramOfId pid).sigBytes))
    (hPkS : ∀ bs, vPk = .bytes bs → bs.length ≤ MAX_SAFE)
    (hSigS : ∀ bs, vSig = .bytes bs → bs.length ≤ MAX_SAFE)
    (hNoMV : vMsg ≠ .memView ∧ vSig ≠ .memView ∧ vPk ≠ .memView)
    (st : PubState) :
    PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "verifyInternal"
      [.str (paramNameOfId pid), vMsg, vSig, vPk] st (.val (.bool false) st) :=
  verifyInternal_rejects_bad_inputs slhDsaWasmBitVecs pid hpid vMsg vSig vPk hbad hPkS hSigS hNoMV st

/-- `verify` in `dist/index.js` matches `Spec.slhVerify` for all messages up to `MAX_SAFE` bytes
and `ctx.length ≤ 255`, preserving `PubStateOK`. -/
theorem publicDist_verify_verified
    (pid : Nat) (hpid : pid < 12)
    (msg sig pk ctx : Spec.Bytes)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hsig : sig.length = (paramOfId pid).sigBytes)
    (hpk : pk.length = 2 * (paramOfId pid).n)
    (hctx : ctx.length ≤ 255)
    (st : PubState) (hst : PubStateOK st) :
    let p := paramOfId pid
    ∃ mem' tr,
      let st' : PubState := { st with wasmMem := mem', leak := st.leak ++ tr }
      PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "verify"
        [.str (paramNameOfId pid), .bytes msg, .bytes sig, .bytes pk, .bytes ctx] st
        (.val (.bool (Spec.slhVerify p msg sig ctx pk)) st') ∧
      PubStateOK st' :=
  verify_verified slhDsaWasmContract slhDsaWasmBitVecs pid hpid msg sig pk ctx hmsg hsig hpk hctx st hst

/-- `verify` returns `false` on malformed inputs, wrong key/signature lengths, or `ctx > 255`. -/
theorem publicDist_verify_rejects_bad_inputs
    (pid : Nat) (hpid : pid < 12)
    (vMsg vSig vPk vCtx : PVal)
    (hbad :
      (∀ bs, vMsg ≠ .bytes bs) ∨
      (∀ bs, vSig ≠ .bytes bs) ∨
      (∀ bs, vPk ≠ .bytes bs) ∨
      (∀ bs, vCtx ≠ .bytes bs) ∨
      (∃ bs, vPk = .bytes bs ∧ bs.length ≤ MAX_SAFE ∧ bs.length ≠ 2 * (paramOfId pid).n) ∨
      (∃ bs, vSig = .bytes bs ∧ bs.length ≤ MAX_SAFE ∧ bs.length ≠ (paramOfId pid).sigBytes) ∨
      (∃ bs, vCtx = .bytes bs ∧ bs.length ≤ MAX_SAFE ∧ bs.length > 255))
    (hPkS : ∀ bs, vPk = .bytes bs → bs.length ≤ MAX_SAFE)
    (hSigS : ∀ bs, vSig = .bytes bs → bs.length ≤ MAX_SAFE)
    (hCtxS : ∀ bs, vCtx = .bytes bs → bs.length ≤ MAX_SAFE)
    (hCtxNotUndef : vCtx ≠ .undef)
    (hNoMV : vMsg ≠ .memView ∧ vSig ≠ .memView ∧ vPk ≠ .memView ∧ vCtx ≠ .memView)
    (st : PubState) :
    PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "verify"
      [.str (paramNameOfId pid), vMsg, vSig, vPk, vCtx] st (.val (.bool false) st) :=
  verify_rejects_bad_inputs slhDsaWasmBitVecs pid hpid vMsg vSig vPk vCtx
    hbad hPkS hSigS hCtxS hCtxNotUndef hNoMV st

/-- Universal constant-time leakage for `keygen`: the Wasm trace depends only on `pid`,
with ephemeral seeds written directly into Wasm linear memory via `randomFillSync` and wiped
in `finally`. -/
theorem publicDist_keygen_ct_universal (pid : Nat) (hpid : pid < 12) :
    ∃ tr, ∀ (skSeed skPrf pkSeed : Spec.Bytes) (restRng : List (List (BitVec 8))) (st : PubState),
      skSeed.length = (paramOfId pid).n →
      skPrf.length = (paramOfId pid).n →
      pkSeed.length = (paramOfId pid).n →
      PubStateOK st →
      st.rngTape = skSeed :: skPrf :: pkSeed :: restRng →
      ∃ mem',
        let kp := Spec.slhKeygenInternal (paramOfId pid) skSeed skPrf pkSeed
        PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "keygen"
          [.str (paramNameOfId pid)] st
          (.val (.obj [("secretKey", .bytes kp.1), ("publicKey", .bytes kp.2)])
            { st with wasmMem := mem', rngTape := restRng, leak := st.leak ++ tr }) ∧
        PubStateOK { st with wasmMem := mem', rngTape := restRng, leak := st.leak ++ tr } :=
  keygen_ct_universal slhDsaWasmContract slhDsaWasmBitVecs pid hpid

/-- Universal constant-time leakage for `keygenInternal`: the Wasm trace depends only on `pid`. -/
theorem publicDist_keygenInternal_ct_universal (pid : Nat) (hpid : pid < 12) :
    ∃ tr, ∀ (skSeed skPrf pkSeed : Spec.Bytes) (st : PubState),
      skSeed.length = (paramOfId pid).n →
      skPrf.length = (paramOfId pid).n →
      pkSeed.length = (paramOfId pid).n →
      PubStateOK st →
      ∃ mem',
        let kp := Spec.slhKeygenInternal (paramOfId pid) skSeed skPrf pkSeed
        PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "keygenInternal"
          [.str (paramNameOfId pid), .bytes skSeed, .bytes skPrf, .bytes pkSeed] st
          (.val (.obj [("secretKey", .bytes kp.1), ("publicKey", .bytes kp.2)])
            { st with wasmMem := mem', leak := st.leak ++ tr }) ∧
        PubStateOK { st with wasmMem := mem', leak := st.leak ++ tr } :=
  keygenInternal_ct_universal slhDsaWasmContract slhDsaWasmBitVecs pid hpid

/-- Universal constant-time leakage for `signInternal`: the Wasm trace depends only on
`(pid, msg.length)`, never on secret keys, randomness, or message bytes. -/
theorem publicDist_signInternal_ct_universal
    (pid msgLen : Nat) (hpid : pid < 12) (hmsgLen : msgLen ≤ MAX_SAFE) :
    ∃ tr, ∀ (msg sk : Spec.Bytes) (optRand : Option Spec.Bytes) (st : PubState),
      msg.length = msgLen →
      sk.length = 4 * (paramOfId pid).n →
      (∀ r, optRand = some r → r.length = (paramOfId pid).n) →
      PubStateOK st →
      let p := paramOfId pid
      let addrnd := optRand.getD (Spec.block p sk 2)
      let optArg : PVal := optRandVal optRand
      ∃ mem',
        PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "signInternal"
          [.str (paramNameOfId pid), .bytes msg, .bytes sk, optArg] st
          (.val (.bytes (Spec.slhSignInternal p msg sk addrnd))
            { st with wasmMem := mem', leak := st.leak ++ tr }) ∧
        PubStateOK { st with wasmMem := mem', leak := st.leak ++ tr } :=
  signInternal_ct_universal slhDsaWasmContract slhDsaWasmBitVecs pid msgLen hpid hmsgLen

/-- Universal constant-time leakage for `sign`: the Wasm trace depends only on
`(pid, ctx.length, msg.length)`, never on secret keys, randomness, context bytes, or message bytes. -/
theorem publicDist_sign_ct_universal
    (pid ctxLen msgLen : Nat) (hpid : pid < 12) (hctxLen : ctxLen ≤ 255) (hmsgLen : msgLen ≤ MAX_SAFE) :
    ∃ tr, ∀ (msg sk : Spec.Bytes) (ctxOpt : Option Spec.Bytes) (rmode : SignRandMode)
      (optsFields : List (String × PVal)) (st : PubState),
      msg.length = msgLen →
      (ctxOpt.getD []).length = ctxLen →
      pObjGet optsFields "context" = ctxOpt.map PVal.bytes →
      pObjGet optsFields "randomness" = rmode.val →
      sk.length = 4 * (paramOfId pid).n →
      PubStateOK st →
      rmode.Valid (paramOfId pid) st →
      let p := paramOfId pid
      let ctx := ctxOpt.getD []
      let addrnd := rmode.addrnd p sk
      ∃ mem' sig,
        Spec.slhSign p msg ctx sk addrnd = some sig ∧
        PRunsTo publicDistProgram (bootedGenv slhDsaWasmBitVecs) "sign"
          [.str (paramNameOfId pid), .bytes msg, .bytes sk, .obj optsFields] st
          (.val (.bytes sig)
            { st with wasmMem := mem', rngTape := rmode.nextRng st, leak := st.leak ++ tr }) ∧
        PubStateOK { st with wasmMem := mem', rngTape := rmode.nextRng st, leak := st.leak ++ tr } :=
  sign_ct_universal slhDsaWasmContract slhDsaWasmBitVecs pid ctxLen msgLen hpid hctxLen hmsgLen

/-- End-to-end sequential round-trip completeness (`boot` -> `keygenInternal` -> `signInternal`
-> `verifyInternal`) over one persistent `PubState` for all 12 parameter sets and messages
up to `MAX_SAFE` bytes. -/
theorem publicDist_roundtrip_internal_complete_verified
    (pid : Nat) (hpid : pid < 12)
    (skSeed skPrf pkSeed msg : Spec.Bytes) (optRand : Option Spec.Bytes)
    (h1 : skSeed.length = (paramOfId pid).n)
    (h2 : skPrf.length = (paramOfId pid).n)
    (h3 : pkSeed.length = (paramOfId pid).n)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hrand : ∀ r, optRand = some r → r.length = (paramOfId pid).n) :
    let optArg : PVal := optRandVal optRand
    ∃ genv st0 st1 st2 st3 sk pk sig,
      PBootsTo publicDistProgram slhDsaWasmBitVecs [] genv st0 ∧
      PRunsTo publicDistProgram genv "keygenInternal"
        [.str (paramNameOfId pid), .bytes skSeed, .bytes skPrf, .bytes pkSeed] st0
        (.val (.obj [("secretKey", .bytes sk), ("publicKey", .bytes pk)]) st1) ∧
      PRunsTo publicDistProgram genv "signInternal"
        [.str (paramNameOfId pid), .bytes msg, .bytes sk, optArg] st1
        (.val (.bytes sig) st2) ∧
      PRunsTo publicDistProgram genv "verifyInternal"
        [.str (paramNameOfId pid), .bytes msg, .bytes sig, .bytes pk] st2
        (.val (.bool true) st3) ∧
      PubStateOK st3 :=
  publicDist_roundtrip_internal_complete slhDsaWasmContract pid hpid skSeed skPrf pkSeed msg optRand h1 h2 h3 hmsg hrand

/-- End-to-end sequential round-trip completeness (`boot` -> `keygen` -> `sign` -> `verify`)
over one persistent `PubState` (including direct-to-Wasm `randomFillSync` RNG tape) for all 12 parameter sets
and messages up to `MAX_SAFE` bytes. -/
theorem publicDist_roundtrip_complete_verified
    (pid : Nat) (hpid : pid < 12)
    (skSeed skPrf pkSeed msg ctx hedgedRng : Spec.Bytes)
    (h1 : skSeed.length = (paramOfId pid).n)
    (h2 : skPrf.length = (paramOfId pid).n)
    (h3 : pkSeed.length = (paramOfId pid).n)
    (h4 : hedgedRng.length = (paramOfId pid).n)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hctx : ctx.length ≤ 255) :
    ∃ genv st0 st1 st2 st3 sk pk sig,
      PBootsTo publicDistProgram slhDsaWasmBitVecs [skSeed, skPrf, pkSeed, hedgedRng] genv st0 ∧
      PRunsTo publicDistProgram genv "keygen" [.str (paramNameOfId pid)] st0
        (.val (.obj [("secretKey", .bytes sk), ("publicKey", .bytes pk)]) st1) ∧
      PRunsTo publicDistProgram genv "sign"
        [.str (paramNameOfId pid), .bytes msg, .bytes sk, .obj [("context", .bytes ctx)]] st1
        (.val (.bytes sig) st2) ∧
      PRunsTo publicDistProgram genv "verify"
        [.str (paramNameOfId pid), .bytes msg, .bytes sig, .bytes pk, .bytes ctx] st2
        (.val (.bool true) st3) ∧
      PubStateOK st3 :=
  publicDist_roundtrip_complete slhDsaWasmContract pid hpid skSeed skPrf pkSeed msg ctx hedgedRng h1 h2 h3 h4 hmsg hctx

end Proofs.PublicDistVerified
