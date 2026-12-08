import Wasm.ProofSlhCore
import Wasm.ProofSlhStream
import PublicJS.ApiProofs

/-!
# End-to-End WebAssembly SLH-DSA Contract Assembly

Assembles the verified Wasm proofs from `Wasm.ProofSlhBase`, `Wasm.ProofSlhCore`, and
`Wasm.ProofSlhStream` into `slhDsaWasmContract : PublicJS.ApiProofs.SlhDsaWasmContract`,
discharging every export obligation for the 42-function static-memory FIPS 205 Wasm module
(`slhDsaModule`):
- verified binary codec round-trip (`slhDsaModule_codec_roundtrip`),
- functional correctness against vendored FIPS 205 `Spec` across all 12 parameter sets,
- universal constant-time leakage (`WasmLeak` traces independent of secret keys, randomness,
  and secret message contents),
- fixed-memory streaming up to `< 2^56` bytes (covering all JS `Uint8Array`s up to `MAX_SAFE`),
- `SlhConstantsOK` preservation and `ScratchZeroFull` zeroization.
-/

namespace Wasm.ProofSlhDsa

open Wasm
open Wasm.Rules
open Wasm.SlhDsaModule
open Wasm.SlhRules
open Wasm.ProofSlhBase
open Wasm.ProofSlhCore
open Wasm.ProofSlhStream
open CoreJS
open PublicJS
open PublicJS.ApiProofs

/-- Verified `SlhDsaWasmContract` instantiated by the proved Wasm exports of `slhDsaModule`. -/
def slhDsaWasmContract : SlhDsaWasmContract where
  StreamPrfInv  := fun pid sk rand ctx useCtx acc m =>
    pid < 12 ∧ ProofSlhStream.StreamPrfInv pid sk rand ctx useCtx acc m
  PrfDoneInv    := ProofSlhStream.PrfDoneInv
  StreamHmsgInv := fun pid r pkSeed pkRoot ctx useCtx acc m =>
    pid < 12 ∧ ProofSlhStream.StreamHmsgInv pid r pkSeed pkRoot ctx useCtx acc m
  HmsgDoneInv   := ProofSlhStream.HmsgDoneInv

  keygenTrace           := ProofSlhCore.keygenTrace
  prfInitTrace          := ProofSlhStream.prfInitTrace
  streamPrfUpdateTrace  := ProofSlhStream.streamPrfUpdateTrace
  prfFinalTrace         := ProofSlhStream.prfFinalTrace
  hmsgInitSignTrace     := ProofSlhStream.hmsgInitSignTrace
  streamHmsgUpdateTrace := ProofSlhStream.streamHmsgUpdateTrace
  hmsgFinalTrace        := ProofSlhStream.hmsgFinalTrace
  signFinishTrace       := ProofSlhCore.signFinishTrace
  zeroScratchTrace      := ProofSlhStream.zeroScratchTrace

  streamPrfInv_frame := fun ⟨hpid, hinv⟩ hfr =>
    ⟨hpid, ProofSlhStream.streamPrfInv_frame hpid hinv hfr⟩

  streamHmsgInv_frame := fun ⟨hpid, hinv⟩ hfr =>
    ⟨hpid, ProofSlhStream.streamHmsgInv_frame hpid hinv hfr⟩

  keygen_internal := fun pid hpid mem skSeed skPrf pkSeed hc hsz h1 h2 h3 hr1 hr2 hr3 => by
    obtain ⟨mem', hrun, hc', hsz', _, hsk, hpk⟩ :=
      fnSlhKeygenInternal_verified pid hpid mem skSeed skPrf pkSeed hc hsz h1 h2 h3 hr1 hr2 hr3
    exact ⟨mem', hrun, hc', hsz', hsk, hpk⟩

  prfmsg_init := fun pid hpid mem sk rand ctx useCtx hc hsz huse hsk hrand hrsk hrrand hrctx => by
    obtain ⟨mem', hrun, hc', hsz', hfr, hinv⟩ :=
      fnSlhPrfmsgInit_verified pid hpid mem sk rand ctx useCtx hc hsz huse hsk hrand hrsk hrrand hrctx
    exact ⟨mem', hrun, hc', hsz', hfr, ⟨hpid, hinv⟩⟩

  stream_update_prf := fun pid hpid mem sk rand ctx acc chunk useCtx hc hsz huse hinv hchunk hmax hr => by
    obtain ⟨mem', hrun, hc', hsz', hfr, hinv'⟩ :=
      fnSlhStreamUpdate_prf_verified pid hpid mem sk rand ctx acc chunk useCtx hc hsz huse
        (by simpa [CHUNK_SIZE] using hchunk)
        (by simp [MAX_SAFE] at hmax; omega)
        hinv.2 hr
    exact ⟨mem', hrun, hc', hsz', hfr, ⟨hpid, hinv'⟩⟩

  stream_update_hmsg := fun pid hpid mem r pkSeed pkRoot ctx acc chunk useCtx hc hsz huse hinv hchunk hmax hr => by
    obtain ⟨mem', hrun, hc', hsz', hfr, hinv'⟩ :=
      fnSlhStreamUpdate_hmsg_verified pid hpid mem r pkSeed pkRoot ctx acc chunk useCtx hc hsz huse
        (by simpa [CHUNK_SIZE] using hchunk)
        (by simp [MAX_SAFE] at hmax; omega)
        hinv.2 hr
    exact ⟨mem', hrun, hc', hsz', hfr, ⟨hpid, hinv'⟩⟩

  prfmsg_final := fun pid hpid mem sk rand ctx msg useCtx hc hsz huse hmax hinv => by
    exact fnSlhPrfmsgFinal_verified pid hpid mem sk rand ctx msg useCtx hc hsz huse
      (by simp [MAX_SAFE] at hmax; omega) hinv.2

  hmsg_init_sign := fun pid hpid mem r sk ctx useCtx hc hsz huse hr hsk hdone hrsk hrctx => by
    obtain ⟨mem', hrun, hc', hsz', hfr, hinv⟩ :=
      fnSlhHmsgInit_sign_verified pid hpid mem r sk ctx useCtx hc hsz huse hr hsk hdone hrsk hrctx
    exact ⟨mem', hrun, hc', hsz', hfr, ⟨hpid, hinv⟩⟩

  hmsg_init_verify := fun pid hpid mem sig pk ctx useCtx hc hsz huse hsig hpk hrsig hrpk hrctx => by
    obtain ⟨mem', hrun, hc', hsz', hfr, hinv⟩ :=
      fnSlhHmsgInit_verify_verified pid hpid mem pk sig ctx useCtx hc hsz huse hpk hsig hrpk hrsig hrctx
    exact ⟨mem', hmsgInitVerifyTrace pid ctx.length useCtx, hrun, hc', hsz', hfr, ⟨hpid, hinv⟩⟩

  hmsg_final := fun pid hpid mem r pkSeed pkRoot ctx msg useCtx hc hsz huse hmax hinv => by
    exact fnSlhHmsgFinal_verified pid hpid mem r pkSeed pkRoot ctx msg useCtx hc hsz huse
      (by simp [MAX_SAFE] at hmax; omega) hinv.2

  sign_finish := fun pid hpid mem sk rand fullMsg hc hsz hsk hrand hdone hrsk => by
    obtain ⟨mem', hrun, hc', hsz', _, hsig⟩ :=
      fnSlhSignFinish_verified pid hpid mem sk rand fullMsg hc hsz hsk hrand hdone.1 hdone.2 hrsk
    exact ⟨mem', hrun, hc', hsz', hsig⟩

  verify_finish := fun pid hpid mem sig pk fullMsg hc hsz hsig hpk hdone hrsig hrpk => by
    obtain ⟨mem', tr, hrun, hc', hsz', _⟩ :=
      fnSlhVerifyFinish_verified pid hpid mem sig pk fullMsg hc hsz hsig hpk hdone.1 hdone.2 hrsig hrpk
    exact ⟨mem', tr, hrun, hc', hsz'⟩

  zero_scratch := fun mem hc hsz =>
    fnSlhZeroScratch_verified mem hc hsz

end Wasm.ProofSlhDsa
