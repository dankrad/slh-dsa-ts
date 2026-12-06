# Formal Verification (CoreTS → Lean 4)

End-to-end functional correctness proofs for `src/params.ts` and `src/core.ts` against the vendored FIPS 205 Lean specification (`formal/Spec/SlhDsa.lean`, pinned from `danrobinson/rust-pq` at commit `462724e2b5f8ffe63a2ce76c9b1ab07099c1807b`).

## Architecture

1. **Pure CoreTS split:**
   - `src/params.ts` and `src/core.ts` implement all FIPS 205 algorithms in a strict, monomorphic, first-order TypeScript subset (no classes, `DataView` aliasing, in-place loop buffer mutation, exceptions, or closures).
   - `src/index.ts` is a thin runtime shell exposing the public API, runtime `Uint8Array` / length checks, `randomBytes`, and Node `node:crypto` hash bindings.
2. **Fail-closed shallow monadic extraction (`formal/extract/extract-core.mjs`):**
   - Parses `src/params.ts` and `src/core.ts` via the official TypeScript compiler API and emits `formal/Generated/Params.lean` and `formal/Generated/Core.lean` inside a checked monad `CoreTS.TSM := Except TSError`.
   - Every JavaScript `number` operation checks exact safe-integer bounds (`0 <= x <= 2^53 - 1`), every 32-bit bitwise operation checks unsigned 32-bit bounds (and `<<` checks `< 2^31` to rule out signed Int32 sign flips), and every byte/array read and slice checks bounds.
3. **Layer-by-layer Lean 4 proofs (`formal/Proofs/`):**
   - `Proofs/Params.lean`: all 12 pure FIPS 205 parameter sets match `Spec.Params` + `Spec.Params.Valid`.
   - `Proofs/Bytes.lean`: `toByteBig`, `toByte`, `toInt`, `block`, `base2b`, `digestTree`, `digestLeaf`, `withContext`.
   - `Proofs/Address.lean`: 32-byte `encodeAdrs` and 22-byte `encodeAdrsCompressed`.
   - `Proofs/Hashes.lean`: `hashF`, `hashPRF`, `hashH`, `hashT`, `hashPRFmsg`, `mgf1Sha256`, `mgf1Sha512`, `hashHmsg`.
   - `Proofs/Wots.lean`: `chain`, `wotsDigits`, `wotsPkGen`, `wotsSign`, `wotsPkFromSig`.
   - `Proofs/Xmss.lean`: `climb`, `xmssNode`, `xmssSign`, `xmssPkFromSig`.
   - `Proofs/Fors.lean`: `forsSkGen`, `forsNode`, `forsSign`, `forsPkFromSig`.
   - `Proofs/SlhDsa.lean`: `htSign`, `htVerify`, `keygenInternalCore`, `signInternalCore`, `verifyInternalCore`, `signCore`, `verifyCore` proved generically for any `Spec.Params.Valid` and instantiated to all 12 pure FIPS 205 parameter sets (`slh_dsa_sha2_128s_correct` … `slh_dsa_shake_256f_correct`).
   - `Proofs/AxiomAudit.lean`: build-time check ensuring every theorem depends only on `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`).

## Running locally

```bash
npm run proof:check
```

## Trust Boundary

The Lean proofs establish functional equivalence of the extracted CoreTS functions to `Spec.SlhDsa` (plus absence of JS numeric precision loss, Int32 wraparound, and out-of-bounds indexing). The following remain outside the Lean kernel:
- Adequacy of `formal/extract/extract-core.mjs` and `CoreTS.Semantics` to ECMAScript/V8 execution on pristine, non-monkeypatched builtins.
- `src/core-runtime.ts` (20-line byte array glue) and `src/index.ts` (runtime validation, `randomBytes`, `timingSafeEqual`, `node:crypto` adapter).
- Node.js / OpenSSL implementations of SHA-256, SHA-512, SHAKE256, HMAC-SHA-256, and HMAC-SHA-512.
- Faithfulness of the vendored `Spec.SlhDsa` to the FIPS 205 standard (independently tested against 792 NIST ACVP vectors and the Rust reference).
- Side-channel / constant-time execution and secret erasure in JavaScript.
