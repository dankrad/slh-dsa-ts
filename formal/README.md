# Formal Verification (Compiled JS & CoreTS -> Lean 4)

End-to-end functional correctness and round-trip completeness proofs for `src/params.ts`, `src/primitives.ts`, `src/core.ts`, and the compiled JavaScript output `dist/{params,primitives,core}.js` against the vendored FIPS 205 Lean specification (`formal/Spec/SlhDsa.lean`, module `Spec.SlhDsa`, pinned from `danrobinson/rust-pq` at commit `462724e2b5f8ffe63a2ce76c9b1ab07099c1807b`).

## Architecture

Verification is organized in three proof layers plus automated build-time checks:

1. **FIPS 205 spec round-trip completeness (`formal/Proofs/SpecRoundTrip.lean`):**
   - Proves `Spec.slhVerifyInternal` accepts every signature produced by `Spec.slhSignInternal` and `Spec.slhVerify` accepts every signature produced by `Spec.slhSign` (when `ctx.length <= 255`), using zero Mathlib dependencies and instantiated for all 12 pure (non-prehashed) FIPS 205 parameter sets (`SLH-DSA-{SHA2,SHAKE}-{128,192,256}{s,f}`).

2. **Verified pure-TS cryptographic primitives & CoreTS proofs (`src/primitives.ts`, `formal/extract/extract-core.mjs`, `formal/Proofs/`):**
   - `src/params.ts`, `src/primitives.ts`, and `src/core.ts` are written in CoreTS, a strict, monomorphic, first-order TypeScript subset (no classes, closures, exceptions, or aliased buffer mutation).
   - `src/primitives.ts` implements SHA-256, SHA-512, SHAKE256, HMAC-SHA-256, HMAC-SHA-512, and the full-scan byte equality comparison `bytesEqualCore`.
   - `extract-core.mjs` parses those three TypeScript files via the TypeScript compiler API and emits `formal/Generated/{Params,Primitives,Core}.lean` inside the checked monad `CoreTS.TSM := Except TSError`, where `TSError` is the error type covering safe-integer arithmetic overflow, 32-bit signed integer wraparound (such as left-shifting into bit 31), and out-of-bounds array or byte access.
   - `Proofs/U64Pair.lean`, `Proofs/PrimSha256.lean`, `Proofs/PrimSha512.lean`, `Proofs/PrimShake256.lean`, and `Proofs/Primitives.lean` prove all six primitives match the vendored FIPS 180-4 / FIPS 202 / RFC 2104 specs.
   - `Proofs/{Params,Bytes,Address,Hashes,Wots,Xmss,Fors,SlhDsa}.lean` prove every SLH-DSA algorithm and compose them with `VERIFIED_PRIMITIVES` (the frozen object exporting the six verified primitives from `src/primitives.ts`) into `SelfContainedCorrect`, the predicate bundling functional correctness of all five core entry points (`keygenInternalCore`, `signInternalCore`, `verifyInternalCore`, `signCore`, and `verifyCore`) with internal and external round-trip completeness for all 12 parameter sets.

3. **Deep-embedded ECMA-262 semantics on compiled `dist/*.js` (`formal/CoreJS/`, `formal/extract/dump-js-ast.mjs`, `formal/Proofs/DistVerified.lean`):**
   - `dump-js-ast.mjs` parses the TypeScript-compiled `dist/{params,primitives,core}.js` via the TypeScript compiler API and emits a 1-to-1 AST program `distProgram` in `formal/Generated/DistAst.lean`.
   - `CoreJS/EcmaNumbers.lean`, `CoreJS/Syntax.lean`, `CoreJS/Eval.lean`, and `CoreJS/Rules.lean` define a deep-embedded ECMA-262 operational semantics over IEEE-754 binary64 numbers (including the proof that `Math.floor(a / b) = Nat.div a b` on safe integers), `ToUint32`/`ToInt32` bitwise operators, lexical environments, mutable arrays, and `Uint8Array` operations.
   - `CoreJS/BridgePrimitives.lean` and `CoreJS/BridgeCore.lean` prove that executing `distProgram` under `CoreJS` produces the same results as the generated `CoreTS` Lean models (`Generated/{Params,Primitives,Core}.lean`).
   - `Proofs/DistVerified.lean` composes those bridge theorems with `SelfContainedCorrect` so `CoreTS` acts only as an intermediate proof step and does not appear in the final theorem statements: `DistVerified` states directly in terms of `CoreJS` (`evalConsts`, which evaluates top-level module constants, and `RunsTo`, the big-step function evaluation relation) that the compiled `dist/*.js` functions match `Spec.SlhDsa` and satisfy round-trip completeness across all 12 parameter sets (`dist_slh_dsa_sha2_128s_verified` through `dist_slh_dsa_shake_256f_verified`).

## Build-Time Checks

- `Proofs/AxiomAudit.lean` runs at compile time and verifies that every theorem in `Proofs.*`, `CoreTS.*`, and `CoreJS.*` depends only on `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, no custom axioms).
- `formal/DiffRunner.lean` and `formal/check-differential.mjs` run 68 custom deterministic unit and boundary vectors (covering all 12 parameter sets, primitive block/padding boundaries, and core helpers, separate from the 792 ACVP vectors in `npm test`) through both the compiled Lean `CoreJS` interpreter and live Node/V8, checking byte-for-byte agreement.
- `formal/replay-negative.mjs` injects two intentional bugs into temporary copies of `src/core.ts` (a bit-shift error in the big-endian integer decoder `toInt`, and relaxing the `ctx.length <= 255` bound in `signCore`), re-extracts them, and confirms `lake build` rejects both mutated copies.

## Running locally

```bash
npm run build && npm run proof:check
```

`npm run proof:check` runs the full pipeline: vendored spec SHA-256 verification, Lean toolchain version check, `extract-core.mjs --check` (confirming `Generated/{Params,Primitives,Core}.lean` match `src/`), `extract-core.mjs --self-test` (confirming rejection of unsupported TypeScript constructs and sensitivity to source edits), `dump-js-ast.mjs --check`, `lake build`, `lake build diff_runner`, the Lean-vs-V8 differential test suite, and the negative mutation replay.

## Trust Boundary

The Lean proofs establish functional equivalence and round-trip completeness of the compiled `dist/{params,primitives,core}.js` functions directly against `Spec.SlhDsa` with no external hash-function assumptions, because SHA-256, SHA-512, and SHAKE256 are implemented in `src/primitives.ts` and proved in Lean rather than assumed from OpenSSL or `node:crypto`. The following remain outside the Lean kernel:
- Adequacy of the `CoreJS` ECMA-262 operational semantics and `dump-js-ast.mjs` to actual JavaScript engines (V8/Node) on pristine, non-monkeypatched builtins (mitigated by the 68-vector Lean-vs-V8 differential runner).
- `src/core-runtime.ts` (the 20-line `Uint8Array` concat/slice helpers imported by `src/core.ts` and `src/primitives.ts`, modeled as built-in operations in `CoreTS` and `CoreJS`, so their JavaScript implementation is trusted rather than proved in Lean, though exercised by both the differential runner and `npm test`) and `src/index.ts` (runtime argument validation, `randomBytes` entropy for randomized keygen/signing, and public API dispatch).
- Faithfulness of the vendored `Spec.SlhDsa` and hash specs to FIPS 205, FIPS 180-4, and FIPS 202 (independently tested against 792 NIST Automated Cryptographic Validation Protocol (ACVP) vectors and the pinned Rust reference via `npm test`).
- Side-channel / constant-time execution and secret erasure in JavaScript.

