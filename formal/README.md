# Formal Verification (Compiled JS, 16-Bit Limbs & Smi Constant-Time -> Lean 4)

End-to-end functional correctness, round-trip completeness, V8 31-bit Smi range safety, and constant-time leakage independence proofs for `src/params.ts`, `src/primitives.ts`, `src/core.ts`, and the compiled JavaScript output `dist/{params,primitives,core}.js` against the vendored FIPS 205 Lean specification (`formal/Spec/SlhDsa.lean`, module `Spec.SlhDsa`, pinned from `danrobinson/rust-pq` at commit `462724e2b5f8ffe63a2ce76c9b1ab07099c1807b`).

## Architecture

Verification is organized in four proof layers plus automated build-time checks:

1. **FIPS 205 spec round-trip completeness (`formal/Proofs/SpecRoundTrip.lean`):**
   - Proves `Spec.slhVerifyInternal` accepts every signature produced by `Spec.slhSignInternal` and `Spec.slhVerify` accepts every signature produced by `Spec.slhSign` (when `ctx.length <= 255`), using zero Mathlib dependencies and instantiated for all 12 pure (non-prehashed) FIPS 205 parameter sets (`SLH-DSA-{SHA2,SHAKE}-{128,192,256}{s,f}`).

2. **Verified 16-bit limb pure-TS cryptographic primitives & CoreTS proofs (`src/primitives.ts`, `formal/extract/extract-core.mjs`, `formal/Proofs/`):**
   - `src/params.ts`, `src/primitives.ts`, and `src/core.ts` are written in CoreTS, a strict, monomorphic, first-order TypeScript subset (no classes, closures, exceptions, or aliased buffer mutation).
   - `src/primitives.ts` implements SHA-256 (2x16-bit limbs), SHA-512 (4x16-bit limbs), SHAKE256 (4x16-bit limbs), HMAC-SHA-256, HMAC-SHA-512, and the full-scan byte equality comparison `bytesEqualCore`. Every limb stays in `[0, 65535]` and every intermediate integer stays nonnegative and strictly below `2^30` (V8 31-bit Smi bound), avoiding 32-bit sign-bit / HeapNumber transitions and secret-dependent branches.
   - `extract-core.mjs` parses those three TypeScript files via the TypeScript compiler API and emits `formal/Generated/{Params,Primitives,Core}.lean` inside the checked monad `CoreTS.TSM := Except TSError`.
   - `Proofs/Limb16.lean`, `Proofs/PrimSha256.lean`, `Proofs/PrimSha512.lean`, `Proofs/PrimShake256.lean`, and `Proofs/Primitives.lean` prove all six 16-bit limb primitives match the vendored FIPS 180-4 / FIPS 202 / RFC 2104 specs.
   - `Proofs/{Params,Bytes,Address,Hashes,Wots,Xmss,Fors,SlhDsa}.lean` prove every SLH-DSA algorithm and compose them with `VERIFIED_PRIMITIVES` into `SelfContainedCorrect` for all 12 parameter sets.

3. **Deep-embedded ECMA-262 semantics on compiled `dist/*.js` (`formal/CoreJS/`, `formal/extract/dump-js-ast.mjs`, `formal/Proofs/DistVerified.lean`):**
   - `dump-js-ast.mjs` parses the TypeScript-compiled `dist/{params,primitives,core}.js` via the TypeScript compiler API and emits a 1-to-1 AST program `distProgram` in `formal/Generated/DistAst.lean`.
   - `CoreJS/EcmaNumbers.lean`, `CoreJS/Syntax.lean`, `CoreJS/Eval.lean`, and `CoreJS/Rules.lean` define a deep-embedded ECMA-262 operational semantics over IEEE-754 binary64 numbers, `ToUint32`/`ToInt32` bitwise operators, lexical environments, mutable arrays, and `Uint8Array` operations.
   - `CoreJS/BridgePrimitives.lean`, `CoreJS/BridgeCore.lean`, and `Proofs/DistVerified.lean` compose these proofs directly on `dist/*.js` across all 12 parameter sets (`dist_slh_dsa_sha2_128s_verified` through `dist_slh_dsa_shake_256f_verified`).

4. **V8 Smi-range safety & constant-time leakage independence on `dist/primitives.js` (`formal/CoreJS/SmiCT.lean`, `formal/CoreJS/SmiCTProofs.lean`, `formal/CoreJS/SmiCTPrimitives.lean`):**
   - `CoreJS/SmiCT.lean` extends the `CoreJS` evaluator with a strict per-operation Smi invariant (`0 <= n < 2^30`; rejecting any negative integer, HeapNumber, or non-integer float) and an observable side-channel trace `List LeakEvent` recording every conditional/loop branch decision and every array/byte index accessed (`RunsCT`), and proves soundness (`runsCT_implies_runsTo`).
   - `CoreJS/SmiCTProofs.lean` and `CoreJS/SmiCTPrimitives.lean` prove for all six primitives in `dist/primitives.js` (`sha256Core_smi_ct`, `sha512Core_smi_ct`, `shake256Core_smi_ct`, `hmacSha256Core_smi_ct`, `hmacSha512Core_smi_ct`, `bytesEqualCore_smi_ct`) that for any public input/output lengths `< 2^26`, every two equal-length inputs execute strictly within V8 31-bit Smi bounds with an identical branch and memory-access trace `trace` while producing the exact FIPS 180-4 / FIPS 202 / RFC 2104 output.

## Build-Time Checks

- `Proofs/AxiomAudit.lean` runs at compile time and verifies that every theorem in `Proofs.*`, `CoreTS.*`, and `CoreJS.*` depends only on `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, no custom axioms).
- `formal/DiffRunner.lean` and `formal/check-differential.mjs` run 68 deterministic vectors through both the compiled Lean `CoreJS` interpreter and live Node/V8, checking byte-for-byte agreement.
- `formal/replay-negative.mjs` verifies `lake build` rejects intentional mutations to `src/core.ts`.

## Running locally

```bash
npm run build && npm run proof:check
```

## Trust Boundary

The Lean proofs establish functional equivalence, round-trip completeness, Smi-range safety, and source/AST-level constant-time trace independence of the compiled `dist/{params,primitives,core}.js` functions directly against `Spec.SlhDsa`. The following remain outside the Lean kernel:
- Adequacy of the `CoreJS` ECMA-262 operational semantics and `dump-js-ast.mjs` to actual JavaScript engines (V8/Node) on pristine, non-monkeypatched builtins (mitigated by the 68-vector Lean-vs-V8 differential runner).
- Microarchitectural and JIT-engine behavior below ECMA-262 (V8 TurboFan/Maglev tier-up timing, GC pauses, and CPU microarchitecture). Smi-range safety eliminates V8 HeapNumber allocation/representation transitions on secret-dependent arithmetic, while JS still cannot guarantee deterministic zeroization of GC-managed `Uint8Array`/`Array` copies.
- `src/core-runtime.ts` and `src/index.ts` (runtime argument validation, `randomBytes` entropy, and public API dispatch).
- Faithfulness of the vendored `Spec.SlhDsa` and hash specs to FIPS 205, FIPS 180-4, and FIPS 202 (independently tested against 792 NIST ACVP vectors and the pinned Rust reference via `npm test`).
