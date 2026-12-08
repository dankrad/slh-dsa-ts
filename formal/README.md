# Formal Verification (Full-Wasm SLH-DSA, Binary Codec, Streaming & PublicJS -> Lean 4)

End-to-end functional correctness, universal constant-time execution, full linear-memory scratch zeroization, verified WebAssembly binary decoding, fixed-memory streaming, and round-trip completeness proofs for the compiled public API (`dist/params.js`, `dist/index.js`) and the Lean-synthesized WebAssembly module (`src/slh-dsa-wasm-bytes.ts`) against the vendored FIPS 205 Lean specification (`formal/Spec/SlhDsa.lean`, module `Spec.SlhDsa`, pinned from `danrobinson/rust-pq` at commit `462724e2b5f8ffe63a2ce76c9b1ab07099c1807b`).

## Architecture

Verification is organized in five proof layers plus automated build-time checks:

1. **FIPS 205 spec round-trip completeness (`formal/Proofs/SpecRoundTrip.lean`):**
   - Proves `Spec.slhVerifyInternal` accepts every signature produced by `Spec.slhSignInternal` and `Spec.slhVerify` accepts every signature produced by `Spec.slhSign` (when `ctx.length <= 255`), using zero Mathlib dependencies and instantiated for all 12 pure (non-prehashed) FIPS 205 parameter sets (`SLH-DSA-{SHA2,SHAKE}-{128,192,256}{s,f}`).

2. **Verified WebAssembly operational semantics & binary codec (`formal/Wasm/{Syntax,Eval,Encode,Decode,CodecProof,Rules,SlhRules}.lean`):**
   - `Wasm/Syntax.lean`, `Wasm/Eval.lean`, `Wasm/Rules.lean`, and `Wasm/SlhRules.lean` define a deep-embedded operational semantics for core WebAssembly 1.0 + bulk memory (`memory.fill`, `memory.copy`) with an explicit leakage trace (`WasmLeak`) recording every branch decision, every memory load/store address, and every bulk-memory range.
   - `Wasm/Encode.lean` serializes a Lean `Wasm.Module` to the binary wire format committed in `src/slh-dsa-wasm-bytes.ts` (`12,821` bytes, checked for byte-for-byte drift by `wasm_emit --check` and validated by `WebAssembly.validate`).
   - `Wasm/Decode.lean` implements a full WebAssembly binary decoder and `Wasm/CodecProof.lean` proves the round-trip theorem `decodeModule (encodeModule m) = .ok m.stripNames` together with semantic invariance under `stripNames` (`evalExport_stripNames`). Every public API proof boots by running `decodeModule` on the exact committed byte array.

3. **Single static-memory full SLH-DSA + streaming WebAssembly module (`formal/Wasm/SlhDsaModule.lean`, `Wasm/Proof*.lean`):**
   - `Wasm/SlhDsaModule.lean` synthesizes all 42 functions (15 function exports) into one static 4-page (`262,144`-byte, zero `memory.grow`) WebAssembly module containing:
     - Constant-time SHA-256, SHA-512, SHAKE256, HMAC-SHA-256, HMAC-SHA-512, and `bytes_equal_core`;
     - Fixed-memory 64 KiB chunked streaming hashers (`slh_prfmsg_*`, `slh_hmsg_*`, `slh_stream_update`) lifting the message size limit from 64 MiB to `Number.MAX_SAFE_INTEGER` (`2^53 - 1` bytes);
     - All FIPS 205 SLH-DSA algorithms (`slh_keygen_internal`, `slh_sign_from_r_digest`, `slh_verify_from_digest`, `slh_zero_scratch`) executed entirely inside static linear memory.
   - `Wasm/Proof{Sha256,Sha512,Shake256,StreamSha256,StreamSha512,StreamShake,SlhBase,SlhHash,SlhWots,SlhXmss,SlhFors,SlhCore,SlhStream,SlhDsa}.lean` prove for every exported function:
     - **Functional correctness** against `Spec.SlhDsa`, `Spec.SHA256`, `Spec.SHA512`, and `Spec.SHAKE256`;
     - **Universal constant-time leakage trace** (`∃ tr, ∀ mem ...`): for `keygenInternal`, `signInternal`, and `sign`, the full branch and memory-access trace depends only on public parameters and public message/context lengths, never on secret keys, seeds, randomness, or message bytes;
     - **Read-only constants preservation (`SlhConstantsOK`) and full scratch zeroization (`ScratchZeroFull`)** across the Wasm scratch and I/O regions.

4. **Stateful ECMA-262 verification of the compiled public API (`formal/PublicJS/`, `formal/Proofs/PublicDistVerified.lean`, `formal/extract/dump-public-ast.mjs`):**
   - `dump-public-ast.mjs` parses compiled `dist/params.js`, `dist/slh-dsa-wasm-bytes.js`, and `dist/index.js` directly into `formal/Generated/PublicDistAst.lean`.
   - `PublicJS/{Syntax,Eval,Rules,ApiProofs}.lean` model stateful execution with real `Wasm.Decode.decodeModule` boot, persistent `WebAssembly.Memory`, `Uint8Array` views, `try/finally` cleanup, an abstract `randomFillSync` RNG tape writing directly into Wasm linear memory (zero JS-heap allocation for ephemeral seeds or hedged randomness), and `TypeError`/`RangeError` error paths.
   - `Proofs/PublicDistVerified.lean` closes all contract parameters with `Wasm.ProofSlhDsa.slhDsaWasmContract` and proves for all 12 parameter sets:
     - `slhDsaWasm_codec_verified` and `publicDist_boots_verified`;
     - `publicDist_getParameters_verified` and `publicDist_getParameters_unknown_throws`;
     - `publicDist_keygenInternal_verified`, `publicDist_keygen_verified`, `publicDist_signInternal_verified`, `publicDist_sign_verified`, `publicDist_sign_context_too_long`, `publicDist_verifyInternal_verified`, `publicDist_verifyInternal_rejects_bad_inputs`, `publicDist_verify_verified`, and `publicDist_verify_rejects_bad_inputs`;
     - `publicDist_keygen_ct_universal`, `publicDist_keygenInternal_ct_universal`, `publicDist_signInternal_ct_universal`, and `publicDist_sign_ct_universal`;
     - `publicDist_roundtrip_internal_complete_verified` and `publicDist_roundtrip_complete_verified` over a single persistent `PubState` (proving `try/finally` hygiene leaves `SlhConstantsOK` and `ScratchZeroFull` intact for subsequent calls).

5. **Retained CoreTS & `CoreJS` reference layer (`formal/Proofs/`, `formal/CoreJS/`, `formal/extract/`):**
   - `src/params.ts` and `src/core.ts` remain extracted into `formal/Generated/{Params,Core}.lean` and proved against `dist/{params,core}.js` (`Proofs/DistVerified.lean`) via `CoreJS` + `Wasm.Host`.

## Build-Time Checks

- `Proofs/AxiomAudit.lean` runs at compile time and verifies that every theorem across `Proofs.*`, `CoreTS.*`, `CoreJS.*`, `PublicJS.*`, and `Wasm.*` (7,595 theorems) depends only on `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, no custom axioms).
- `wasm_emit --check` verifies `src/slh-dsa-wasm-bytes.ts` matches `Wasm.Encode.encodeModule Wasm.SlhDsaModule.slhDsaModule` byte-for-byte (`12,821` bytes), and `WebAssembly.validate` checks the emitted binary in Node/V8.
- `dump-public-ast.mjs --check` and `dump-js-ast.mjs --check` verify that `Generated/PublicDistAst.lean` and `Generated/DistAst.lean` match compiled `dist/*.js` with zero drift.
- `formal/DiffRunner.lean` and `formal/check-differential.mjs` run 101 deterministic vectors (68 `CoreJS` vectors across all 12 parameter sets + `PublicJS` binary-decode boot + 12 `getParameters` + 7 validation/error/rejection paths + 12 decoded-Wasm streaming `PRFmsg`/`Hmsg`/`streamMessage`/`slh_zero_scratch` vectors) through both the compiled Lean interpreters and live Node/V8 + WebAssembly, checking byte-for-byte agreement.
- `formal/extract/replay-negative.mjs` injects four intentional bugs (two in `src/core.ts` and two in `src/index.ts`: mutating `context.length > 255` to `254` and omitting the `memView.fill(0, IO_BASE, IO_END)` wipe), re-extracts the ASTs, and confirms `lake build` rejects all four mutated copies.

## Running locally

```bash
npm run build && npm run typecheck && npm run proof:check
```

`npm run proof:check` runs the full pipeline: vendored spec SHA-256 verification, Lean toolchain version check, `wasm_emit --check`, `WebAssembly.validate`, `extract-core.mjs --check`, `extract-core.mjs --self-test`, `dump-js-ast.mjs --check`, `dump-public-ast.mjs --check`, `lake build`, `lake build diff_runner`, the 101-vector Lean-vs-V8+Wasm differential check, and the 4-case negative mutation replay.

## Trust Boundary

The Lean proofs cover the compiled public API (`dist/params.js`, `dist/index.js`), the binary WebAssembly codec (`encodeModule`/`decodeModule`), streaming chunking up to `2^53 - 1` bytes, and all 42 WebAssembly functions directly against `Spec.SlhDsa` with zero unproved contracts or custom axioms. The following remain outside the Lean kernel:
- Adequacy of `PublicJS`, `CoreJS`, and `Wasm.Eval` operational semantics—and the `dump-public-ast.mjs` / `dump-js-ast.mjs` extractors—to V8/Node's JavaScript and WebAssembly engines (mitigated by `WebAssembly.validate`, `wasm_emit --check`, the 101-vector differential runner, and the 4-case negative mutation replay).
- Host `WebAssembly.Module` / `WebAssembly.Instance` instantiation and `Uint8Array` memory-view semantics in V8, plus host OS CSPRNG entropy (`node:crypto` `randomFillSync`).
- JIT codegen and CPU microarchitectural timing below the WebAssembly ISA (Wasm guarantees fixed-width integer ops and static linear memory with no JS Smi/HeapNumber representation transitions or `memory.grow`, though the host Wasm compiler and CPU microarchitecture remain outside the formal model).
- Lean 4 kernel soundness and faithfulness of the vendored `Spec.SlhDsa` and hash specs to FIPS 205, FIPS 180-4, and FIPS 202 (independently tested against 792 NIST ACVP vectors and multi-chunk 1 MiB streaming tests via `npm test`).
