# Formal Verification (Compiled JS, CoreTS & WebAssembly -> Lean 4)

End-to-end functional correctness, constant-time execution, scratch zeroization, and round-trip completeness proofs for `src/params.ts`, `src/primitives.ts` (backed by a Lean-emitted WebAssembly module), `src/core.ts`, and the compiled JavaScript output `dist/{params,primitives,core}.js` against the vendored FIPS 205 Lean specification (`formal/Spec/SlhDsa.lean`, module `Spec.SlhDsa`, pinned from `danrobinson/rust-pq` at commit `462724e2b5f8ffe63a2ce76c9b1ab07099c1807b`).

## Architecture

Verification is organized in three proof layers plus automated build-time checks:

1. **FIPS 205 spec round-trip completeness (`formal/Proofs/SpecRoundTrip.lean`):**
   - Proves `Spec.slhVerifyInternal` accepts every signature produced by `Spec.slhSignInternal` and `Spec.slhVerify` accepts every signature produced by `Spec.slhSign` (when `ctx.length <= 255`), using zero Mathlib dependencies and instantiated for all 12 pure (non-prehashed) FIPS 205 parameter sets (`SLH-DSA-{SHA2,SHAKE}-{128,192,256}{s,f}`).

2. **Lean-verified WebAssembly constant-time cryptographic primitives (`formal/Wasm/`, `src/primitives-wasm-bytes.ts`, `src/primitives.ts`):**
   - `Wasm/Syntax.lean`, `Wasm/Eval.lean`, and `Wasm/Rules.lean` define a deep-embedded operational semantics for core WebAssembly 1.0 + bulk memory (`memory.fill`) with an explicit leakage trace (`WasmLeak`) recording every branch decision, every memory load/store address, and every `memory.fill` range.
   - `Wasm/PrimitivesModule.lean` defines the WebAssembly module exporting `sha256_core`, `sha512_core`, `shake256_core`, `hmac_sha256_core`, `hmac_sha512_core`, and `bytes_equal_core` using fixed 32-bit/64-bit integer operations and static linear-memory scratch regions (`[4096..16384)`), strictly separated from read-only constants (`[0..4096)`) and caller I/O buffers (`>= 65536`).
   - `Wasm/Encode.lean` and `WasmEmit.lean` serialize the Lean module directly into the binary WebAssembly bytes committed in `src/primitives-wasm-bytes.ts` (validated by `WebAssembly.validate` and checked for byte-for-byte drift by `wasm_emit --check`).
   - `Wasm/ProofSha256.lean`, `Wasm/ProofSha512.lean`, `Wasm/ProofShake256.lean`, and `Wasm/ProofPrimitives.lean` prove for every exported function:
     - **Functional correctness** against the vendored FIPS 180-4 / FIPS 202 / RFC 2104 specs;
     - **Constant-time leakage trace** (`∃ tr, ∀ mem ...`): the full branch and memory-access trace depends only on public pointers and lengths, never on secret key or message contents;
     - **Scratch zeroization** (`ScratchZero mem'`): every hash/HMAC export zeroes the entire Wasm scratch region (`[4096..16384)`) before returning.
   - `Wasm/Host.lean` models the exact linear-memory host ABI in `src/primitives.ts`, and `Proofs/Primitives.lean` lifts the verified Wasm exports into `CoreTS.Primitives`.

3. **CoreTS proofs & deep-embedded ECMA-262 semantics on compiled `dist/*.js` (`formal/Proofs/`, `formal/CoreJS/`, `formal/extract/`):**
   - `src/params.ts` and `src/core.ts` are written in CoreTS and extracted by `extract-core.mjs` into `formal/Generated/{Params,Core}.lean` inside `CoreTS.TSM := Except TSError`.
   - `Proofs/{Params,Bytes,Address,Hashes,Wots,Xmss,Fors,VerifiedCore,SlhDsa}.lean` prove every SLH-DSA algorithm and compose them with the verified Wasm primitives into `SelfContainedCorrect` for all 12 parameter sets (for messages up to `2^26` bytes, matching the 2 GiB WebAssembly linear-memory I/O budget).
   - `dump-js-ast.mjs` parses compiled `dist/{params,core}.js` into `Generated/DistAst.lean`. `CoreJS/Eval.lean` dispatches the six primitive host calls directly through `Wasm.Host`, `CoreJS/WasmHostBridge.lean` and `CoreJS/BridgeCore.lean` prove `distProgram` matches `Generated/{Params,Core}.lean`, and `Proofs/DistVerified.lean` composes everything into `DistVerified` for all 12 parameter sets.

## Build-Time Checks

- `Proofs/AxiomAudit.lean` runs at compile time and verifies that every theorem in `Proofs.*`, `CoreTS.*`, `CoreJS.*`, and `Wasm.*` depends only on `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, no custom axioms).
- `wasm_emit --check` verifies `src/primitives-wasm-bytes.ts` matches `Wasm.Encode.encodeModule Wasm.PrimitivesModule.primitivesModule` byte-for-byte, and `WebAssembly.validate` checks the emitted binary in Node/V8.
- `formal/DiffRunner.lean` and `formal/check-differential.mjs` run 68 custom deterministic unit and boundary vectors (covering all 12 parameter sets, primitive block/padding boundaries, and core helpers, separate from the 792 ACVP vectors in `npm test`) through both the compiled Lean `CoreJS` + `Wasm` interpreter and live Node/V8 + WebAssembly, checking byte-for-byte agreement.
- `formal/extract/replay-negative.mjs` injects two intentional bugs into temporary copies of `src/core.ts`, re-extracts them, and confirms `lake build` rejects both mutated copies.

## Running locally

```bash
npm run build && npm run proof:check
```

`npm run proof:check` runs the full pipeline: vendored spec SHA-256 verification, Lean toolchain version check, `wasm_emit --check`, `WebAssembly.validate`, `extract-core.mjs --check`, `extract-core.mjs --self-test`, `dump-js-ast.mjs --check`, `lake build`, `lake build diff_runner`, the Lean-vs-V8+Wasm differential test suite, and the negative mutation replay.

## Trust Boundary

The Lean proofs establish functional equivalence, constant-time Wasm branch/memory traces, scratch zeroization, and round-trip completeness of the compiled `dist/{params,core}.js` functions + emitted WebAssembly primitive module directly against `Spec.SlhDsa` with no external hash-function assumptions. The following remain outside the Lean kernel:
- Adequacy of the `CoreJS` ECMA-262 semantics, `Wasm.Eval` semantics, `Wasm.Encode` binary serializer, and `dump-js-ast.mjs` to V8/Node's JS + Wasm execution engines (mitigated by `WebAssembly.validate`, `wasm_emit --check`, and the 68-vector Lean-vs-V8+Wasm differential runner).
- Hardware/JIT microarchitectural timing below the WebAssembly ISA (Wasm guarantees fixed-width integer ops and explicit linear memory, eliminating JS Smi/HeapNumber representation transitions, though a host Wasm compiler's codegen and CPU microarchitecture remain outside the formal model).
- `src/primitives.ts` host glue (~90 lines copying I/O buffers into linear memory and invoking the Wasm exports, modeled in `Wasm.Host` and exercised by both the differential runner and `npm test`), `src/core-runtime.ts`, and `src/index.ts`.
- Faithfulness of the vendored `Spec.SlhDsa` and hash specs to FIPS 205, FIPS 180-4, and FIPS 202 (independently tested against 792 NIST ACVP vectors via `npm test`).
