import CoreTS.Semantics
import Generated.DistAst
import Proofs.Primitives
import CoreJS.Eval
import CoreJS.Rules
import CoreJS.DistGlobals
import Wasm.Host
import Wasm.ProofPrimitives

/-!
# CoreJS ↔ WebAssembly Host Bridge (`CoreJS.WasmHostBridge`)

Connects the six primitive host wrappers in `distProgram` (`sha256Core`, `sha512Core`,
`shake256Core`, `hmacSha256Core`, `hmacSha512Core`, `bytesEqualCore`) directly to
`Proofs.Primitives.verifiedPrimitives` via `CoreJS.evalWasmHostCall` and the verified
WebAssembly module `Wasm.PrimitivesModule.primitivesModule`.
-/

namespace CoreJS.WasmHostBridge

open CoreTS
open CoreJS
open CoreJS.Rules
open CoreJS.DistGlobals
open Generated.DistAst
open Proofs.Primitives
open Wasm.Host
open Wasm.ProofPrimitives

theorem sha256Core_runsTo (msg : Bytes) (hm : msg.length ≤ 2 ^ 29) :
    RunsTo distProgram distGlobals "sha256Core" [.bytes msg]
      (.bytes (verifiedPrimitives.sha256 msg)) := by
  obtain ⟨fuel, hrun⟩ := wasmSha256_verified msg hm
  have heq : verifiedPrimitives.sha256 msg = Spec.sha256 msg := verified_sha256 msg hm
  refine ⟨fuel + 1, ?_⟩
  have hlu : lookupFn distProgram.fns "sha256Core" = none := by decide
  have hw : isWasmHostFn "sha256Core" = true := rfl
  simp only [evalCall, hlu, hw, ↓reduceIte, evalWasmHostCall, hrun, heq]

theorem sha512Core_runsTo (msg : Bytes) (hm : msg.length ≤ 2 ^ 29) :
    RunsTo distProgram distGlobals "sha512Core" [.bytes msg]
      (.bytes (verifiedPrimitives.sha512 msg)) := by
  obtain ⟨fuel, hrun⟩ := wasmSha512_verified msg hm
  have heq : verifiedPrimitives.sha512 msg = Spec.sha512 msg := verified_sha512 msg hm
  refine ⟨fuel + 1, ?_⟩
  have hlu : lookupFn distProgram.fns "sha512Core" = none := by decide
  have hw : isWasmHostFn "sha512Core" = true := rfl
  simp only [evalCall, hlu, hw, ↓reduceIte, evalWasmHostCall, hrun, heq]

theorem shake256Core_runsTo (msg : Bytes) (outLen : Nat)
    (hm : msg.length ≤ 2 ^ 28) (ho : outLen ≤ 2 ^ 28) :
    RunsTo distProgram distGlobals "shake256Core" [.bytes msg, jsNumOfNat outLen]
      (.bytes (verifiedPrimitives.shake256 msg outLen)) := by
  obtain ⟨fuel, hrun⟩ := wasmShake256_verified msg outLen hm ho
  have heq : verifiedPrimitives.shake256 msg outLen = Spec.shake256 msg outLen :=
    verified_shake256 msg outLen hm ho
  have hsafe : outLen ≤ MAX_SAFE := by unfold MAX_SAFE; omega
  refine ⟨fuel + 1, ?_⟩
  have hlu : lookupFn distProgram.fns "shake256Core" = none := by decide
  have hw : isWasmHostFn "shake256Core" = true := rfl
  simp only [evalCall, hlu, hw, ↓reduceIte, evalWasmHostCall, jsNumOfNat,
             asSafeNat_ofNat hsafe, bind, Except.bind, hrun, heq]

theorem hmacSha256Core_runsTo (key msg : Bytes)
    (hk : key.length ≤ 2 ^ 28) (hm : msg.length ≤ 2 ^ 28) :
    RunsTo distProgram distGlobals "hmacSha256Core" [.bytes key, .bytes msg]
      (.bytes (verifiedPrimitives.hmacSha256 key msg)) := by
  obtain ⟨fuel, hrun⟩ := wasmHmacSha256_verified key msg hk hm
  have heq : verifiedPrimitives.hmacSha256 key msg = Spec.hmacSha256 key msg :=
    verified_hmacSha256 key msg hk hm
  refine ⟨fuel + 1, ?_⟩
  have hlu : lookupFn distProgram.fns "hmacSha256Core" = none := by decide
  have hw : isWasmHostFn "hmacSha256Core" = true := rfl
  simp only [evalCall, hlu, hw, ↓reduceIte, evalWasmHostCall, hrun, heq]

theorem hmacSha512Core_runsTo (key msg : Bytes)
    (hk : key.length ≤ 2 ^ 28) (hm : msg.length ≤ 2 ^ 28) :
    RunsTo distProgram distGlobals "hmacSha512Core" [.bytes key, .bytes msg]
      (.bytes (verifiedPrimitives.hmacSha512 key msg)) := by
  obtain ⟨fuel, hrun⟩ := wasmHmacSha512_verified key msg hk hm
  have heq : verifiedPrimitives.hmacSha512 key msg = Spec.hmacSha512 key msg :=
    verified_hmacSha512 key msg hk hm
  refine ⟨fuel + 1, ?_⟩
  have hlu : lookupFn distProgram.fns "hmacSha512Core" = none := by decide
  have hw : isWasmHostFn "hmacSha512Core" = true := rfl
  simp only [evalCall, hlu, hw, ↓reduceIte, evalWasmHostCall, hrun, heq]

theorem bytesEqualCore_runsTo (a b : Bytes)
    (ha : a.length ≤ 2 ^ 28) (hb : b.length ≤ 2 ^ 28) :
    RunsTo distProgram distGlobals "bytesEqualCore" [.bytes a, .bytes b]
      (.bool (verifiedPrimitives.bytesEqual a b)) := by
  obtain ⟨fuel, hrun⟩ := wasmBytesEqual_verified a b ha hb
  have heq : verifiedPrimitives.bytesEqual a b = (a == b) :=
    verified_bytesEqual a b ha hb
  refine ⟨fuel + 1, ?_⟩
  have hlu : lookupFn distProgram.fns "bytesEqualCore" = none := by decide
  have hw : isWasmHostFn "bytesEqualCore" = true := rfl
  simp only [evalCall, hlu, hw, ↓reduceIte, evalWasmHostCall, hrun, heq]

end CoreJS.WasmHostBridge
