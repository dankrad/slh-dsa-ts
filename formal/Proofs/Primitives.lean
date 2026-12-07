import CoreTS.Semantics
import Wasm.Host
import Wasm.ProofPrimitives

/-!
# Verified WebAssembly Primitives (`Proofs.Primitives`)

Defines `verifiedPrimitives : CoreTS.Primitives` backed by the Lean-verified
WebAssembly module `Wasm.PrimitivesModule.primitivesModule` executed via `Wasm.Host`,
and proves all six operations match `Spec` within the linear-memory I/O bounds.
-/

namespace Proofs.Primitives

open CoreTS
open Wasm.Host
open Wasm.ProofPrimitives

open Classical in
private noncomputable def evalHostTotal {α : Type} (d : α)
    (f : Nat → Except Wasm.WasmError α) : α :=
  if h : ∃ fuel v, f fuel = .ok v then Classical.choose (Classical.choose_spec h) else d

private theorem evalHostTotal_eq {α : Type} (d : α) (f : Nat → Except Wasm.WasmError α)
    (hmono : ∀ f1 f2 v, f1 ≤ f2 → f f1 = .ok v → f f2 = .ok v)
    {fuel : Nat} {v : α} (hok : f fuel = .ok v) :
    evalHostTotal d f = v := by
  unfold evalHostTotal
  have hex : ∃ fuel' v', f fuel' = .ok v' := ⟨fuel, v, hok⟩
  split
  · rename_i h
    have hspec := Classical.choose_spec (Classical.choose_spec h)
    let f1 := Classical.choose h
    let v1 := Classical.choose (Classical.choose_spec h)
    have h1 : f (max f1 fuel) = .ok v1 := hmono f1 (max f1 fuel) v1 (Nat.le_max_left _ _) hspec
    have h2 : f (max f1 fuel) = .ok v := hmono fuel (max f1 fuel) v (Nat.le_max_right _ _) hok
    rw [h1] at h2
    exact Except.ok.inj h2
  · exact absurd hex ‹_›

noncomputable def verifiedPrimitives : CoreTS.Primitives where
  sha256 m := evalHostTotal [] (fun fuel => evalSha256Host fuel m)
  sha512 m := evalHostTotal [] (fun fuel => evalSha512Host fuel m)
  shake256 m n := evalHostTotal [] (fun fuel => evalShake256Host fuel m n)
  hmacSha256 k m := evalHostTotal [] (fun fuel => evalHmacSha256Host fuel k m)
  hmacSha512 k m := evalHostTotal [] (fun fuel => evalHmacSha512Host fuel k m)
  bytesEqual a b := evalHostTotal false (fun fuel => evalBytesEqualHost fuel a b)

theorem verified_sha256 (m : Bytes) (hm : m.length ≤ 2 ^ 29) :
    verifiedPrimitives.sha256 m = Spec.sha256 m := by
  obtain ⟨fuel, hrun⟩ := wasmSha256_verified m hm
  exact evalHostTotal_eq [] _ (fun _ _ _ hle h => evalSha256Host_mono hle h) hrun

theorem verified_sha512 (m : Bytes) (hm : m.length ≤ 2 ^ 29) :
    verifiedPrimitives.sha512 m = Spec.sha512 m := by
  obtain ⟨fuel, hrun⟩ := wasmSha512_verified m hm
  exact evalHostTotal_eq [] _ (fun _ _ _ hle h => evalSha512Host_mono hle h) hrun

theorem verified_shake256 (m : Bytes) (n : Nat) (hm : m.length ≤ 2 ^ 28) (hn : n ≤ 2 ^ 28) :
    verifiedPrimitives.shake256 m n = Spec.shake256 m n := by
  obtain ⟨fuel, hrun⟩ := wasmShake256_verified m n hm hn
  exact evalHostTotal_eq [] _ (fun _ _ _ hle h => evalShake256Host_mono hle h) hrun

theorem verified_hmacSha256 (k m : Bytes) (hk : k.length ≤ 2 ^ 28) (hm : m.length ≤ 2 ^ 28) :
    verifiedPrimitives.hmacSha256 k m = Spec.hmacSha256 k m := by
  obtain ⟨fuel, hrun⟩ := wasmHmacSha256_verified k m hk hm
  exact evalHostTotal_eq [] _ (fun _ _ _ hle h => evalHmacSha256Host_mono hle h) hrun

theorem verified_hmacSha512 (k m : Bytes) (hk : k.length ≤ 2 ^ 28) (hm : m.length ≤ 2 ^ 28) :
    verifiedPrimitives.hmacSha512 k m = Spec.hmacSha512 k m := by
  obtain ⟨fuel, hrun⟩ := wasmHmacSha512_verified k m hk hm
  exact evalHostTotal_eq [] _ (fun _ _ _ hle h => evalHmacSha512Host_mono hle h) hrun

theorem verified_bytesEqual (a b : Bytes) (ha : a.length ≤ 2 ^ 28) (hb : b.length ≤ 2 ^ 28) :
    verifiedPrimitives.bytesEqual a b = (a == b) := by
  obtain ⟨fuel, hrun⟩ := wasmBytesEqual_verified a b ha hb
  exact evalHostTotal_eq false _ (fun _ _ _ hle h => evalBytesEqualHost_mono hle h) hrun

end Proofs.Primitives
