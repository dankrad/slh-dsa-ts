import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Primitives
import Proofs.Hashes
import Proofs.PrimSha256
import Proofs.PrimSha512
import Proofs.PrimShake256

/-!
# Verified Pure-TypeScript Cryptographic Primitives

Bundles the kernel-checked correctness proofs for all 6 pure-TypeScript primitives
in \`src/primitives.ts\` (SHA-256, SHA-512, SHAKE256, HMAC-SHA-256, HMAC-SHA-512,
and \`bytesEqualCore\`) and defines \`verifiedPrimitives : CoreTS.Primitives\` backed
directly by \`Generated.Primitives\`.
-/

namespace Proofs.Primitives

open CoreTS Spec Generated.Primitives
open Proofs.PrimSha256 Proofs.PrimSha512 Proofs.PrimShake256

/-- Total adapter unwrapping \`TSM α\` (proven to always be \`.ok\` on bounded inputs). -/
def unwrapOk {α : Type} (d : α) : TSM α → α
  | .ok v => v
  | .error _ => d

/-- Pure-TS cryptographic primitives extracted from \`src/primitives.ts\`. -/
def verifiedPrimitives : CoreTS.Primitives where
  sha256 m := unwrapOk [] (sha256Core m)
  sha512 m := unwrapOk [] (sha512Core m)
  shake256 m n := unwrapOk [] (shake256Core m n)
  hmacSha256 k m := unwrapOk [] (hmacSha256Core k m)
  hmacSha512 k m := unwrapOk [] (hmacSha512Core k m)
  bytesEqual a b := unwrapOk false (bytesEqualCore a b)

theorem verified_sha256 (m : Spec.Bytes) (hm : m.length ≤ 2 ^ 49) :
    verifiedPrimitives.sha256 m = Spec.sha256 m := by
  simp [verifiedPrimitives, unwrapOk, sha256Core_correct m hm]

theorem verified_sha512 (m : Spec.Bytes) (hm : m.length ≤ 2 ^ 49) :
    verifiedPrimitives.sha512 m = Spec.sha512 m := by
  simp [verifiedPrimitives, unwrapOk, sha512Core_correct m hm]

theorem verified_shake256 (m : Spec.Bytes) (n : Nat) (hm : m.length ≤ 2 ^ 48) (hn : n ≤ 2 ^ 48) :
    verifiedPrimitives.shake256 m n = Spec.shake256 m n := by
  simp [verifiedPrimitives, unwrapOk, shake256Core_correct m n hm hn]

theorem verified_hmacSha256 (k m : Spec.Bytes) (hk : k.length ≤ 2 ^ 48) (hm : m.length ≤ 2 ^ 48) :
    verifiedPrimitives.hmacSha256 k m = Spec.hmacSha256 k m := by
  simp [verifiedPrimitives, unwrapOk, hmacSha256Core_correct k m hk hm]

theorem verified_hmacSha512 (k m : Spec.Bytes) (hk : k.length ≤ 2 ^ 48) (hm : m.length ≤ 2 ^ 48) :
    verifiedPrimitives.hmacSha512 k m = Spec.hmacSha512 k m := by
  simp [verifiedPrimitives, unwrapOk, hmacSha512Core_correct k m hk hm]

theorem verified_bytesEqual (a b : Spec.Bytes)
    (ha : a.length ≤ MAX_SAFE_INT) (hb : b.length ≤ MAX_SAFE_INT) :
    verifiedPrimitives.bytesEqual a b = (a == b) := by
  simp [verifiedPrimitives, unwrapOk, bytesEqualCore_correct a b ha hb]

end Proofs.Primitives

