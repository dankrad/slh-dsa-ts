import Proofs.Run4ParameterCeilNumeric

/-! Native binary64 length expressions in the original parameter callback.
No claim of original callback or parameter initializer execution. -/
namespace SLHDSALeanJS.Run4ParameterLengthNumeric
open ES

def len (n : Nat) : F64 := F64.add (F64.mul (Conv.ofNat 2) (Conv.ofNat n)) (Conv.ofNat 3)
def xmss (n hp : Nat) : F64 := F64.mul (F64.add (len n) (Conv.ofNat hp)) (Conv.ofNat n)
def fors (k a n : Nat) : F64 :=
  F64.mul (F64.mul (Conv.ofNat k) (F64.add (Conv.ofNat a) (Conv.ofNat 1))) (Conv.ofNat n)
def signature (p : Spec.Params) : F64 :=
  F64.add (F64.add (Conv.ofNat p.n) (fors p.k p.a p.n)) (F64.mul (Conv.ofNat p.d) (xmss p.n p.hp))
def Correct (p : Spec.Params) : Prop :=
  len p.n = Conv.ofNat p.len ∧
  xmss p.n p.hp = Conv.ofNat p.xmssSigBytes ∧
  fors p.k p.a p.n = Conv.ofNat p.forsSigBytes ∧
  signature p = Conv.ofNat p.sigBytes ∧
  F64.mul (Conv.ofNat 2) (Conv.ofNat p.n) = Conv.ofNat (2*p.n) ∧
  F64.mul (Conv.ofNat 4) (Conv.ofNat p.n) = Conv.ofNat (4*p.n)

theorem sha2_128s : Correct Spec.sha2_128s := by unfold Correct; decide
theorem sha2_128f : Correct Spec.sha2_128f := by unfold Correct; decide
theorem sha2_192s : Correct Spec.sha2_192s := by unfold Correct; decide
theorem sha2_192f : Correct Spec.sha2_192f := by unfold Correct; decide
theorem sha2_256s : Correct Spec.sha2_256s := by unfold Correct; decide
theorem sha2_256f : Correct Spec.sha2_256f := by unfold Correct; decide

theorem family_irrelevant (p : Spec.Params) (f : Spec.HashFamily) :
    Correct {p with family:=f} ↔ Correct p := Iff.rfl

theorem shake_128s : Correct Spec.shake_128s := sha2_128s
theorem shake_128f : Correct Spec.shake_128f := sha2_128f
theorem shake_192s : Correct Spec.shake_192s := sha2_192s
theorem shake_192f : Correct Spec.shake_192f := sha2_192f
theorem shake_256s : Correct Spec.shake_256s := sha2_256s
theorem shake_256f : Correct Spec.shake_256f := sha2_256f
end SLHDSALeanJS.Run4ParameterLengthNumeric
