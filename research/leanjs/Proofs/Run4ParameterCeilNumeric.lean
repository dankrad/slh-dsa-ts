import ES.Engine
import Spec.SlhDsa

/-! Native binary64 arithmetic for the three Math.ceil arguments in the
original parameter callback. This is not an ES.call or initializer theorem. -/
namespace SLHDSALeanJS.Run4ParameterCeilNumeric
open ES

def md (k a : Nat) : F64 :=
  Num.ceil (F64.div (F64.mul (Conv.ofNat k) (Conv.ofNat a)) (Conv.ofNat 8))
def tree (h hp : Nat) : F64 :=
  Num.ceil (F64.div (F64.sub (Conv.ofNat h) (Conv.ofNat hp)) (Conv.ofNat 8))
def leaf (hp : Nat) : F64 :=
  Num.ceil (F64.div (Conv.ofNat hp) (Conv.ofNat 8))

def Correct (p : Spec.Params) : Prop :=
  md p.k p.a = Conv.ofNat p.mdBytes ∧
  tree p.h p.hp = Conv.ofNat p.treeBytes ∧
  leaf p.hp = Conv.ofNat p.leafBytes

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
end SLHDSALeanJS.Run4ParameterCeilNumeric
