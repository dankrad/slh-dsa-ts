import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Core
import Proofs.Bytes

namespace Proofs.Address

open CoreTS
open Generated.Core
open Proofs.Bytes

structure AdrsMatch (a : CoreTS.Adrs) (sa : Spec.Adrs) : Prop where
  layer_eq : a.layer = sa.layer
  tree_eq : a.tree = sa.tree
  typ_eq : a.typ = sa.typ
  keypair_eq : a.keypair = sa.keypair
  word2_eq : a.word2 = sa.word2
  word3_eq : a.word3 = sa.word3
  layer_safe : a.layer ≤ MAX_SAFE_INT
  typ_safe : a.typ ≤ MAX_SAFE_INT
  keypair_safe : a.keypair ≤ MAX_SAFE_INT
  word2_safe : a.word2 ≤ MAX_SAFE_INT
  word3_safe : a.word3 ≤ MAX_SAFE_INT

theorem adrs_setTypeAndClear_match {a : CoreTS.Adrs} {sa : Spec.Adrs}
    (h : AdrsMatch a sa) (t : Nat) (ht : t ≤ MAX_SAFE_INT) :
    ∃ a', setTypeAndClear a t = .ok a' ∧ AdrsMatch a' (sa.setTypeAndClear t) := by
  refine ⟨_, rfl, ⟨h.layer_eq, h.tree_eq, rfl, rfl, rfl, rfl, h.layer_safe, ht, by simp [MAX_SAFE_INT], by simp [MAX_SAFE_INT], by simp [MAX_SAFE_INT]⟩⟩

theorem adrs_withLayerTree_match (layer tree : Nat) (hl : layer ≤ MAX_SAFE_INT) :
    ∃ a', withLayerTree layer tree = .ok a' ∧ AdrsMatch a' { Spec.Adrs.zero with layer := layer, tree := tree } := by
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, by simp [MAX_SAFE_INT], by simp [MAX_SAFE_INT], by simp [MAX_SAFE_INT], by simp [MAX_SAFE_INT]⟩⟩

theorem adrs_withKeypair_match {a : CoreTS.Adrs} {sa : Spec.Adrs}
    (h : AdrsMatch a sa) (kp : Nat) (hkp : kp ≤ MAX_SAFE_INT) :
    ∃ a', withKeypair a kp = .ok a' ∧ AdrsMatch a' { sa with keypair := kp } := by
  refine ⟨_, rfl, ⟨h.layer_eq, h.tree_eq, h.typ_eq, rfl, h.word2_eq, h.word3_eq, h.layer_safe, h.typ_safe, hkp, h.word2_safe, h.word3_safe⟩⟩

theorem adrs_withWord2_match {a : CoreTS.Adrs} {sa : Spec.Adrs}
    (h : AdrsMatch a sa) (w2 : Nat) (hw2 : w2 ≤ MAX_SAFE_INT) :
    ∃ a', withWord2 a w2 = .ok a' ∧ AdrsMatch a' { sa with word2 := w2 } := by
  refine ⟨_, rfl, ⟨h.layer_eq, h.tree_eq, h.typ_eq, h.keypair_eq, rfl, h.word3_eq, h.layer_safe, h.typ_safe, h.keypair_safe, hw2, h.word3_safe⟩⟩

theorem adrs_withWord3_match {a : CoreTS.Adrs} {sa : Spec.Adrs}
    (h : AdrsMatch a sa) (w3 : Nat) (hw3 : w3 ≤ MAX_SAFE_INT) :
    ∃ a', withWord3 a w3 = .ok a' ∧ AdrsMatch a' { sa with word3 := w3 } := by
  refine ⟨_, rfl, ⟨h.layer_eq, h.tree_eq, h.typ_eq, h.keypair_eq, h.word2_eq, rfl, h.layer_safe, h.typ_safe, h.keypair_safe, h.word2_safe, hw3⟩⟩

theorem encodeAdrs_correct {a : CoreTS.Adrs} {sa : Spec.Adrs} (h : AdrsMatch a sa) :
    encodeAdrs a = .ok sa.bytes := by
  simp only [encodeAdrs]
  rw [toByte_correct a.layer 4 h.layer_safe (by omega), bind_ok]
  rw [toByteBig_correct a.tree 12 (by omega), bind_ok]
  rw [toByte_correct a.typ 4 h.typ_safe (by omega), bind_ok]
  rw [toByte_correct a.keypair 4 h.keypair_safe (by omega), bind_ok]
  rw [toByte_correct a.word2 4 h.word2_safe (by omega), bind_ok]
  rw [toByte_correct a.word3 4 h.word3_safe (by omega), bind_ok]
  simp [tsBytesConcat, Spec.Adrs.bytes, h.layer_eq, h.tree_eq, h.typ_eq, h.keypair_eq, h.word2_eq, h.word3_eq, List.append_assoc]

theorem encodeAdrsCompressed_correct {a : CoreTS.Adrs} {sa : Spec.Adrs} (h : AdrsMatch a sa) :
    encodeAdrsCompressed a = .ok sa.compress := by
  simp only [encodeAdrsCompressed]
  rw [toByte_correct a.layer 1 h.layer_safe (by omega), bind_ok]
  rw [toByteBig_correct a.tree 8 (by omega), bind_ok]
  rw [toByte_correct a.typ 1 h.typ_safe (by omega), bind_ok]
  rw [toByte_correct a.keypair 4 h.keypair_safe (by omega), bind_ok]
  rw [toByte_correct a.word2 4 h.word2_safe (by omega), bind_ok]
  rw [toByte_correct a.word3 4 h.word3_safe (by omega), bind_ok]
  simp only [tsBytesConcat, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [h.layer_eq, h.tree_eq, h.typ_eq, h.keypair_eq, h.word2_eq, h.word3_eq]
  congr 1

end Proofs.Address
