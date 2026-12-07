import Proofs.Params
import Proofs.Bytes
import Proofs.Address
import Proofs.Hashes
import Proofs.Wots
import Proofs.Xmss
import Proofs.Fors
import Proofs.SpecRoundTrip
import Proofs.Limb16
import Proofs.PrimSha256
import Proofs.PrimSha512
import Proofs.PrimShake256
import Proofs.Primitives
import Proofs.VerifiedCore
import Proofs.SlhDsa
import CoreJS.BridgePrimitives
import CoreJS.BridgeCore
import Proofs.DistVerified
import CoreJS.SmiCT
import CoreJS.SmiCTProofs
import CoreJS.SmiCTPrimitives
import Lean

/-! Build-time check rejecting any nonstandard axiom or sorry across all
Proofs.*, CoreTS.*, and CoreJS.* theorems. -/
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let s := name.toString
    if s.startsWith "Proofs." || s.startsWith "CoreTS." || s.startsWith "CoreJS." then
      if let .thmInfo _ := info then
        count := count + 1
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "{name} depends on forbidden axiom {ax}"
  unless count ≥ 200 do
    throwError "Expected at least 200 public theorems, found {count}"
  logInfo m!"Axiom audit passed: {count} theorems; only propext, Classical.choice, Quot.sound allowed"

