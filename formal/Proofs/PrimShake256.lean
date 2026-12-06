import Spec.Shake256
import CoreTS.Semantics
import Generated.Primitives
import Proofs.PrimSha256
import Proofs.U64Pair

/-!
# Verification of Pure-TS Keccak-f[1600] and SHAKE256

Proves Generated.Primitives.{keccakRound, keccakPermute, keccakAbsorbBlock, shake256Core}
equal Spec.Keccak / Spec.shake256 with zero sorry and only standard Lean axioms.
-/

namespace Proofs.PrimShake256

open CoreTS hiding Bytes tsAdd_ok tsSub_ok tsMul_ok tsDivFloor_ok tsMod_ok tsUshr32_ok tsBitAnd32_ok tsBitXor32_ok tsBytesLen_ok tsBytesGet_ok tsArrGet_ok tsBigOfNum_ok tsNumOfBig_ok
open Spec Generated.Primitives Proofs.PrimSha256 Proofs.U64Pair

private def stateHi (a : Keccak.State) : List Nat := a.toList.map (fun w => (hi32 w).toNat)
private def stateLo (a : Keccak.State) : List Nat := a.toList.map (fun w => (lo32 w).toNat)

private theorem KECCAK_ROT_eq : KECCAK_ROT = Keccak.rotations.toList := rfl
private theorem KECCAK_RC_HI_eq : KECCAK_RC_HI = Keccak.rc.toList.map (fun w => (hi32 w).toNat) := rfl
private theorem KECCAK_RC_LO_eq : KECCAK_RC_LO = Keccak.rc.toList.map (fun w => (lo32 w).toNat) := rfl

private theorem stateHi_len (a : Keccak.State) : (stateHi a).length = a.size := by
  simp [stateHi]

private theorem stateLo_len (a : Keccak.State) : (stateLo a).length = a.size := by
  simp [stateLo]

private theorem tsArrGet_stateHi (a : Keccak.State) (i : Nat) (hi : i < a.size) :
    tsArrGet (stateHi a) i = .ok (hi32 a[i]!).toNat := by
  rw [tsArrGet_ok (by simp [stateHi, hi])]
  simp only [stateHi, List.getElem_map, Array.getElem_toList, getElem!_pos a i hi]

private theorem tsArrGet_stateLo (a : Keccak.State) (i : Nat) (hi : i < a.size) :
    tsArrGet (stateLo a) i = .ok (lo32 a[i]!).toNat := by
  rw [tsArrGet_ok (by simp [stateLo, hi])]
  simp only [stateLo, List.getElem_map, Array.getElem_toList, getElem!_pos a i hi]

private theorem tsArrGet_rot (i : Nat) (hi : i < 25) :
    tsArrGet KECCAK_ROT i = .ok Keccak.rotations[i]! := by
  rw [KECCAK_ROT_eq, tsArrGet_ok (by simp [Keccak.rotations]; omega)]
  simp only [Array.getElem_toList, getElem!_pos Keccak.rotations i (by simp [Keccak.rotations]; omega)]

private theorem tsArrGet_rcHi (r : Nat) (hr : r < 24) :
    tsArrGet KECCAK_RC_HI r = .ok (hi32 Keccak.rc[r]!).toNat := by
  rw [KECCAK_RC_HI_eq, tsArrGet_ok (by simp [Keccak.rc]; omega)]
  simp only [List.getElem_map, Array.getElem_toList, getElem!_pos Keccak.rc r (by simp [Keccak.rc]; omega)]

private theorem tsArrGet_rcLo (r : Nat) (hr : r < 24) :
    tsArrGet KECCAK_RC_LO r = .ok (lo32 Keccak.rc[r]!).toNat := by
  rw [KECCAK_RC_LO_eq, tsArrGet_ok (by simp [Keccak.rc]; omega)]
  simp only [List.getElem_map, Array.getElem_toList, getElem!_pos Keccak.rc r (by simp [Keccak.rc]; omega)]

private theorem rot_bounds : ∀ i < 25, Keccak.rotations[i]! < 64 ∧ Keccak.rotations[i]! ≠ 32 := by
  decide

private theorem u32_lt (v : BitVec 32) : v.toNat < U32_LIMIT := v.isLt

private theorem tsBitXor32_bv (a b : BitVec 32) :
    tsBitXor32 a.toNat b.toNat = .ok (a ^^^ b).toNat := by
  rw [tsBitXor32_ok (u32_lt a) (u32_lt b)]; rfl

private theorem tsBitAnd32_bv (a b : BitVec 32) :
    tsBitAnd32 a.toNat b.toNat = .ok (a &&& b).toNat := by
  rw [tsBitAnd32_ok (u32_lt a) (u32_lt b)]; rfl

private theorem tsU32BitOr_bv (a b : BitVec 32) :
    tsU32BitOr a.toNat b.toNat = .ok (a ||| b).toNat := by
  rw [tsU32BitOr_ok (u32_lt a) (u32_lt b)]; rfl

private theorem tsU32BitNot_bv (a : BitVec 32) :
    tsU32BitNot a.toNat = .ok (~~~a).toNat := by
  rw [tsU32BitNot_ok (u32_lt a)]
  congr 1
  have hlt := a.isLt
  rw [BitVec.toNat_not]; unfold U32_LIMIT; omega

private theorem tsU32_bv (a : BitVec 32) : tsU32 a.toNat = .ok a.toNat := by
  rw [tsU32_ok (by have := a.isLt; unfold MAX_SAFE_INT; omega)]
  exact congrArg Except.ok (Nat.mod_eq_of_lt a.isLt)

private theorem tsU32Shl_bv (a : BitVec 32) (s : Nat) (hs : s < 32) :
    tsU32Shl a.toNat s = .ok (a <<< s).toNat := by
  rw [tsU32Shl_ok (u32_lt a) hs]
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, U32_LIMIT]

private theorem tsUshr32_bv (a : BitVec 32) (s : Nat) (hs : s < 32) :
    tsUshr32 a.toNat s = .ok (a >>> s).toNat := by
  rw [tsUshr32_ok (u32_lt a) hs]
  simp [BitVec.toNat_ushiftRight]

/-! ## Keccak Round & Permute -/

private theorem list_ofFn_eq_range_map {α : Type} (n : Nat) (f : Nat → α) :
    (Array.ofFn (n := n) (fun i => f i.val)).toList = (List.range n).map f := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _; simp

theorem keccakRound_correct (a : Keccak.State) (ha : a.size = 25) (r : Nat) (hr : r < 24) :
    keccakRound (stateHi a) (stateLo a) r =
      .ok { hi := stateHi (Keccak.round a Keccak.rc[r]!), lo := stateLo (Keccak.round a Keccak.rc[r]!) } := by
  unfold keccakRound; dsimp only
  -- Step 1: cHi, cLo = parity a x for x in 0..4
  let pC (acc : List Nat × List Nat) (x : Nat) :=
    (acc.1 ++ [(hi32 (Keccak.parity a x)).toNat], acc.2 ++ [(lo32 (Keccak.parity a x)).toNat])
  have hc_fold : ∀ k, (List.range k).foldl pC ([], []) =
      ((List.range k).map fun x => (hi32 (Keccak.parity a x)).toNat,
       (List.range k).map fun x => (lo32 (Keccak.parity a x)).toNat) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.range_succ, List.foldl_append, ih, pC]
  rw [tsForRange_eq_foldl _ pC 5 ([], []) (by unfold MAX_SAFE_INT; omega)]
  · rw [hc_fold 5, bind_ok]
    -- Step 2: dHi, dLo = delta a x for x in 0..4
    let cHiL := (List.range 5).map fun x => (hi32 (Keccak.parity a x)).toNat
    let cLoL := (List.range 5).map fun x => (lo32 (Keccak.parity a x)).toNat
    have hcHi_get : ∀ i < 5, tsArrGet cHiL i = .ok (hi32 (Keccak.parity a i)).toNat := by
      intro i hi; rw [tsArrGet_ok (by simp [cHiL, hi])]; simp [cHiL]
    have hcLo_get : ∀ i < 5, tsArrGet cLoL i = .ok (lo32 (Keccak.parity a i)).toNat := by
      intro i hi; rw [tsArrGet_ok (by simp [cLoL, hi])]; simp [cLoL]
    let pD (acc : List Nat × List Nat) (x : Nat) :=
      (acc.1 ++ [(hi32 (Keccak.delta a x)).toNat], acc.2 ++ [(lo32 (Keccak.delta a x)).toNat])
    have hd_fold : ∀ k, (List.range k).foldl pD ([], []) =
        ((List.range k).map fun x => (hi32 (Keccak.delta a x)).toNat,
         (List.range k).map fun x => (lo32 (Keccak.delta a x)).toNat) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [List.range_succ, List.foldl_append, ih, pD]
    rw [tsForRange_eq_foldl _ pD 5 ([], []) (by unfold MAX_SAFE_INT; omega)]
    · rw [hd_fold 5, bind_ok]
      -- Step 3: bHi, bLo = rhoPi a i for i in 0..24
      let dHiL := (List.range 5).map fun x => (hi32 (Keccak.delta a x)).toNat
      let dLoL := (List.range 5).map fun x => (lo32 (Keccak.delta a x)).toNat
      have hdHi_get : ∀ i < 5, tsArrGet dHiL i = .ok (hi32 (Keccak.delta a i)).toNat := by
        intro i hi; rw [tsArrGet_ok (by simp [dHiL, hi])]; simp [dHiL]
      have hdLo_get : ∀ i < 5, tsArrGet dLoL i = .ok (lo32 (Keccak.delta a i)).toNat := by
        intro i hi; rw [tsArrGet_ok (by simp [dLoL, hi])]; simp [dLoL]
      let bArr : Keccak.State := Array.ofFn (n := 25) fun i => Keccak.rhoPi a i.val
      have hbArr_hi : stateHi bArr = (List.range 25).map fun i => (hi32 (Keccak.rhoPi a i)).toNat := by
        rw [stateHi, list_ofFn_eq_range_map, List.map_map]; rfl
      have hbArr_lo : stateLo bArr = (List.range 25).map fun i => (lo32 (Keccak.rhoPi a i)).toNat := by
        rw [stateLo, list_ofFn_eq_range_map, List.map_map]; rfl
      let pB (acc : List Nat × List Nat) (i : Nat) :=
        (acc.1 ++ [(hi32 (Keccak.rhoPi a i)).toNat], acc.2 ++ [(lo32 (Keccak.rhoPi a i)).toNat])
      have hb_fold : ∀ k, (List.range k).foldl pB ([], []) =
          ((List.range k).map fun i => (hi32 (Keccak.rhoPi a i)).toNat,
           (List.range k).map fun i => (lo32 (Keccak.rhoPi a i)).toNat) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => simp [List.range_succ, List.foldl_append, ih, pB]
      rw [tsForRange_eq_foldl _ pB 25 ([], []) (by unfold MAX_SAFE_INT; omega)]
      · rw [hb_fold 25, ← hbArr_hi, ← hbArr_lo, bind_ok]
        -- Step 4: nHi, nLo = chi bArr i (^ rc[r] if i = 0)
        have hbArr_sz : bArr.size = 25 := by simp [bArr]
        let outFn (i : Nat) : Keccak.Lane :=
          if i = 0 then Keccak.chi bArr i ^^^ Keccak.rc[r]! else Keccak.chi bArr i
        let pN (acc : List Nat × List Nat) (i : Nat) :=
          (acc.1 ++ [(hi32 (outFn i)).toNat], acc.2 ++ [(lo32 (outFn i)).toNat])
        have hn_fold : ∀ k, (List.range k).foldl pN ([], []) =
            ((List.range k).map fun i => (hi32 (outFn i)).toNat,
             (List.range k).map fun i => (lo32 (outFn i)).toNat) := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => simp [List.range_succ, List.foldl_append, ih, pN]
        rw [tsForRange_eq_foldl _ pN 25 ([], []) (by unfold MAX_SAFE_INT; omega)]
        · rw [hn_fold 25, bind_ok, pure_eq_ok]
          have hr_eq : Keccak.round a Keccak.rc[r]! = Array.ofFn (n := 25) (fun i => outFn i.val) := by
            simp [Keccak.round, Id.run, pure, bArr, outFn]
          rw [hr_eq]
          have hh : stateHi (Array.ofFn (n := 25) fun i => outFn i.val) = (List.range 25).map (fun i => (hi32 (outFn i)).toNat) := by
            rw [stateHi, list_ofFn_eq_range_map 25 outFn, List.map_map]; rfl
          have hl : stateLo (Array.ofFn (n := 25) fun i => outFn i.val) = (List.range 25).map (fun i => (lo32 (outFn i)).toNat) := by
            rw [stateLo, list_ofFn_eq_range_map 25 outFn, List.map_map]; rfl
          rw [hh, hl]
        · intro i acc hi _; rcases acc with ⟨nHi, nLo⟩; dsimp only
          let row := i / 5 * 5; let i1 := row + (i + 1) % 5; let i2 := row + (i + 2) % 5
          have hi1 : i1 < 25 := by omega
          have hi2 : i2 < 25 := by omega
          rw [tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
              tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
              tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
              tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
              tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
              tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
              tsArrGet_stateHi bArr i (by omega), bind_ok,
              tsArrGet_stateHi bArr i1 (by omega), bind_ok, tsU32BitNot_bv, bind_ok, tsU32_bv, bind_ok,
              tsArrGet_stateHi bArr i2 (by omega), bind_ok, tsBitAnd32_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
              tsArrGet_stateLo bArr i (by omega), bind_ok,
              tsArrGet_stateLo bArr i1 (by omega), bind_ok, tsU32BitNot_bv, bind_ok, tsU32_bv, bind_ok,
              tsArrGet_stateLo bArr i2 (by omega), bind_ok, tsBitAnd32_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok]
          have hchih : hi32 bArr[i]! ^^^ (~~~hi32 bArr[i1]! &&& hi32 bArr[i2]!) = hi32 (Keccak.chi bArr i) := by
            simp [Keccak.chi, hi32_xor, hi32_and, hi32_not, row, i1, i2]
          have hchil : lo32 bArr[i]! ^^^ (~~~lo32 bArr[i1]! &&& lo32 bArr[i2]!) = lo32 (Keccak.chi bArr i) := by
            simp [Keccak.chi, lo32_xor, lo32_and, lo32_not, row, i1, i2]
          rw [hchih, hchil]
          by_cases h0 : i = 0
          · subst h0
            simp only [beq_self_eq_true, ↓reduceIte]
            rw [tsArrGet_rcHi r hr, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
                tsArrGet_rcLo r hr, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok, pure_eq_ok, bind_ok, pure_eq_ok]
            simp [pN, outFn, hi32_xor, lo32_xor]
          · have h0b : (i == 0) = false := beq_false_of_ne h0
            simp only [h0b, Bool.false_eq_true, ↓reduceIte, pure_eq_ok, bind_ok, pN, outFn, h0]
      · intro i acc hi _; rcases acc with ⟨bHi, bLo⟩; dsimp only
        let x := i % 5; let y := i / 5; let src := (x + 3 * y) % 5 + 5 * x
        have hsrc_lt : src < 25 := by omega
        rw [tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
            tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
            tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
            tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
        have hsrc_def : (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5) = src := rfl
        rw [hsrc_def,
            tsArrGet_stateHi a src (by omega), bind_ok,
            tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
            hdHi_get (src % 5) (by omega), bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
            tsArrGet_stateLo a src (by omega), bind_ok,
            bind_ok,
            hdLo_get (src % 5) (by omega), bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
            tsArrGet_rot src hsrc_lt, bind_ok]
        have hth_h : hi32 a[src]! ^^^ hi32 (Keccak.delta a (src % 5)) = hi32 (Keccak.theta a src) := by
          simp [Keccak.theta, hi32_xor]
        have hth_l : lo32 a[src]! ^^^ lo32 (Keccak.delta a (src % 5)) = lo32 (Keccak.theta a src) := by
          simp [Keccak.theta, lo32_xor]
        rw [hth_h, hth_l]
        have ⟨hrot_lt, hrot_ne32⟩ := rot_bounds src hsrc_lt
        let rot := Keccak.rotations[src]!
        by_cases h0 : rot = 0
        · simp only [rot] at h0
          simp only [h0, beq_self_eq_true, ↓reduceIte, pure_eq_ok, bind_ok, pB, Keccak.rhoPi]
          have hrz : (Keccak.theta a src).rotateLeft 0 = Keccak.theta a src := by
            apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
          rw [hsrc_def, h0, hrz]
        · have h0b : (Keccak.rotations[src]! == 0) = false := beq_false_of_ne h0
          simp only [h0b, Bool.false_eq_true, ↓reduceIte]
          by_cases h32 : Keccak.rotations[src]! < 32
          · simp only [h32, ↓reduceIte]
            rw [tsU32Shl_bv _ _ h32, bind_ok,
                tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
                tsUshr32_bv _ _ (by omega), bind_ok, tsU32BitOr_bv, bind_ok, tsU32_bv, bind_ok,
                tsU32Shl_bv _ _ h32, bind_ok,
                bind_ok,
                tsUshr32_bv _ _ (by omega), bind_ok, tsU32BitOr_bv, bind_ok, tsU32_bv, bind_ok,
                pure_eq_ok, bind_ok, pure_eq_ok, bind_ok, pure_eq_ok]
            have hrlh := u64_rotl_lt32_hi (Keccak.theta a src) Keccak.rotations[src]! (by omega) h32
            have hrll := u64_rotl_lt32_lo (Keccak.theta a src) Keccak.rotations[src]! (by omega) h32
            simp only [pB, Keccak.rhoPi, hsrc_def, hrlh, hrll]
          · simp only [h32, ↓reduceIte]
            have hs_pos : 0 < Keccak.rotations[src]! - 32 := by omega
            have hs_lt : Keccak.rotations[src]! - 32 < 32 := by omega
            rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
                tsU32Shl_bv _ _ hs_lt, bind_ok,
                tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
                tsUshr32_bv _ _ (by omega), bind_ok, tsU32BitOr_bv, bind_ok, tsU32_bv, bind_ok,
                tsU32Shl_bv _ _ hs_lt, bind_ok,
                bind_ok,
                tsUshr32_bv _ _ (by omega), bind_ok, tsU32BitOr_bv, bind_ok, tsU32_bv, bind_ok,
                pure_eq_ok, bind_ok, pure_eq_ok, bind_ok, pure_eq_ok]
            have hrgh := u64_rotl_gt32_hi (Keccak.theta a src) Keccak.rotations[src]! (by omega) hrot_lt
            have hrgl := u64_rotl_gt32_lo (Keccak.theta a src) Keccak.rotations[src]! (by omega) hrot_lt
            have hsub : 32 - (Keccak.rotations[src]! - 32) = 64 - Keccak.rotations[src]! := by omega
            simp only [pB, Keccak.rhoPi, hsrc_def, hsub, hrgh, hrgl]
    · intro x acc hx _; rcases acc with ⟨dHi, dLo⟩; dsimp only
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
          hcHi_get ((x + 4) % 5) (by omega), bind_ok, hcHi_get ((x + 1) % 5) (by omega), bind_ok,
          tsU32Shl_bv _ 1 (by decide), bind_ok, hcLo_get ((x + 1) % 5) (by omega), bind_ok,
          tsUshr32_bv _ 31 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
          tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
          hcLo_get ((x + 4) % 5) (by omega), bind_ok, bind_ok,
          tsU32Shl_bv _ 1 (by decide), bind_ok, bind_ok,
          tsUshr32_bv _ 31 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
          tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok, pure_eq_ok]
      have hrot1h := u64_rotl_lt32_hi (Keccak.parity a ((x + 1) % 5)) 1 (by decide) (by decide)
      have hrot1l := u64_rotl_lt32_lo (Keccak.parity a ((x + 1) % 5)) 1 (by decide) (by decide)
      simp only [pD, Keccak.delta, hi32_xor, lo32_xor, hrot1h, hrot1l]
  · intro x acc hx _; rcases acc with ⟨cHi, cLo⟩; dsimp only
    rw [tsArrGet_stateHi a x (by omega), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_stateHi a (x + 5) (by omega), bind_ok,
        tsBitXor32_bv, bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_stateHi a (x + 10) (by omega), bind_ok,
        tsBitXor32_bv, bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_stateHi a (x + 15) (by omega), bind_ok,
        tsBitXor32_bv, bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_stateHi a (x + 20) (by omega), bind_ok,
        tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
        tsArrGet_stateLo a x (by omega), bind_ok,
        bind_ok, tsArrGet_stateLo a (x + 5) (by omega), bind_ok,
        tsBitXor32_bv, bind_ok,
        bind_ok, tsArrGet_stateLo a (x + 10) (by omega), bind_ok,
        tsBitXor32_bv, bind_ok,
        bind_ok, tsArrGet_stateLo a (x + 15) (by omega), bind_ok,
        tsBitXor32_bv, bind_ok,
        bind_ok, tsArrGet_stateLo a (x + 20) (by omega), bind_ok,
        tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok, pure_eq_ok]
    simp [pC, Keccak.parity, hi32_xor, lo32_xor]

private theorem round_size (a : Keccak.State) (c : Keccak.Lane) :
    (Keccak.round a c).size = 25 := by
  simp [Keccak.round, Id.run, pure]

private theorem permute_size (a : Keccak.State) (ha : a.size = 25) :
    (Keccak.permute a).size = 25 := by
  have h : ∀ (l : List Keccak.Lane) (s : Keccak.State), s.size = 25 → (l.foldl Keccak.round s).size = 25 := by
    intro l; induction l with
    | nil => intro s hs; exact hs
    | cons c cs ih => intro s _; dsimp only [List.foldl]; exact ih (Keccak.round s c) (round_size s c)
  have h2 : ∀ (arr : Array Keccak.Lane) (s : Keccak.State), s.size = 25 → (arr.foldl Keccak.round s).size = 25 := by
    intro arr s hs; rw [← Array.foldl_toList]; exact h arr.toList s hs
  exact h2 Keccak.rc a ha

theorem keccakPermute_correct (a : Keccak.State) (ha : a.size = 25) :
    keccakPermute (stateHi a) (stateLo a) =
      .ok { hi := stateHi (Keccak.permute a), lo := stateLo (Keccak.permute a) } := by
  unfold keccakPermute; dsimp only
  let stK (k : Nat) := (List.range k).foldl (fun s r => Keccak.round s Keccak.rc[r]!) a
  have hstK_sz : ∀ k, (stK k).size = 25 := by
    intro k; induction k with
    | zero => exact ha
    | succ k _ => rw [show stK (k + 1) = Keccak.round (stK k) Keccak.rc[k]! by simp [stK, List.range_succ, List.foldl_append]]; exact round_size _ _
  have hperm_eq : Keccak.permute a = stK 24 := by
    unfold Keccak.permute
    rw [← Array.foldl_toList]
    have hrc : Keccak.rc.toList = (List.range 24).map (fun r => Keccak.rc[r]!) := by
      apply List.ext_getElem
      · simp [Keccak.rc]
      · intro i hi _; simp only [Array.getElem_toList, List.getElem_map, List.getElem_range]
        rw [getElem!_pos Keccak.rc i (by simp [Keccak.rc] at hi ⊢; omega)]
    rw [hrc, List.foldl_map]
  let pStep (_ : List Nat × List Nat) (r : Nat) := (stateHi (stK (r + 1)), stateLo (stK (r + 1)))
  have hfold : ∀ k, (List.range k).foldl pStep (stateHi a, stateLo a) = (stateHi (stK k), stateLo (stK k)) := by
    intro k; cases k with
    | zero => rfl
    | succ k => simp [List.range_succ, List.foldl_append, pStep]
  have hloop : tsForRange 24 (stateHi a, stateLo a) (fun (hi, lo) r => do
      let __r1 ← keccakRound hi lo r
      let nxt : U64State := __r1
      let hi := nxt.hi; let lo := nxt.lo; pure (hi, lo)) =
      .ok (stateHi (Keccak.permute a), stateLo (Keccak.permute a)) := by
    rw [hperm_eq, ← hfold 24]
    refine tsForRange_eq_foldl _ pStep 24 _ (by unfold MAX_SAFE_INT; omega) ?_
    intro r s hr hs; rw [hfold r] at hs; subst hs; dsimp only
    rw [keccakRound_correct (stK r) (hstK_sz r) r hr, bind_ok, pure_eq_ok]
    simp [pStep, stK, List.range_succ, List.foldl_append]
  rw [hloop, bind_ok, pure_eq_ok]

/-! ## Absorb Block & Feed Equivalence -/

private def pack8le (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) : BitVec 64 :=
  b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| (b2.zeroExtend 64 <<< 16) |||
  (b3.zeroExtend 64 <<< 24) ||| (b4.zeroExtend 64 <<< 32) ||| (b5.zeroExtend 64 <<< 40) |||
  (b6.zeroExtend 64 <<< 48) ||| (b7.zeroExtend 64 <<< 56)

def absorbLanes (a : Keccak.State) (block : Bytes) : Keccak.State :=
  Array.ofFn (n := 25) fun i =>
    if i.val < 17 then
      a[i.val]! ^^^ pack8le
        block[8 * i.val]! block[8 * i.val + 1]! block[8 * i.val + 2]! block[8 * i.val + 3]!
        block[8 * i.val + 4]! block[8 * i.val + 5]! block[8 * i.val + 6]! block[8 * i.val + 7]!
    else a[i.val]!

private theorem absorbLanes_size (a : Keccak.State) (block : Bytes) :
    (absorbLanes a block).size = 25 := by simp [absorbLanes]

theorem keccakAbsorbBlock_correct (a : Keccak.State) (ha : a.size = 25)
    (block : Bytes) (hbl : block.length = 136) :
    keccakAbsorbBlock (stateHi a) (stateLo a) block =
      .ok { hi := stateHi (Keccak.permute (absorbLanes a block)),
            lo := stateLo (Keccak.permute (absorbLanes a block)) } := by
  unfold keccakAbsorbBlock; dsimp only
  let laneVal (lane : Nat) : Keccak.Lane :=
    if lane < 17 then
      a[lane]! ^^^ pack8le
        block[8 * lane]! block[8 * lane + 1]! block[8 * lane + 2]! block[8 * lane + 3]!
        block[8 * lane + 4]! block[8 * lane + 5]! block[8 * lane + 6]! block[8 * lane + 7]!
    else a[lane]!
  have habs_hi : stateHi (absorbLanes a block) = (List.range 25).map (fun l => (hi32 (laneVal l)).toNat) := by
    rw [stateHi, absorbLanes, list_ofFn_eq_range_map 25 laneVal, List.map_map]; rfl
  have habs_lo : stateLo (absorbLanes a block) = (List.range 25).map (fun l => (lo32 (laneVal l)).toNat) := by
    rw [stateLo, absorbLanes, list_ofFn_eq_range_map 25 laneVal, List.map_map]; rfl
  let pStep (acc : List Nat × List Nat) (lane : Nat) :=
    (acc.1 ++ [(hi32 (laneVal lane)).toNat], acc.2 ++ [(lo32 (laneVal lane)).toNat])
  have hfold : ∀ k, (List.range k).foldl pStep ([], []) =
      ((List.range k).map fun l => (hi32 (laneVal l)).toNat,
       (List.range k).map fun l => (lo32 (laneVal l)).toNat) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.range_succ, List.foldl_append, ih, pStep]
  rw [tsForRange_eq_foldl _ pStep 25 ([], []) (by unfold MAX_SAFE_INT; omega)]
  · rw [hfold 25, ← habs_hi, ← habs_lo, bind_ok,
        keccakPermute_correct (absorbLanes a block) (absorbLanes_size a block)]
  · intro lane acc hlane _; rcases acc with ⟨xHi, xLo⟩; dsimp only
    by_cases hlt : lane < 17
    · simp only [hlt, ↓reduceIte]
      have hmul : lane * 8 = 8 * lane := Nat.mul_comm _ _
      have hb_ext : ∀ (k : Nat) (hk : k < block.length),
          (block[k]'hk).toNat = ((block[k]'hk).zeroExtend 32).toNat := by
        intro k hk; have := (block[k]'hk).isLt
        simp [Nat.mod_eq_of_lt (show (block[k]'hk).toNat < 2 ^ 32 by omega)]
      rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok, hmul,
          tsBytesGet_ok (by omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok,
          hb_ext (8 * lane) (by omega), hb_ext (8 * lane + 1) (by omega), tsU32Shl_bv _ 8 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok,
          hb_ext (8 * lane + 2) (by omega), tsU32Shl_bv _ 16 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok,
          hb_ext (8 * lane + 3) (by omega), tsU32Shl_bv _ 24 (by decide), bind_ok, tsU32BitOr_bv, bind_ok, tsU32_bv, bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok,
          hb_ext (8 * lane + 4) (by omega), hb_ext (8 * lane + 5) (by omega), tsU32Shl_bv _ 8 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok,
          hb_ext (8 * lane + 6) (by omega), tsU32Shl_bv _ 16 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok,
          hb_ext (8 * lane + 7) (by omega), tsU32Shl_bv _ 24 (by decide), bind_ok, tsU32BitOr_bv, bind_ok, tsU32_bv, bind_ok,
          tsArrGet_stateHi a lane (by omega), bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
          tsArrGet_stateLo a lane (by omega), bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
          pure_eq_ok, bind_ok, pure_eq_ok]
      have hget : ∀ (k : Nat) (hk : k < block.length), block[k]'hk = block[k]! := fun k hk =>
        (getElem!_pos block k hk).symm
      have ⟨hp8h, hp8l⟩ := bv64_pack8_le
        block[8 * lane]! block[8 * lane + 1]! block[8 * lane + 2]! block[8 * lane + 3]!
        block[8 * lane + 4]! block[8 * lane + 5]! block[8 * lane + 6]! block[8 * lane + 7]!
      rw [hget (8 * lane) (by omega), hget (8 * lane + 1) (by omega), hget (8 * lane + 2) (by omega),
          hget (8 * lane + 3) (by omega), hget (8 * lane + 4) (by omega), hget (8 * lane + 5) (by omega),
          hget (8 * lane + 6) (by omega), hget (8 * lane + 7) (by omega)]
      simp only [pStep, laneVal, hlt, ↓reduceIte, hi32_xor, lo32_xor, pack8le, hp8h, hp8l, bv32_pack4_le]
    · simp only [hlt, ↓reduceIte]
      rw [tsArrGet_stateHi a lane (by omega), bind_ok,
          tsArrGet_stateLo a lane (by omega), bind_ok, pure_eq_ok, bind_ok, pure_eq_ok]
      simp [pStep, laneVal, hlt]

/-! ## Bridging absorbLanes to Spec.Keccak.feed / finalize -/

private theorem pack8le_eq_xor (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    pack8le b0 b1 b2 b3 b4 b5 b6 b7 =
      ((((((((0 : BitVec 64)
        ^^^ (b0.zeroExtend 64 <<< 0))
        ^^^ (b1.zeroExtend 64 <<< 8))
        ^^^ (b2.zeroExtend 64 <<< 16))
        ^^^ (b3.zeroExtend 64 <<< 24))
        ^^^ (b4.zeroExtend 64 <<< 32))
        ^^^ (b5.zeroExtend 64 <<< 40))
        ^^^ (b6.zeroExtend 64 <<< 48))
        ^^^ (b7.zeroExtend 64 <<< 56) := by
  have h8 : ∀ (b : BitVec 8) (k : Nat), 8 ≤ k → b.getLsbD k = false := fun b k hk => by
    simp only [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hk))
  have hl : ∀ (b : BitVec 8) (s i : Nat), i < 64 →
      ((b.zeroExtend 64 <<< s).getLsbD i) = (decide (s ≤ i ∧ i < s + 8) && b.getLsbD (i - s)) := by
    intro b s i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases hs : i < s
    · simp [hs, show ¬(s ≤ i ∧ i < s + 8) by omega]
    · by_cases h8' : i < s + 8
      · simp [hs, show s ≤ i ∧ i < s + 8 by omega, show i - s < 64 by omega]
      · simp [hs, show ¬(s ≤ i ∧ i < s + 8) by omega, h8 b (i - s) (by omega)]
  have h0 : ∀ (b : BitVec 8) (i : Nat), i < 64 →
      (b.zeroExtend 64).getLsbD i = (decide (i < 8) && b.getLsbD i) := by
    intro b i hi; simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h : i < 8
    · simp [h]
    · simp [h, h8 b i (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack8le, BitVec.getLsbD_or, BitVec.getLsbD_xor,
             hl _ _ i hi, h0 _ i hi]
  by_cases c0 : i < 8
  · simp [c0, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
          show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
          show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
          show ¬(56 ≤ i ∧ i < 64) by omega]
  · by_cases c1 : i < 16
    · simp [c0, show 8 ≤ i ∧ i < 16 by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
            show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
            show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
            show ¬(56 ≤ i ∧ i < 64) by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬(8 ≤ i ∧ i < 16) by omega, show 16 ≤ i ∧ i < 24 by omega,
              show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
              show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
              show ¬(56 ≤ i ∧ i < 64) by omega]
      · by_cases c3 : i < 32
        · simp [c0, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                show 24 ≤ i ∧ i < 32 by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
                show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
                show ¬(56 ≤ i ∧ i < 64) by omega]
        · by_cases c4 : i < 40
          · simp [c0, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                  show ¬(24 ≤ i ∧ i < 32) by omega, show 32 ≤ i ∧ i < 40 by omega,
                  show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
                  show ¬(56 ≤ i ∧ i < 64) by omega]
          · by_cases c5 : i < 48
            · simp [c0, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                    show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
                    show 40 ≤ i ∧ i < 48 by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
                    show ¬(56 ≤ i ∧ i < 64) by omega]
            · by_cases c6 : i < 56
              · simp [c0, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
                      show ¬(40 ≤ i ∧ i < 48) by omega, show 48 ≤ i ∧ i < 56 by omega,
                      show ¬(56 ≤ i ∧ i < 64) by omega]
              · simp [c0, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
                      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
                      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
                      show 56 ≤ i ∧ i < 64 by omega]

private theorem xorByte_size (a : Keccak.State) (pos : Nat) (b : Byte) :
    (Keccak.xorByte a pos b).size = a.size := by
  simp [Keccak.xorByte]

private theorem xorByte_get (a : Keccak.State) (ha : a.size = 25) (pos : Nat) (hpos : pos < 136)
    (b : Byte) (i : Nat) (hi : i < 25) :
    (Keccak.xorByte a pos b)[i]! =
      if i = pos / 8 then a[i]! ^^^ (b.zeroExtend 64 <<< (8 * (pos % 8))) else a[i]! := by
  unfold Keccak.xorByte
  have h1 : pos / 8 < a.size := by omega
  have h2 : i < (a.setIfInBounds (pos / 8) (a[pos / 8]! ^^^ (b.zeroExtend 64 <<< (8 * (pos % 8))))).size := by
    simp [ha, hi]
  rw [getElem!_pos _ i h2, Array.getElem_setIfInBounds (by omega)]
  by_cases heq : pos / 8 = i
  · subst heq; simp [getElem!_pos a (pos / 8) h1]
  · have hne : i ≠ pos / 8 := fun h => heq h.symm
    simp [heq, hne, getElem!_pos a i (by omega)]

private theorem xorByte_zero (a : Keccak.State) (ha : a.size = 25) (pos : Nat) (hpos : pos < 136) :
    Keccak.xorByte a pos 0 = a := by
  apply Array.ext
  · simp [xorByte_size]
  · intro i hi1 hi2
    rw [← getElem!_pos _ i hi1, ← getElem!_pos a i hi2, xorByte_get a ha pos hpos 0 i (by omega)]
    split <;> simp

private theorem xorByte_combine (a : Keccak.State) (ha : a.size = 25) (pos : Nat) (hpos : pos < 136)
    (b1 b2 : Byte) :
    Keccak.xorByte (Keccak.xorByte a pos b1) pos b2 = Keccak.xorByte a pos (b1 ^^^ b2) := by
  apply Array.ext
  · simp [xorByte_size]
  · intro i hi1 hi2
    have hsz1 : (Keccak.xorByte a pos b1).size = 25 := by rw [xorByte_size]; exact ha
    rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2,
        xorByte_get _ hsz1 pos hpos b2 i (by rw [xorByte_size, xorByte_size, ha] at hi1; exact hi1),
        xorByte_get a ha pos hpos b1 i (by rw [xorByte_size, xorByte_size, ha] at hi1; exact hi1),
        xorByte_get a ha pos hpos (b1 ^^^ b2) i (by rw [xorByte_size, xorByte_size, ha] at hi1; exact hi1)]
    split
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      by_cases hlt : j < 8 * (pos % 8)
      · simp [hlt]
      · simp only [hlt, hj, show j - 8 * (pos % 8) < 64 by omega, decide_true, Bool.true_and, decide_false, Bool.not_false]
        cases a[i]!.getLsbD j <;> cases b1.getLsbD (j - 8 * (pos % 8)) <;> cases b2.getLsbD (j - 8 * (pos % 8)) <;> rfl
    · rfl

private theorem foldl_xorByte_eq_absorbLanes (a : Keccak.State) (ha : a.size = 25)
    (block : Bytes) (_hbl : block.length = 136) :
    (List.range 136).foldl (fun s pos => Keccak.xorByte s pos block[pos]!) a = absorbLanes a block := by
  let accLane (i k : Nat) : Keccak.Lane :=
    (List.range 8).foldl (fun acc j =>
      if 8 * i + j < k then acc ^^^ (block[8 * i + j]!.zeroExtend 64 <<< (8 * j)) else acc) 0
  have hinv : ∀ k ≤ 136,
      let s := (List.range k).foldl (fun s pos => Keccak.xorByte s pos block[pos]!) a
      s.size = 25 ∧ ∀ i < 25, s[i]! = a[i]! ^^^ accLane i k := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨ha, fun i _ => ?_⟩
      simp [accLane, List.range_succ]
    | succ k ih =>
      have ⟨hsz, hget⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [xorByte_size]; exact hsz, fun i hi => ?_⟩
      rw [xorByte_get _ hsz k (by omega) block[k]! i hi, hget i hi]
      have hstep : ∀ (j0 : Nat) (init : Keccak.Lane),
          j0 ≤ 8 →
          (List.range j0).foldl (fun acc j =>
            if 8 * i + j < k + 1 then acc ^^^ (block[8 * i + j]!.zeroExtend 64 <<< (8 * j)) else acc) init =
          if i = k / 8 ∧ k % 8 < j0 then
            ((List.range j0).foldl (fun acc j =>
              if 8 * i + j < k then acc ^^^ (block[8 * i + j]!.zeroExtend 64 <<< (8 * j)) else acc) init) ^^^
              (block[k]!.zeroExtend 64 <<< (8 * (k % 8)))
          else
            (List.range j0).foldl (fun acc j =>
              if 8 * i + j < k then acc ^^^ (block[8 * i + j]!.zeroExtend 64 <<< (8 * j)) else acc) init := by
        intro j0 init hj0
        induction j0 with
        | zero => simp
        | succ j0 ihj =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [ihj (by omega)]
          by_cases heq : 8 * i + j0 = k
          · have h1 : i = k / 8 := by omega
            have h2 : j0 = k % 8 := by omega
            subst h1; subst h2
            simp [show 8 * (k / 8) + k % 8 = k by omega]
          · have hiff : (8 * i + j0 < k + 1) ↔ (8 * i + j0 < k) := by omega
            have hne_mod : ¬(i = k / 8 ∧ k % 8 = j0) := by intro ⟨h1, h2⟩; omega
            have hiff2 : (i = k / 8 ∧ k % 8 < j0 + 1) ↔ (i = k / 8 ∧ k % 8 < j0) := by
              constructor
              · intro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
              · intro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
            simp only [hiff, hiff2]
            split <;> split
            · rw [BitVec.xor_assoc, BitVec.xor_comm (BitVec.zeroExtend 64 block[k]! <<< (8 * (k % 8))), ← BitVec.xor_assoc]
            · rfl
            · rfl
            · rfl
      have h8 := hstep 8 0 (by decide)
      have hmod8 : k % 8 < 8 := Nat.mod_lt k (by decide)
      simp only [accLane]
      rw [h8]
      by_cases heq : i = k / 8
      · simp [heq, hmod8, BitVec.xor_assoc]
      · simp [heq]
  have ⟨hsz, hget⟩ := hinv 136 (Nat.le_refl _)
  generalize hs136 : (List.range 136).foldl (fun s pos => Keccak.xorByte s pos block[pos]!) a = s136 at hsz hget ⊢
  apply Array.ext
  · rw [hsz, absorbLanes_size]
  · intro i hi1 hi2
    have hi : i < 25 := by rw [hsz] at hi1; exact hi1
    rw [← getElem!_pos _ i hi1, hget i hi]
    dsimp only [absorbLanes] at hi2 ⊢; rw [Array.getElem_ofFn]
    have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    by_cases hlt : i < 17
    · simp only [hlt, ↓reduceIte]
      apply congrArg (a[i]! ^^^ ·)
      dsimp only [accLane]; rw [h8]
      simp only [List.foldl_cons, List.foldl_nil,
                 show 8 * i < 136 by omega, show 8 * i + 1 < 136 by omega,
                 show 8 * i + 2 < 136 by omega, show 8 * i + 3 < 136 by omega,
                 show 8 * i + 4 < 136 by omega, show 8 * i + 5 < 136 by omega,
                 show 8 * i + 6 < 136 by omega, show 8 * i + 7 < 136 by omega, ↓reduceIte, Nat.add_zero]
      exact (pack8le_eq_xor _ _ _ _ _ _ _ _).symm
    · simp only [hlt, ↓reduceIte]
      dsimp only [accLane]; rw [h8]
      simp only [List.foldl_cons, List.foldl_nil,
                 show ¬(8 * i + 0 < 136) by omega, show ¬(8 * i + 1 < 136) by omega,
                 show ¬(8 * i + 2 < 136) by omega, show ¬(8 * i + 3 < 136) by omega,
                 show ¬(8 * i + 4 < 136) by omega, show ¬(8 * i + 5 < 136) by omega,
                 show ¬(8 * i + 6 < 136) by omega, show ¬(8 * i + 7 < 136) by omega, ↓reduceIte]
      exact BitVec.xor_zero

private theorem feed_prefix_lt136 (a : Keccak.State) (bs : Bytes) (hbs : bs.length < 136) :
    bs.foldl Keccak.feed (a, 0) =
      ((List.range bs.length).foldl (fun s pos => Keccak.xorByte s pos bs[pos]!) a, bs.length) := by
  suffices h : ∀ k (hk : k ≤ bs.length),
      (bs.take k).foldl Keccak.feed (a, 0) =
        ((List.range k).foldl (fun s pos => Keccak.xorByte s pos bs[pos]!) a, k) by
    have := h bs.length (Nat.le_refl _)
    simpa using this
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have htake : bs.take (k + 1) = bs.take k ++ [bs[k]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Keccak.feed, show ¬(k + 1 = 136) by omega, ↓reduceIte, getElem!_pos bs k (by omega)]

private theorem feed_block_136 (a : Keccak.State) (ha : a.size = 25)
    (block : Bytes) (hbl : block.length = 136) :
    block.foldl Keccak.feed (a, 0) = (Keccak.permute (absorbLanes a block), 0) := by
  have hsplit : block = block.take 135 ++ [block[135]'(by omega)] := by
    have := List.take_succ_eq_append_getElem (l := block) (i := 135) (by omega)
    rw [show 135 + 1 = 136 by rfl, ← hbl, List.take_length] at this
    exact this
  conv => lhs; rw [hsplit]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen135 : (block.take 135).length = 135 := by simp [hbl]
  rw [feed_prefix_lt136 a (block.take 135) (by omega), hlen135]
  have hfold135 : (List.range 135).foldl (fun s pos => Keccak.xorByte s pos (block.take 135)[pos]!) a =
      (List.range 135).foldl (fun s pos => Keccak.xorByte s pos block[pos]!) a := by
    have h : ∀ k ≤ 135, (List.range k).foldl (fun s pos => Keccak.xorByte s pos (block.take 135)[pos]!) a =
        (List.range k).foldl (fun s pos => Keccak.xorByte s pos block[pos]!) a := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        rw [getElem!_pos (block.take 135) k (by simp [hbl]; omega), List.getElem_take,
            getElem!_pos block k (by omega)]
    exact h 135 (Nat.le_refl _)
  rw [hfold135]
  simp only [Keccak.feed, ↓reduceIte]
  rw [← foldl_xorByte_eq_absorbLanes a ha block hbl]
  conv => rhs; rw [show (136 : Nat) = 135 + 1 by rfl, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [getElem!_pos block 135 (by omega)]

private theorem extractByte_eq_pair (w : BitVec 64) (bi : Nat) (hbi : bi < 8) :
    ((w >>> (8 * bi)).truncate 8).toNat =
      ((if bi < 4 then (lo32 w).toNat else (hi32 w).toNat) >>> ((bi % 4) * 8)) &&& 255 := by
  have h1 : ((w >>> (8 * bi)).truncate 8).toNat = (w.toNat / 2 ^ (8 * bi)) % 256 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [h1]
  have hmod : ∀ n, n &&& 255 = n % 256 := fun n => by
    rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [hmod, Nat.shiftRight_eq_div_pow]
  by_cases h4 : bi < 4
  · simp only [h4, ↓reduceIte, lo32, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h4, Nat.mul_comm bi 8]
    have hpow : 2 ^ 32 = 2 ^ (8 * bi) * 2 ^ (32 - 8 * bi) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (w.toNat % 2 ^ 32) / 2 ^ (8 * bi) = (w.toNat / 2 ^ (8 * bi)) % 2 ^ (32 - 8 * bi) := by
      rw [hpow, Nat.mod_mul_right_div_self]
    have hdvd : 256 ∣ 2 ^ (32 - 8 * bi) := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl]
      exact Nat.pow_dvd_pow 2 (by omega)
    rw [hdiv, Nat.mod_mod_of_dvd _ hdvd]
  · simp only [h4, ↓reduceIte, hi32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hbi' : bi % 4 = bi - 4 := by omega
    have h2 : w.toNat / 2 ^ 32 < 2 ^ 32 := by
      have := w.isLt; exact Nat.div_lt_of_lt_mul (by omega)
    rw [hbi', Nat.mod_eq_of_lt h2, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 3; omega

private theorem squeeze_append (a : Keccak.State) (pos n : Nat) :
    let step (st : Keccak.State × Nat × Bytes) (_ : Nat) :=
      let (cur, p, out) := st
      let (blk, atP) := if p = 136 then (Keccak.permute cur, 0) else (cur, p)
      (blk, atP + 1, out ++ [Keccak.extractByte blk atP])
    ((List.range n).foldl step (a, pos, [])).2.2 = Keccak.squeeze a pos n := by
  suffices h : ∀ (n : Nat) (a : Keccak.State) (pos : Nat) (pfx : Bytes),
      ((List.range n).foldl (fun (st : Keccak.State × Nat × Bytes) _ =>
        let (cur, p, out) := st
        let (blk, atP) := if p = 136 then (Keccak.permute cur, 0) else (cur, p)
        (blk, atP + 1, out ++ [Keccak.extractByte blk atP])) (a, pos, pfx)).2.2 =
      pfx ++ Keccak.squeeze a pos n by
    simpa using h n a pos []
  intro n; induction n with
  | zero => intro a pos pfx; simp [Keccak.squeeze]
  | succ n ih =>
    intro a pos pfx
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [Keccak.squeeze]
    have hstep := ih (if pos = 136 then Keccak.permute a else a)
                     ((if pos = 136 then 0 else pos) + 1)
                     (pfx ++ [Keccak.extractByte (if pos = 136 then Keccak.permute a else a) (if pos = 136 then 0 else pos)])
    split at hstep <;> simp_all [List.append_assoc]

private theorem tsBytesFromNums_map_toNat (bs : Bytes) :
    tsBytesFromNums (bs.map BitVec.toNat) = .ok bs := by
  unfold tsBytesFromNums
  have hall : (bs.map BitVec.toNat).all (fun x => decide (x < 256)) = true := by
    rw [List.all_eq_true]; intro x hx; rw [List.mem_map] at hx
    rcases hx with ⟨b, _, rfl⟩; exact decide_eq_true b.isLt
  have hmap : (bs.map BitVec.toNat).map (BitVec.ofNat 8) = bs := by
    clear hall
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons, BitVec.ofNat_toNat, BitVec.setWidth_eq, ih]
  simp [hall, hmap]

theorem shake256Core_correct (msg : Bytes) (outLen : Nat)
    (hmsg : msg.length ≤ 2 ^ 48) (hout : outLen ≤ 2 ^ 48) :
    shake256Core msg outLen = .ok (Spec.shake256 msg outLen) := by
  unfold shake256Core; dsimp only
  -- Step 1: init 25 zeros
  have hinit : tsForRange 25 ([], []) (fun (initHi, initLo) _ =>
      pure (initHi ++ [0], initLo ++ [0])) =
      .ok (stateHi (Array.replicate 25 0), stateLo (Array.replicate 25 0)) := by
    have h1 : ∀ k, (List.range k).foldl (fun (acc : List Nat × List Nat) _ => (acc.1 ++ [0], acc.2 ++ [0])) ([], []) =
        (List.replicate k 0, List.replicate k 0) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [List.range_succ, List.foldl_append, ih, List.replicate_succ']
    have h2 : tsForRange 25 ([], []) (fun (initHi, initLo) _ => pure (initHi ++ [0], initLo ++ [0])) =
        .ok (List.replicate 25 0, List.replicate 25 0) := by
      rw [← h1 25]
      refine tsForRange_eq_foldl _ (fun acc _ => (acc.1 ++ [0], acc.2 ++ [0])) 25 ([], []) (by unfold MAX_SAFE_INT; omega) ?_
      intro _ acc _ _; rcases acc with ⟨a, b⟩; rfl
    rw [h2]; rfl
  rw [hinit, bind_ok]
  rw [tsBytesLen_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok]
  -- Step 2: absorb fullBlocks = msg.length / 136 blocks
  let fullBlocks := msg.length / 136
  let feedK (k : Nat) : Keccak.State :=
    (List.range k).foldl (fun a b => Keccak.permute (absorbLanes a ((msg.drop (b * 136)).take 136)))
      (Array.replicate 25 0)
  have hfeedK_sz : ∀ k, (feedK k).size = 25 := by
    intro k; induction k with
    | zero => simp [feedK]
    | succ k ih =>
      rw [show feedK (k + 1) = Keccak.permute (absorbLanes (feedK k) ((msg.drop (k * 136)).take 136)) by
        simp [feedK, List.range_succ, List.foldl_append]]
      exact permute_size _ (absorbLanes_size _ _)
  have hfeedK_spec : ∀ k ≤ fullBlocks,
      (msg.take (k * 136)).foldl Keccak.feed Keccak.initial = (feedK k, 0) := by
    intro k hk; induction k with
    | zero => simp [feedK, Keccak.initial]
    | succ k ih =>
      have htake : msg.take ((k + 1) * 136) = msg.take (k * 136) ++ (msg.drop (k * 136)).take 136 := by
        rw [Nat.add_mul, Nat.one_mul, List.take_add]
      rw [htake, List.foldl_append, ih (by omega)]
      have hbl : ((msg.drop (k * 136)).take 136).length = 136 := by
        simp; have : (k + 1) * 136 ≤ msg.length := by
          have := Nat.mul_le_mul_right 136 hk; have := Nat.div_mul_le_self msg.length 136; omega
        omega
      rw [feed_block_136 (feedK k) (hfeedK_sz k) _ hbl]
      simp [feedK, List.range_succ, List.foldl_append]
  let pFull (_ : List Nat × List Nat) (b : Nat) := (stateHi (feedK (b + 1)), stateLo (feedK (b + 1)))
  have hfull_fold : ∀ k, (List.range k).foldl pFull (stateHi (Array.replicate 25 0), stateLo (Array.replicate 25 0)) =
      (stateHi (feedK k), stateLo (feedK k)) := by
    intro k; cases k with
    | zero => rfl
    | succ k => simp [List.range_succ, List.foldl_append, pFull]
  have hfullLoop : tsForRange fullBlocks (stateHi (Array.replicate 25 0), stateLo (Array.replicate 25 0))
      (fun (hi, lo) b => do
        let __t3 ← tsMul b 136; let __t4 ← tsMul b 136; let __t5 ← tsAdd __t4 136
        let __r6 ← tsBytesSlice msg __t3 __t5; let __r7 ← keccakAbsorbBlock hi lo __r6
        let nxt : U64State := __r7; let hi := nxt.hi; let lo := nxt.lo; pure (hi, lo)) =
      .ok (stateHi (feedK fullBlocks), stateLo (feedK fullBlocks)) := by
    rw [← hfull_fold fullBlocks]
    refine tsForRange_eq_foldl _ pFull fullBlocks _ (by unfold MAX_SAFE_INT; omega) ?_
    intro b s hb hs; rw [hfull_fold b] at hs; subst hs; dsimp only
    have hb_le : (b + 1) * 136 ≤ msg.length := by
      have h1 : b + 1 ≤ fullBlocks := hb
      have h2 := Nat.mul_le_mul_right 136 h1
      have h3 := Nat.div_mul_le_self msg.length 136
      omega
    have hmul : tsMul b 136 = .ok (b * 136) :=
      tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega)
    have hadd : tsAdd (b * 136) 136 = .ok (b * 136 + 136) :=
      tsAdd_ok (by unfold MAX_SAFE_INT; omega)
    have hslice : tsBytesSlice msg (b * 136) (b * 136 + 136) = .ok ((msg.drop (b * 136)).take 136) := by
      unfold tsBytesSlice
      simp [show b * 136 ≤ b * 136 + 136 ∧ b * 136 + 136 ≤ msg.length ∧ b * 136 + 136 ≤ MAX_SAFE_INT by unfold MAX_SAFE_INT; omega]
    have hbl_len : ((msg.drop (b * 136)).take 136).length = 136 := by simp; omega
    rw [hmul, bind_ok, bind_ok, hadd, bind_ok, hslice, bind_ok,
        keccakAbsorbBlock_correct (feedK b) (hfeedK_sz b) _ hbl_len, bind_ok, pure_eq_ok]
    simp [pFull, feedK, List.range_succ, List.foldl_append]
  rw [hfullLoop, bind_ok]
  -- Step 3: tail block + finalize
  have hmul_fb : fullBlocks * 136 ≤ msg.length := Nat.div_mul_le_self msg.length 136
  have hrem_lt : msg.length - fullBlocks * 136 < 136 := by
    have := Nat.lt_div_mul_add (a := msg.length) (b := 136) (by decide); omega
  let rem := msg.length - fullBlocks * 136
  rw [bind_ok,
      tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsSub_ok (by unfold MAX_SAFE_INT; omega) hmul_fb, bind_ok]
  let tailByte (i : Nat) : Byte :=
    let base : Byte := if i < rem then msg[fullBlocks * 136 + i]! else 0
    let wDom : Byte := if i = rem then base ^^^ 0x1f else base
    if i = 135 then wDom ^^^ 0x80 else wDom
  let tailBytes : Bytes := (List.range 136).map tailByte
  have htail_len : tailBytes.length = 136 := by simp [tailBytes]
  rw [tsMapRange_eq_map _ (fun i => (tailByte i).toNat) 136 (by unfold MAX_SAFE_INT; omega) (by
    intro i hi
    have hbp : ∀ {α : Type} (x : TSM α), (x >>= pure) = x := fun x => by cases x <;> rfl
    simp only [hbp]
    have hstep3 : ∀ (b1 : Byte),
        (if (i == 135) = true then tsBitXor32 b1.toNat 128 else pure b1.toNat) =
        .ok (if i = 135 then b1 ^^^ 0x80 else b1).toNat := by
      intro b1
      by_cases h135 : i = 135
      · subst h135; simp only [beq_self_eq_true, ↓reduceIte]
        rw [tsBitXor32_ok (by have := b1.isLt; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega)]; rfl
      · have hb : (i == 135) = false := beq_false_of_ne h135
        simp [hb, h135]; rfl
    have hstep2 : ∀ (b0 : Byte),
        (if (i == msg.length - fullBlocks * 136) = true then do
          let __ite16 ← tsBitXor32 b0.toNat 31
          if (i == 135) = true then tsBitXor32 __ite16 128 else pure __ite16
        else do
          let __ite16 ← pure b0.toNat
          if (i == 135) = true then tsBitXor32 __ite16 128 else pure __ite16) =
        .ok (let wDom := if i = rem then b0 ^^^ 0x1f else b0; if i = 135 then wDom ^^^ 0x80 else wDom).toNat := by
      intro b0
      by_cases hrem : i = rem
      · have hrem' : (i == msg.length - fullBlocks * 136) = true := beq_iff_eq.mpr hrem
        simp only [hrem', ↓reduceIte]
        rw [tsBitXor32_ok (by have := b0.isLt; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok]
        have hxor : b0.toNat ^^^ 31 = (b0 ^^^ 0x1f).toNat := rfl
        rw [hxor]
        simpa only [hrem, ↓reduceIte] using hstep3 (b0 ^^^ 0x1f)
      · have hb : (i == msg.length - fullBlocks * 136) = false := beq_false_of_ne hrem
        simp only [hb, Bool.false_eq_true, ↓reduceIte, pure_eq_ok, bind_ok]
        simpa only [hrem, ↓reduceIte, pure_eq_ok] using hstep3 b0
    by_cases hlt : i < rem
    · have hlt' : i < msg.length - fullBlocks * 136 := hlt
      have hidx : msg.length / 136 * 136 + i < msg.length := by
        change fullBlocks * 136 + i < msg.length; omega
      simp only [hlt', ↓reduceIte]
      rw [bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsBytesGet_ok hidx, bind_ok]
      have hg : msg[msg.length / 136 * 136 + i]'hidx = msg[fullBlocks * 136 + i]! :=
        (getElem!_pos msg (fullBlocks * 136 + i) hidx).symm
      rw [hg]
      have htb : tailByte i = (let wDom := if i = rem then msg[fullBlocks * 136 + i]! ^^^ 0x1f else msg[fullBlocks * 136 + i]!; if i = 135 then wDom ^^^ 0x80 else wDom) := by
        simp [tailByte, hlt]
      rw [htb]
      exact hstep2 msg[fullBlocks * 136 + i]!
    · have hlt' : ¬(i < msg.length - fullBlocks * 136) := hlt
      simp only [hlt', ↓reduceIte, pure_eq_ok, bind_ok]
      have htb : tailByte i = (let wDom := if i = rem then (0 : Byte) ^^^ 0x1f else 0; if i = 135 then wDom ^^^ 0x80 else wDom) := by
        simp [tailByte, hlt]
      rw [htb]
      exact hstep2 0)]
  rw [show (List.range 136).map (fun i => (tailByte i).toNat) = tailBytes.map BitVec.toNat by
        simp [tailBytes, List.map_map, Function.comp]]
  rw [bind_ok, tsBytesFromNums_map_toNat, bind_ok,
      keccakAbsorbBlock_correct (feedK fullBlocks) (hfeedK_sz fullBlocks) tailBytes htail_len, bind_ok]
  -- Show Keccak.permute (absorbLanes (feedK fullBlocks) tailBytes) = Keccak.finalize (msg.foldl Keccak.feed Keccak.initial)
  have hfin_eq : Keccak.permute (absorbLanes (feedK fullBlocks) tailBytes) =
      Keccak.finalize (msg.foldl Keccak.feed Keccak.initial) := by
    have hmsg_split : msg = msg.take (fullBlocks * 136) ++ msg.drop (fullBlocks * 136) := (List.take_append_drop _ _).symm
    have hdrop_len : (msg.drop (fullBlocks * 136)).length = rem := by simp [rem]
    rw [hmsg_split, List.foldl_append, hfeedK_spec fullBlocks (Nat.le_refl _),
        feed_prefix_lt136 (feedK fullBlocks) (msg.drop (fullBlocks * 136)) (by omega), hdrop_len]
    unfold Keccak.finalize; apply congrArg Keccak.permute
    rw [← foldl_xorByte_eq_absorbLanes (feedK fullBlocks) (hfeedK_sz fullBlocks) tailBytes htail_len]
    -- Split range 136 at rem, then handle rem..135
    have h136_split : List.range 136 = List.range rem ++ (List.range (136 - rem)).map (· + rem) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        by_cases hlt : i < rem
        · simp [List.getElem_append_left, hlt]
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [h136_split, List.foldl_append]
    -- First part: pos < rem
    have hpart1 : (List.range rem).foldl (fun s pos => Keccak.xorByte s pos tailBytes[pos]!) (feedK fullBlocks) =
        (List.range rem).foldl (fun s pos => Keccak.xorByte s pos (msg.drop (fullBlocks * 136))[pos]!) (feedK fullBlocks) := by
      have h : ∀ k ≤ rem, (List.range k).foldl (fun s pos => Keccak.xorByte s pos tailBytes[pos]!) (feedK fullBlocks) =
          (List.range k).foldl (fun s pos => Keccak.xorByte s pos (msg.drop (fullBlocks * 136))[pos]!) (feedK fullBlocks) := by
        intro k hk; induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
          rw [getElem!_pos tailBytes k (by omega), getElem!_pos (msg.drop (fullBlocks * 136)) k (by omega)]
          simp only [tailBytes, List.getElem_map, List.getElem_range, List.getElem_drop, tailByte,
                     show k < rem by omega, show k ≠ rem by omega, show k ≠ 135 by omega, ↓reduceIte,
                     getElem!_pos msg (fullBlocks * 136 + k) (by omega)]
      exact h rem (Nat.le_refl _)
    rw [hpart1]
    generalize hs0 : (List.range rem).foldl (fun s pos => Keccak.xorByte s pos (msg.drop (fullBlocks * 136))[pos]!) (feedK fullBlocks) = s0
    have hs0_sz : s0.size = 25 := by
      rw [← hs0]
      have h : ∀ k, ((List.range k).foldl (fun s pos => Keccak.xorByte s pos (msg.drop (fullBlocks * 136))[pos]!) (feedK fullBlocks)).size = 25 := by
        intro k; induction k with
        | zero => simp only [List.range_zero, List.foldl_nil]; exact hfeedK_sz fullBlocks
        | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, xorByte_size]; exact ih
      exact h rem
    have htb_get : ∀ p < 136, tailBytes[p]! = tailByte p := by
      intro p hp
      rw [getElem!_pos tailBytes p (by omega)]
      simp [tailBytes]
    -- Second part: pos in rem..135
    by_cases h135 : rem = 135
    · rw [h135]
      have h1 : (List.range (136 - 135)).map (· + 135) = [135] := rfl
      rw [h1, List.foldl_cons, List.foldl_nil, htb_get 135 (by decide)]
      simp only [tailByte, h135, show ¬(135 < 135) by omega, ↓reduceIte]
      exact (xorByte_combine s0 hs0_sz 135 (by decide) 0x1f 0x80).symm
    · have hrem_lt135 : rem < 135 := by omega
      have hsplit2 : (List.range (136 - rem)).map (· + rem) =
          [rem] ++ ((List.range (135 - rem - 1)).map (· + (rem + 1))) ++ [135] := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          simp only [List.length_map, List.length_range] at hi1
          simp only [List.getElem_map, List.getElem_range]
          by_cases h0 : i = 0
          · subst h0; simp
          · by_cases hlast : i = 135 - rem
            · subst hlast
              rw [List.getElem_append_right (by simp; omega)]
              simp; omega
            · rw [List.getElem_append_left (by simp; omega)]
              rw [List.getElem_append_right (by simp; omega)]
              simp; omega
      rw [hsplit2, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil]
      have ht_rem : tailBytes[rem]! = 0x1f := by
        rw [htb_get rem (by omega)]; simp [tailByte, h135]
      have ht_135 : tailBytes[135]! = 0x80 := by
        rw [htb_get 135 (by decide)]; simp [tailByte, show ¬(135 < rem) by omega, show (135 : Nat) ≠ rem by omega]
      rw [ht_rem, ht_135]
      have hmid_zero : ∀ k ≤ 135 - rem - 1,
          ((List.range k).map (· + (rem + 1))).foldl (fun s pos => Keccak.xorByte s pos tailBytes[pos]!) (Keccak.xorByte s0 rem 0x1f) =
            Keccak.xorByte s0 rem 0x1f := by
        intro k hk; induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
              List.foldl_cons, List.foldl_nil, ih (by omega)]
          have hpos_lt : k + (rem + 1) < 135 := by omega
          have ht0 : tailBytes[k + (rem + 1)]! = 0 := by
            rw [htb_get _ (by omega)]
            simp [tailByte, show ¬(k + (rem + 1) < rem) by omega,
                  show k + (rem + 1) ≠ rem by omega, show k + (rem + 1) ≠ 135 by omega]
          rw [ht0, xorByte_zero _ (by rw [xorByte_size]; exact hs0_sz) _ (by omega)]
      rw [hmid_zero _ (Nat.le_refl _)]
  -- Step 4: squeeze outLen bytes
  let finSt := Keccak.finalize (msg.foldl Keccak.feed Keccak.initial)
  have hfin_sz : finSt.size = 25 := by
    dsimp only [finSt]; rw [← hfin_eq]; exact permute_size _ (absorbLanes_size _ _)
  rw [hfin_eq]
  let sqSpec (st : Keccak.State × Nat × Bytes) (_ : Nat) : Keccak.State × Nat × Bytes :=
    let (cur, p, out) := st
    let (blk, atP) := if p = 136 then (Keccak.permute cur, 0) else (cur, p)
    (blk, atP + 1, out ++ [Keccak.extractByte blk atP])
  let sqK (k : Nat) := (List.range k).foldl sqSpec (finSt, 0, [])
  have hsqK_inv : ∀ k, (sqK k).1.size = 25 ∧ (sqK k).2.1 ≤ 136 := by
    intro k; induction k with
    | zero => exact ⟨by simpa [sqK] using hfin_sz, by simp [sqK]⟩
    | succ k ih =>
      have hnext : sqK (k + 1) = sqSpec (sqK k) k := by simp [sqK, List.range_succ, List.foldl_append]
      rw [hnext]
      generalize sqK k = prev at ih ⊢
      rcases prev with ⟨cur, p, out⟩; dsimp only at ih; dsimp only [sqSpec]
      split
      · exact ⟨permute_size cur ih.1, by simp⟩
      · exact ⟨ih.1, by simp; omega⟩
  let toTsSq (st : Keccak.State × Nat × Bytes) :=
    (stateHi st.1, stateLo st.1, st.2.1, st.2.2.map BitVec.toNat)
  let pSq (_ : List Nat × List Nat × Nat × List Nat) (i : Nat) := toTsSq (sqK (i + 1))
  have hsq_fold : ∀ k, (List.range k).foldl pSq (toTsSq (finSt, 0, [])) = toTsSq (sqK k) := by
    intro k; cases k with
    | zero => rfl
    | succ k => simp [List.range_succ, List.foldl_append, pSq]
  dsimp only
  rw [tsForRange_eq_foldl _ pSq outLen (stateHi finSt, stateLo finSt, 0, []) (by unfold MAX_SAFE_INT; omega) (by
    intro i s hi hs
    change s = (List.range i).foldl pSq (toTsSq (finSt, 0, [])) at hs
    rw [hsq_fold i] at hs
    generalize hprev : sqK i = prev at hs
    have hinv := hsqK_inv i; rw [hprev] at hinv
    rcases prev with ⟨cur, p, out⟩; subst hs; dsimp only [toTsSq]
    have hstep_blk : ∀ (blk : Keccak.State) (atP : Nat), blk.size = 25 → atP < 136 →
        (do
          let __div22 ← tsDivFloor atP 8
          let __t23 ← tsMod atP 8
          if __t23 < 4 then do
            let __ite26 ← tsArrGet (stateLo blk) __div22
            let __t27 ← tsMod __t23 4
            let __t28 ← tsMul __t27 8
            let __t29 ← tsUshr32 __ite26 __t28
            let __t30 ← tsBitAnd32 __t29 255
            let __t31 ← tsAdd atP 1
            pure (stateHi blk, stateLo blk, __t31, out.map BitVec.toNat ++ [__t30])
          else do
            let __ite26 ← tsArrGet (stateHi blk) __div22
            let __t27 ← tsMod __t23 4
            let __t28 ← tsMul __t27 8
            let __t29 ← tsUshr32 __ite26 __t28
            let __t30 ← tsBitAnd32 __t29 255
            let __t31 ← tsAdd atP 1
            pure (stateHi blk, stateLo blk, __t31, out.map BitVec.toNat ++ [__t30])) =
        .ok (stateHi blk, stateLo blk, atP + 1, (out ++ [Keccak.extractByte blk atP]).map BitVec.toNat) := by
      intro blk atP hblk_sz hatP_lt
      have hbi_lt : atP % 8 < 8 := Nat.mod_lt atP (by decide)
      have hext := extractByte_eq_pair blk[atP / 8]! (atP % 8) hbi_lt
      rw [tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
          tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok]
      by_cases h4 : atP % 8 < 4
      · simp only [h4, ↓reduceIte] at hext ⊢
        have hlo_lt : (lo32 blk[atP / 8]!).toNat < U32_LIMIT := (lo32 _).isLt
        have hshr_lt : (lo32 blk[atP / 8]!).toNat >>> ((atP % 8) % 4 * 8) < U32_LIMIT := by
          rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self (lo32 blk[atP / 8]!).toNat (2 ^ ((atP % 8) % 4 * 8)); omega
        rw [tsArrGet_stateLo blk (atP / 8) (by omega), bind_ok,
            tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
            tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsUshr32_ok hlo_lt (by omega), bind_ok,
            tsBitAnd32_ok hshr_lt (by unfold U32_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, pure_eq_ok]
        simp only [List.map_append, List.map_cons, List.map_nil, Keccak.extractByte, ← hext]
      · simp only [h4, ↓reduceIte] at hext ⊢
        have hhi_lt : (hi32 blk[atP / 8]!).toNat < U32_LIMIT := (hi32 _).isLt
        have hshr_lt : (hi32 blk[atP / 8]!).toNat >>> ((atP % 8) % 4 * 8) < U32_LIMIT := by
          rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self (hi32 blk[atP / 8]!).toNat (2 ^ ((atP % 8) % 4 * 8)); omega
        rw [tsArrGet_stateHi blk (atP / 8) (by omega), bind_ok,
            tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
            tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsUshr32_ok hhi_lt (by omega), bind_ok,
            tsBitAnd32_ok hshr_lt (by unfold U32_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, pure_eq_ok]
        simp only [List.map_append, List.map_cons, List.map_nil, Keccak.extractByte, ← hext]
    by_cases h136 : p = 136
    · subst h136; simp only [beq_self_eq_true, ↓reduceIte]
      rw [keccakPermute_correct cur hinv.1, bind_ok, pure_eq_ok, bind_ok]
      dsimp only
      rw [hstep_blk (Keccak.permute cur) 0 (permute_size cur hinv.1) (by decide)]
      simp only [pSq, sqK, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hprev, sqSpec, ↓reduceIte, toTsSq]
    · have hb : (p == 136) = false := beq_false_of_ne h136
      simp only [hb, Bool.false_eq_true, ↓reduceIte]; rw [pure_eq_ok, bind_ok]; dsimp only at hinv
      rw [hstep_blk cur p hinv.1 (by omega)]
      simp only [pSq, sqK, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hprev, sqSpec, h136, ↓reduceIte, toTsSq])]
  change (do let __x ← Except.ok ((List.range outLen).foldl pSq (toTsSq (finSt, 0, []))); tsBytesFromNums __x.2.2.snd) = _
  rw [hsq_fold outLen, bind_ok]
  rw [tsBytesFromNums_map_toNat]
  exact congrArg Except.ok (squeeze_append finSt 0 outLen)

end Proofs.PrimShake256
