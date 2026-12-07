import Spec.Shake256
import CoreTS.Semantics
import Generated.Primitives
import Proofs.PrimSha256
import Proofs.Limb16

/-!
# Verification of 16-Bit Limb Pure-TS Keccak-f[1600] and SHAKE256

Proves `Generated.Primitives.{keccakRound, keccakPermute, keccakAbsorbBlock, shake256Core}`
equal `Spec.Keccak` / `Spec.shake256` with zero `sorry` and only standard Lean axioms.
-/

namespace Proofs.PrimShake256

open CoreTS hiding Bytes tsAdd_ok tsSub_ok tsMul_ok tsDivFloor_ok tsMod_ok tsUshr32_ok tsShl32_ok tsBitAnd32_ok tsBitXor32_ok tsBytesLen_ok tsBytesGet_ok tsArrGet_ok tsBigOfNum_ok tsNumOfBig_ok
open Spec Generated.Primitives Proofs.PrimSha256 Proofs.Limb16

private def stateL (a : Keccak.State) (k : Nat) : List Nat := a.toList.map (fun w => w64L w k)

private theorem KECCAK_ROT_Q_eq : KECCAK_ROT_Q = Keccak.rotations.toList.map (· >>> 4) := rfl
private theorem KECCAK_ROT_S_eq : KECCAK_ROT_S = Keccak.rotations.toList.map (· &&& 15) := rfl
private theorem KECCAK_ROT_RS_eq : KECCAK_ROT_RS = Keccak.rotations.toList.map (fun r => 16 - (r &&& 15)) := rfl
private theorem KECCAK_ROT_MASK_eq : KECCAK_ROT_MASK = Keccak.rotations.toList.map (fun r => 2 ^ (16 - (r &&& 15)) - 1) := rfl
private theorem KECCAK_RC_3_eq : KECCAK_RC_3 = Keccak.rc.toList.map w64L3 := rfl
private theorem KECCAK_RC_2_eq : KECCAK_RC_2 = Keccak.rc.toList.map w64L2 := rfl
private theorem KECCAK_RC_1_eq : KECCAK_RC_1 = Keccak.rc.toList.map w64L1 := rfl
private theorem KECCAK_RC_0_eq : KECCAK_RC_0 = Keccak.rc.toList.map w64L0 := rfl

private theorem tsArrGet_stateL (a : Keccak.State) (k i : Nat) (hi : i < a.size) :
    tsArrGet (stateL a k) i = .ok (w64L a[i]! k) := by
  rw [tsArrGet_ok (by simp [stateL, hi])]
  simp only [stateL, List.getElem_map, Array.getElem_toList, getElem!_pos a i hi]

private theorem tsArrGet_rotQ (i : Nat) (hi : i < 25) :
    tsArrGet KECCAK_ROT_Q i = .ok (Keccak.rotations[i]! >>> 4) := by
  rw [KECCAK_ROT_Q_eq, tsArrGet_ok (by simp [Keccak.rotations]; omega)]
  simp only [List.getElem_map, Array.getElem_toList, getElem!_pos Keccak.rotations i (by simp [Keccak.rotations]; omega)]

private theorem tsArrGet_rotS (i : Nat) (hi : i < 25) :
    tsArrGet KECCAK_ROT_S i = .ok (Keccak.rotations[i]! &&& 15) := by
  rw [KECCAK_ROT_S_eq, tsArrGet_ok (by simp [Keccak.rotations]; omega)]
  simp only [List.getElem_map, Array.getElem_toList, getElem!_pos Keccak.rotations i (by simp [Keccak.rotations]; omega)]

private theorem tsArrGet_rotRS (i : Nat) (hi : i < 25) :
    tsArrGet KECCAK_ROT_RS i = .ok (16 - (Keccak.rotations[i]! &&& 15)) := by
  rw [KECCAK_ROT_RS_eq, tsArrGet_ok (by simp [Keccak.rotations]; omega)]
  simp only [List.getElem_map, Array.getElem_toList, getElem!_pos Keccak.rotations i (by simp [Keccak.rotations]; omega)]

private theorem tsArrGet_rotMask (i : Nat) (hi : i < 25) :
    tsArrGet KECCAK_ROT_MASK i = .ok (2 ^ (16 - (Keccak.rotations[i]! &&& 15)) - 1) := by
  rw [KECCAK_ROT_MASK_eq, tsArrGet_ok (by simp [Keccak.rotations]; omega)]
  simp only [List.getElem_map, Array.getElem_toList, getElem!_pos Keccak.rotations i (by simp [Keccak.rotations]; omega)]

private theorem tsArrGet_rcL (k r : Nat) (hr : r < 24) :
    tsArrGet (Keccak.rc.toList.map (fun w => w64L w k)) r = .ok (w64L Keccak.rc[r]! k) := by
  rw [tsArrGet_ok (by simp [Keccak.rc]; omega)]
  simp only [List.getElem_map, Array.getElem_toList, getElem!_pos Keccak.rc r (by simp [Keccak.rc]; omega)]

private theorem rot_lt64 : ∀ i < 25, Keccak.rotations[i]! < 64 := by decide

private theorem list_ofFn_eq_range_map {α : Type} (n : Nat) (f : Nat → α) :
    (Array.ofFn (n := n) (fun i => f i.val)).toList = (List.range n).map f := by
  apply List.ext_getElem
  · simp
  · intro i hi _; simp

private theorem rot_decomp (rot : Nat) (hrot : rot < 64) :
    rot = 16 * (rot >>> 4) + (rot &&& 15) ∧ (rot >>> 4) < 4 ∧ (rot &&& 15) < 16 := by
  have h1 : rot >>> 4 = rot / 16 := by rw [Nat.shiftRight_eq_div_pow]
  have h2 : rot &&& 15 = rot % 16 := by simpa using Nat.and_two_pow_sub_one_eq_mod rot 4
  omega

private theorem ts_rotl_piece {a b s : Nat} (ha : a < 65536) (hb : b < 65536) (hs : s < 16) :
    (do let t1 ← tsBitAnd32 a (2 ^ (16 - s) - 1)
        let t2 ← tsShl32 t1 s
        let t3 ← tsUshr32 b (16 - s)
        tsBitOr32 t2 t3) =
      .ok (((a &&& (2 ^ (16 - s) - 1)) <<< s) ||| (b >>> (16 - s))) := by
  have hsh : (a &&& (2 ^ (16 - s) - 1)) <<< s < 65536 := nat_masked_shl_lt16 (by omega)
  rw [tsBitAnd_mask_ok a (16 - s) ha (by omega), bind_ok,
      tsShl_mask_ok a (16 - s) s (by omega), bind_ok,
      tsUshr32_ok (lt16_u32 hb) (by omega), bind_ok,
      tsBitOr32_ok (lt16_i32 hsh) (lt16_i32 (nat_shr_lt16 hb))]

private theorem ts_xor5_bind {α} {x0 x1 x2 x3 x4 : Nat} {k : Nat → TSM α}
    (h0 : x0 < 65536) (h1 : x1 < 65536) (h2 : x2 < 65536) (h3 : x3 < 65536) (h4 : x4 < 65536) :
    (do let t1 ← tsBitXor32 x0 x1; let t2 ← tsBitXor32 t1 x2; let t3 ← tsBitXor32 t2 x3
        let t4 ← tsBitXor32 t3 x4; k t4) =
      k ((((x0 ^^^ x1) ^^^ x2) ^^^ x3) ^^^ x4) := by
  have h01 := nat_xor_lt16 h0 h1
  have h012 := nat_xor_lt16 h01 h2
  have h0123 := nat_xor_lt16 h012 h3
  rw [tsBitXor32_ok (lt16_u32 h0) (lt16_u32 h1), bind_ok,
      tsBitXor32_ok (lt16_u32 h01) (lt16_u32 h2), bind_ok,
      tsBitXor32_ok (lt16_u32 h012) (lt16_u32 h3), bind_ok,
      tsBitXor32_ok (lt16_u32 h0123) (lt16_u32 h4), bind_ok]

private theorem tsForRange_inv {α : Type} (n : Nat) (hn : n ≤ MAX_SAFE_INT)
    (init : α) (f : α → Nat → TSM α) (spec : Nat → α)
    (h0 : spec 0 = init)
    (hstep : ∀ k < n, f (spec k) k = .ok (spec (k + 1))) :
    tsForRange n init f = .ok (spec n) := by
  have h : ∀ k ≤ n, tsForRange k init f = .ok (spec k) := by
    intro k hk; induction k with
    | zero => simp [tsForRange, tsForRangeGo, h0]
    | succ k ih => rw [tsForRange_succ _ _ k (by omega), ih (by omega), bind_ok]; exact hstep k (by omega)
  exact h n (Nat.le_refl n)

theorem keccakRound_correct (a : Keccak.State) (ha : a.size = 25) (r : Nat) (hr : r < 24) :
    keccakRound (stateL a 3) (stateL a 2) (stateL a 1) (stateL a 0) r =
      .ok { l3 := stateL (Keccak.round a Keccak.rc[r]!) 3,
            l2 := stateL (Keccak.round a Keccak.rc[r]!) 2,
            l1 := stateL (Keccak.round a Keccak.rc[r]!) 1,
            l0 := stateL (Keccak.round a Keccak.rc[r]!) 0 } := by
  unfold keccakRound; dsimp only
  let cArr : Array Keccak.Lane := Array.ofFn (n := 5) fun x => Keccak.parity a x.val
  let dArr : Array Keccak.Lane := Array.ofFn (n := 5) fun x =>
    cArr[(x.val + 4) % 5]! ^^^ (cArr[(x.val + 1) % 5]!).rotateLeft 1
  let bArr : Array Keccak.Lane := Array.ofFn (n := 25) fun i =>
    let x := i.val % 5; let y := i.val / 5
    let src := ((x + 3 * y) % 5) + 5 * x
    (a[src]! ^^^ dArr[src % 5]!).rotateLeft Keccak.rotations[src]!
  let nArr : Array Keccak.Lane := Array.ofFn (n := 25) fun i =>
    let row := (i.val / 5) * 5
    let v := bArr[i.val]! ^^^ (~~~bArr[row + (i.val + 1) % 5]! &&& bArr[row + (i.val + 2) % 5]!)
    if i.val = 0 then v ^^^ Keccak.rc[r]! else v
  have hround_eq : Keccak.round a Keccak.rc[r]! = nArr := by
    have hc_eq : ∀ x < 5, cArr[x]! = Keccak.parity a x := fun x hx => by
      simp [cArr, hx, Keccak.parity]
    have hd_eq : ∀ x < 5, dArr[x]! = Keccak.delta a x := fun x hx => by
      simp [dArr, hx, Keccak.delta, hc_eq _ (Nat.mod_lt _ (by decide))]
    have hb_arr : (Array.ofFn (n := 25) fun i => Keccak.rhoPi a i.val) = bArr := by
      apply Array.ext
      · simp [bArr]
      · intro i hi _
        simp [bArr, Keccak.rhoPi, Keccak.theta, hd_eq _ (Nat.mod_lt _ (by decide))]
    unfold Keccak.round
    simp only [Id.run, pure, hb_arr, nArr, Keccak.chi]
  -- Loop 1: C
  rw [tsForRange_inv 5 (by unfold MAX_SAFE_INT; omega) ([], [], [], []) _
    (fun k => ((List.range k).map (fun x => w64L (Keccak.parity a x) 3),
               (List.range k).map (fun x => w64L (Keccak.parity a x) 2),
               (List.range k).map (fun x => w64L (Keccak.parity a x) 1),
               (List.range k).map (fun x => w64L (Keccak.parity a x) 0))) rfl]
  rotate_left
  · intro k hk; dsimp only
    have hcol : ∀ (m : Nat) {α} (cont : Nat → TSM α),
        (do let e0 ← tsArrGet (stateL a m) k
            let t1 ← tsAdd k 5; let e1 ← tsArrGet (stateL a m) t1; let x1 ← tsBitXor32 e0 e1
            let t2 ← tsAdd k 10; let e2 ← tsArrGet (stateL a m) t2; let x2 ← tsBitXor32 x1 e2
            let t3 ← tsAdd k 15; let e3 ← tsArrGet (stateL a m) t3; let x3 ← tsBitXor32 x2 e3
            let t4 ← tsAdd k 20; let e4 ← tsArrGet (stateL a m) t4; let x4 ← tsBitXor32 x3 e4
            cont x4) = cont (w64L (Keccak.parity a k) m) := by
      intro m α cont
      rw [tsArrGet_stateL a m k (by omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_stateL a m (k + 5) (by omega), bind_ok,
          tsBitXor32_ok (lt16_u32 (w64L_lt _ m)) (lt16_u32 (w64L_lt _ m)), bind_ok, w64_xor_limb,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_stateL a m (k + 10) (by omega), bind_ok,
          tsBitXor32_ok (lt16_u32 (w64L_lt _ m)) (lt16_u32 (w64L_lt _ m)), bind_ok, w64_xor_limb,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_stateL a m (k + 15) (by omega), bind_ok,
          tsBitXor32_ok (lt16_u32 (w64L_lt _ m)) (lt16_u32 (w64L_lt _ m)), bind_ok, w64_xor_limb,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_stateL a m (k + 20) (by omega), bind_ok,
          tsBitXor32_ok (lt16_u32 (w64L_lt _ m)) (lt16_u32 (w64L_lt _ m)), bind_ok, w64_xor_limb]
      rfl
    rw [hcol 3, hcol 2, hcol 1, hcol 0]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, pure_eq_ok]
  rw [bind_ok]; dsimp only
  have hC_state : ∀ j, (List.range 5).map (fun x => w64L (Keccak.parity a x) j) = stateL cArr j := by
    intro j; rw [stateL, list_ofFn_eq_range_map 5 (fun x => Keccak.parity a x), List.map_map]; rfl
  rw [hC_state 3, hC_state 2, hC_state 1, hC_state 0]
  -- Loop 2: D
  rw [tsForRange_inv 5 (by unfold MAX_SAFE_INT; omega) ([], [], [], []) _
    (fun k => ((List.range k).map (fun x => w64L (cArr[(x + 4) % 5]! ^^^ (cArr[(x + 1) % 5]!).rotateLeft 1) 3),
               (List.range k).map (fun x => w64L (cArr[(x + 4) % 5]! ^^^ (cArr[(x + 1) % 5]!).rotateLeft 1) 2),
               (List.range k).map (fun x => w64L (cArr[(x + 4) % 5]! ^^^ (cArr[(x + 1) % 5]!).rotateLeft 1) 1),
               (List.range k).map (fun x => w64L (cArr[(x + 4) % 5]! ^^^ (cArr[(x + 1) % 5]!).rotateLeft 1) 0))) rfl]
  rotate_left
  · intro k hk; dsimp only
    have hsz : cArr.size = 5 := by simp [cArr]
    have hx4 : (k + 4) % 5 < 5 := Nat.mod_lt _ (by decide)
    have hx1 : (k + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
    rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok]
    have hD_limb : ∀ (m : Nat) (hm : m < 4) {α} (cont : Nat → TSM α),
        (do let e0 ← tsArrGet (stateL cArr m) ((k + 4) % 5)
            let e1 ← tsArrGet (stateL cArr m) ((k + 1) % 5)
            let t1 ← tsBitAnd32 e1 32767; let t2 ← tsShl32 t1 1
            let e2 ← tsArrGet (stateL cArr ((m + 3) % 4)) ((k + 1) % 5)
            let t3 ← tsUshr32 e2 15; let t4 ← tsBitOr32 t2 t3; let t5 ← tsBitXor32 e0 t4
            cont t5) = cont (w64L (cArr[(k + 4) % 5]! ^^^ (cArr[(k + 1) % 5]!).rotateLeft 1) m) := by
      intro m hm α cont
      have hrl := w64_rotl_limb cArr[(k + 1) % 5]! 0 1 m (by decide) (by decide) hm
      simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero] at hrl
      have h1 : (w64L cArr[(k + 1) % 5]! m &&& (2 ^ (16 - 1) - 1)) <<< 1 < 65536 := nat_masked_shl_lt16 (by decide)
      rw [tsArrGet_stateL cArr m _ (by omega), bind_ok,
          tsArrGet_stateL cArr m _ (by omega), bind_ok,
          tsBitAnd_mask_ok _ 15 (w64L_lt _ m) (by decide), bind_ok,
          tsShl_mask_ok _ 15 1 (by decide), bind_ok,
          tsArrGet_stateL cArr ((m + 3) % 4) _ (by omega), bind_ok,
          tsUshr32_ok (lt16_u32 (w64L_lt _ _)) (by decide), bind_ok,
          tsBitOr32_ok (lt16_i32 h1) (lt16_i32 (nat_shr_lt16 (w64L_lt _ _))), bind_ok,
          show ((w64L cArr[(k + 1) % 5]! m &&& (2 ^ 15 - 1)) <<< 1) ||| (w64L cArr[(k + 1) % 5]! ((m + 3) % 4) >>> 15) =
               w64L (cArr[(k + 1) % 5]!.rotateLeft 1) m from by simpa [show m + 4 - 1 = m + 3 by omega, Nat.mod_eq_of_lt hm] using hrl,
          tsBitXor32_ok (lt16_u32 (w64L_lt _ m)) (lt16_u32 (w64L_lt _ m)), bind_ok, w64_xor_limb]
    rw [hD_limb 3 (by decide), hD_limb 2 (by decide), hD_limb 1 (by decide), hD_limb 0 (by decide)]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, pure_eq_ok]
  rw [bind_ok]; dsimp only
  have hD_state : ∀ j, (List.range 5).map (fun x => w64L (cArr[(x + 4) % 5]! ^^^ (cArr[(x + 1) % 5]!).rotateLeft 1) j) = stateL dArr j := by
    intro j; rw [stateL, list_ofFn_eq_range_map 5 (fun x => cArr[(x + 4) % 5]! ^^^ (cArr[(x + 1) % 5]!).rotateLeft 1), List.map_map]; rfl
  rw [hD_state 3, hD_state 2, hD_state 1, hD_state 0]
  -- Loop 3: Rho + Pi
  let bElem (i : Nat) : Keccak.Lane :=
    let x := i % 5; let y := i / 5
    let src := ((x + 3 * y) % 5) + 5 * x
    (a[src]! ^^^ dArr[src % 5]!).rotateLeft Keccak.rotations[src]!
  rw [tsForRange_inv 25 (by unfold MAX_SAFE_INT; omega) ([], [], [], []) _
    (fun k => ((List.range k).map (fun i => w64L (bElem i) 3),
               (List.range k).map (fun i => w64L (bElem i) 2),
               (List.range k).map (fun i => w64L (bElem i) 1),
               (List.range k).map (fun i => w64L (bElem i) 0))) rfl]
  rotate_left
  · intro k hk; dsimp only
    have hsrc : ((k % 5 + 3 * (k / 5)) % 5 + 5 * (k % 5)) < 25 := by omega
    have hcol : ((k % 5 + 3 * (k / 5)) % 5 + 5 * (k % 5)) % 5 < 5 := Nat.mod_lt _ (by decide)
    have hdsz : dArr.size = 5 := by simp [dArr]
    rw [tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
        tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
        tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
        tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
        tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
        tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok]
    generalize hsrc_eq : ((k % 5 + 3 * (k / 5)) % 5 + 5 * (k % 5)) = src
    rw [hsrc_eq] at hsrc hcol
    rw [tsArrGet_stateL a 3 src (by omega), bind_ok, tsArrGet_stateL dArr 3 (src % 5) (by omega), bind_ok,
        tsBitXor32_ok (lt16_u32 (w64L_lt _ 3)) (lt16_u32 (w64L_lt _ 3)), bind_ok, w64_xor_limb,
        tsArrGet_stateL a 2 src (by omega), bind_ok, tsArrGet_stateL dArr 2 (src % 5) (by omega), bind_ok,
        tsBitXor32_ok (lt16_u32 (w64L_lt _ 2)) (lt16_u32 (w64L_lt _ 2)), bind_ok, w64_xor_limb,
        tsArrGet_stateL a 1 src (by omega), bind_ok, tsArrGet_stateL dArr 1 (src % 5) (by omega), bind_ok,
        tsBitXor32_ok (lt16_u32 (w64L_lt _ 1)) (lt16_u32 (w64L_lt _ 1)), bind_ok, w64_xor_limb,
        tsArrGet_stateL a 0 src (by omega), bind_ok, tsArrGet_stateL dArr 0 (src % 5) (by omega), bind_ok,
        tsBitXor32_ok (lt16_u32 (w64L_lt _ 0)) (lt16_u32 (w64L_lt _ 0)), bind_ok, w64_xor_limb]
    rw [tsArrGet_rotQ src hsrc, bind_ok, tsArrGet_rotS src hsrc, bind_ok,
        tsArrGet_rotRS src hsrc, bind_ok, tsArrGet_rotMask src hsrc, bind_ok]
    have ⟨hrot_eq, hq_lt, hs_lt⟩ := rot_decomp Keccak.rotations[src]! (rot_lt64 src hsrc)
    let t := a[src]! ^^^ dArr[src % 5]!
    have hb_eq : bElem k = t.rotateLeft (16 * (Keccak.rotations[src]! >>> 4) + (Keccak.rotations[src]! &&& 15)) := by
      dsimp only [bElem, t]; rw [hsrc_eq, ← hrot_eq]
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.map_append, List.map_cons, List.map_nil,
        List.map_append, List.map_cons, List.map_nil,
        List.map_append, List.map_cons, List.map_nil, hb_eq]
    generalize hq_eq : (Keccak.rotations[src]! >>> 4) = q at hq_lt ⊢
    generalize hs_eq : (Keccak.rotations[src]! &&& 15) = s at hs_lt ⊢
    have hpiece : ∀ (u v : Nat) (hu : u < 65536) (hv : v < 65536) {α} (cont : Nat → TSM α),
        (do let t1 ← tsBitAnd32 u (2 ^ (16 - s) - 1); let t2 ← tsShl32 t1 s; let t3 ← tsUshr32 v (16 - s)
            let t4 ← tsBitOr32 t2 t3; cont t4) =
        cont (((u &&& (2 ^ (16 - s) - 1)) <<< s) ||| (v >>> (16 - s))) := by
      intro u v hu hv α cont
      have hsh : (u &&& (2 ^ (16 - s) - 1)) <<< s < 65536 := nat_masked_shl_lt16 (by omega)
      rw [tsBitAnd_mask_ok u (16 - s) hu (by omega), bind_ok,
          tsShl_mask_ok u (16 - s) s (by omega), bind_ok,
          tsUshr32_ok (lt16_u32 hv) (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 hsh) (lt16_i32 (nat_shr_lt16 hv)), bind_ok]
    have hqcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hqcases with rfl | rfl | rfl | rfl
    · simp only [beq_iff_eq, show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide, ↓reduceIte, pure_eq_ok, bind_ok]
      rw [hpiece _ _ (w64L_lt t 3) (w64L_lt t 2), hpiece _ _ (w64L_lt t 2) (w64L_lt t 1),
          hpiece _ _ (w64L_lt t 1) (w64L_lt t 0), hpiece _ _ (w64L_lt t 0) (w64L_lt t 3),
          w64_rotl_limb t 0 s 3 (by decide) hs_lt (by decide), w64_rotl_limb t 0 s 2 (by decide) hs_lt (by decide),
          w64_rotl_limb t 0 s 1 (by decide) hs_lt (by decide), w64_rotl_limb t 0 s 0 (by decide) hs_lt (by decide)]
    · simp only [beq_self_eq_true, ↓reduceIte, pure_eq_ok, bind_ok]
      rw [hpiece _ _ (w64L_lt t 2) (w64L_lt t 1), hpiece _ _ (w64L_lt t 1) (w64L_lt t 0),
          hpiece _ _ (w64L_lt t 0) (w64L_lt t 3), hpiece _ _ (w64L_lt t 3) (w64L_lt t 2),
          w64_rotl_limb t 1 s 3 (by decide) hs_lt (by decide), w64_rotl_limb t 1 s 2 (by decide) hs_lt (by decide),
          w64_rotl_limb t 1 s 1 (by decide) hs_lt (by decide), w64_rotl_limb t 1 s 0 (by decide) hs_lt (by decide)]
    · simp only [beq_iff_eq, show (2 : Nat) ≠ 1 by decide, beq_self_eq_true, ↓reduceIte, pure_eq_ok, bind_ok]
      rw [hpiece _ _ (w64L_lt t 1) (w64L_lt t 0), hpiece _ _ (w64L_lt t 0) (w64L_lt t 3),
          hpiece _ _ (w64L_lt t 3) (w64L_lt t 2), hpiece _ _ (w64L_lt t 2) (w64L_lt t 1),
          w64_rotl_limb t 2 s 3 (by decide) hs_lt (by decide), w64_rotl_limb t 2 s 2 (by decide) hs_lt (by decide),
          w64_rotl_limb t 2 s 1 (by decide) hs_lt (by decide), w64_rotl_limb t 2 s 0 (by decide) hs_lt (by decide)]
    · simp only [beq_iff_eq, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, beq_self_eq_true, ↓reduceIte, pure_eq_ok, bind_ok]
      rw [hpiece _ _ (w64L_lt t 0) (w64L_lt t 3), hpiece _ _ (w64L_lt t 3) (w64L_lt t 2),
          hpiece _ _ (w64L_lt t 2) (w64L_lt t 1), hpiece _ _ (w64L_lt t 1) (w64L_lt t 0),
          w64_rotl_limb t 3 s 3 (by decide) hs_lt (by decide), w64_rotl_limb t 3 s 2 (by decide) hs_lt (by decide),
          w64_rotl_limb t 3 s 1 (by decide) hs_lt (by decide), w64_rotl_limb t 3 s 0 (by decide) hs_lt (by decide)]
  rw [bind_ok]
  dsimp only
  have hB_state : ∀ j, (List.range 25).map (fun i => w64L (bElem i) j) = stateL bArr j := by
    intro j; rw [stateL, list_ofFn_eq_range_map 25 bElem, List.map_map]; rfl
  rw [hB_state 3, hB_state 2, hB_state 1, hB_state 0]
  -- Loop 4: Chi + Iota
  let nElem (i : Nat) : Keccak.Lane :=
    let row := (i / 5) * 5
    let v := bArr[i]! ^^^ (~~~bArr[row + (i + 1) % 5]! &&& bArr[row + (i + 2) % 5]!)
    if i = 0 then v ^^^ Keccak.rc[r]! else v
  rw [tsForRange_inv 25 (by unfold MAX_SAFE_INT; omega) ([], [], [], []) _
    (fun k => ((List.range k).map (fun i => w64L (nElem i) 3),
               (List.range k).map (fun i => w64L (nElem i) 2),
               (List.range k).map (fun i => w64L (nElem i) 1),
               (List.range k).map (fun i => w64L (nElem i) 0))) rfl]
  rotate_left
  · intro k hk; dsimp only
    have hbsz : bArr.size = 25 := by simp [bArr]
    have hi1 : (k / 5) * 5 + (k + 1) % 5 < 25 := by omega
    have hi2 : (k / 5) * 5 + (k + 2) % 5 < 25 := by omega
    rw [tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
        tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
    have hchi : ∀ (m : Nat) (hm : m < 4) {α} (cont : Nat → TSM α),
        (do let e0 ← tsArrGet (stateL bArr m) k; let e1 ← tsArrGet (stateL bArr m) ((k / 5) * 5 + (k + 1) % 5)
            let t1 ← tsBitXor32 e1 65535; let e2 ← tsArrGet (stateL bArr m) ((k / 5) * 5 + (k + 2) % 5)
            let t2 ← tsBitAnd32 t1 e2; let t3 ← tsBitXor32 e0 t2; cont t3) =
        cont (w64L (bArr[k]! ^^^ (~~~bArr[(k / 5) * 5 + (k + 1) % 5]! &&& bArr[(k / 5) * 5 + (k + 2) % 5]!)) m) := by
      intro m hm α cont
      rw [tsArrGet_stateL bArr m k (by omega), bind_ok,
          tsArrGet_stateL bArr m _ (by omega), bind_ok,
          tsBitXor32_ok (lt16_u32 (w64L_lt _ m)) (by unfold U32_LIMIT; omega), bind_ok,
          tsArrGet_stateL bArr m _ (by omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 (nat_xor_ffff_lt (w64L_lt _ m))) (lt16_u32 (w64L_lt _ m)), bind_ok,
          tsBitXor32_ok (lt16_u32 (w64L_lt _ m)) (lt16_u32 (nat_and_lt16 (nat_xor_ffff_lt (w64L_lt _ m)))), bind_ok,
          w64_chi_limb _ _ _ m hm]
    rw [hchi 3 (by decide), hchi 2 (by decide), hchi 1 (by decide), hchi 0 (by decide)]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte, KECCAK_RC_3_eq, KECCAK_RC_2_eq, KECCAK_RC_1_eq, KECCAK_RC_0_eq]
      rw [tsArrGet_rcL 3 r hr, bind_ok, tsBitXor32_ok (lt16_u32 (w64L_lt _ 3)) (lt16_u32 (w64L_lt _ 3)), bind_ok, w64_xor_limb,
          tsArrGet_rcL 2 r hr, bind_ok, tsBitXor32_ok (lt16_u32 (w64L_lt _ 2)) (lt16_u32 (w64L_lt _ 2)), bind_ok, w64_xor_limb,
          tsArrGet_rcL 1 r hr, bind_ok, tsBitXor32_ok (lt16_u32 (w64L_lt _ 1)) (lt16_u32 (w64L_lt _ 1)), bind_ok, w64_xor_limb,
          tsArrGet_rcL 0 r hr, bind_ok, tsBitXor32_ok (lt16_u32 (w64L_lt _ 0)) (lt16_u32 (w64L_lt _ 0)), bind_ok, w64_xor_limb]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, nElem, ↓reduceIte, pure_eq_ok, bind_ok]
    · simp only [beq_iff_eq, hk0, ↓reduceIte, pure_eq_ok, bind_ok, List.range_succ, List.map_append, List.map_cons, List.map_nil, nElem]
  rw [bind_ok]
  dsimp only
  have hN_state : ∀ j, (List.range 25).map (fun i => w64L (nElem i) j) = stateL nArr j := by
    intro j; rw [stateL, list_ofFn_eq_range_map 25 nElem, List.map_map]; rfl
  rw [hN_state 3, hN_state 2, hN_state 1, hN_state 0, hround_eq]
  rfl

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
    keccakPermute (stateL a 3) (stateL a 2) (stateL a 1) (stateL a 0) =
      .ok { l3 := stateL (Keccak.permute a) 3, l2 := stateL (Keccak.permute a) 2,
            l1 := stateL (Keccak.permute a) 1, l0 := stateL (Keccak.permute a) 0 } := by
  unfold keccakPermute; dsimp only
  let stK (k : Nat) := (List.range k).foldl (fun s r => Keccak.round s Keccak.rc[r]!) a
  have hstK_sz : ∀ k, (stK k).size = 25 := by
    intro k; induction k with
    | zero => exact ha
    | succ k _ => rw [show stK (k + 1) = Keccak.round (stK k) Keccak.rc[k]! by simp [stK, List.range_succ, List.foldl_append]]; exact round_size _ _
  have hperm_eq : Keccak.permute a = stK 24 := by
    unfold Keccak.permute
    rw [← Array.foldl_toList]
    have hrc_sz : Keccak.rc.size = 24 := rfl
    have hrc : Keccak.rc.toList = (List.range 24).map (fun r => Keccak.rc[r]!) := by
      apply List.ext_getElem
      · rw [Array.length_toList, hrc_sz]; simp
      · intro i hi _; simp only [Array.getElem_toList, List.getElem_map, List.getElem_range]
        rw [Array.length_toList, hrc_sz] at hi
        exact (getElem!_pos Keccak.rc i (by omega)).symm
    rw [hrc, List.foldl_map]
  rw [tsForRange_inv 24 (by unfold MAX_SAFE_INT; omega) (stateL a 3, stateL a 2, stateL a 1, stateL a 0) _
    (fun k => (stateL (stK k) 3, stateL (stK k) 2, stateL (stK k) 1, stateL (stK k) 0)) rfl]
  rotate_left
  · intro k hk; dsimp only
    rw [keccakRound_correct (stK k) (hstK_sz k) k (by omega), bind_ok]
    simp only [stK, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pure_eq_ok]
  rw [bind_ok]
  dsimp only [pure, Except.pure]
  rw [← hperm_eq]

/-! ## Absorb Block & Feed Equivalence -/

private def pack8le (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) : BitVec 64 :=
  b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| (b2.zeroExtend 64 <<< 16) |||
  (b3.zeroExtend 64 <<< 24) ||| (b4.zeroExtend 64 <<< 32) ||| (b5.zeroExtend 64 <<< 40) |||
  (b6.zeroExtend 64 <<< 48) ||| (b7.zeroExtend 64 <<< 56)

private theorem pack8le_eq_append (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    pack8le b0 b1 b2 b3 b4 b5 b6 b7 = b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hge : ∀ (b : Byte) (m : Nat), 8 ≤ m → b.getLsbD m = false := fun b m hm => by
    simp only [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hm))
  have hsh : ∀ (b : Byte) (k : Nat), ((b.zeroExtend 64) <<< k).getLsbD i =
      if k ≤ i ∧ i < k + 8 then b.getLsbD (i - k) else false := by
    intro b k
    simp only [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases h2 : k ≤ i
    · by_cases h3 : i - k < 8
      · simp [hi, show ¬(i < k) by omega, show i - k < 64 by omega, h2, show i < k + 8 by omega]
      · simp [hi, show ¬(i < k) by omega, show i - k < 64 by omega, h2, show ¬(i < k + 8) by omega,
          hge b (i - k) (by omega)]
    · simp [hi, show i < k by omega, h2]
  have hb0 : (b0.zeroExtend 64).getLsbD i = if i < 8 then b0.getLsbD i else false := by
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h : i < 8
    · simp [h]
    · simp [h, hge b0 i (by omega)]
  have happ : ∀ {w : Nat} (a : BitVec w) (b : Byte) (j : Nat),
      (a ++ b).getLsbD j = if j < 8 then b.getLsbD j else a.getLsbD (j - 8) := by
    intro w a b j; simp [BitVec.getLsbD_append]
  unfold pack8le
  simp only [BitVec.getLsbD_or, hsh, hb0, happ]
  have hrange : (i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hrange with h | h | h | h | h | h | h | h
  · simp [h, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(i < 8) by omega, h, show i - 8 < 8 by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(i < 8) by omega, show ¬(8 ≤ i ∧ i < 16) by omega, h, show ¬(i - 8 < 8) by omega,
      show i - 8 - 8 = i - 16 by omega, show i - 16 < 8 by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(i < 8) by omega, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega, h,
      show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 = i - 24 by omega,
      show i - 24 < 8 by omega, show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(i < 8) by omega, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, h, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
      show ¬(i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 = i - 32 by omega, show i - 32 < 8 by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(i < 8) by omega, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega, h,
      show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 < 8) by omega,
      show ¬(i - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 = i - 40 by omega,
      show i - 40 < 8 by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(i < 8) by omega, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega, h,
      show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 < 8) by omega,
      show ¬(i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show i - 8 - 8 - 8 - 8 - 8 - 8 = i - 48 by omega, show i - 48 < 8 by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp [show ¬(i < 8) by omega, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, h, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
      show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i - 56 by omega]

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
    keccakAbsorbBlock (stateL a 3) (stateL a 2) (stateL a 1) (stateL a 0) block =
      .ok { l3 := stateL (Keccak.permute (absorbLanes a block)) 3,
            l2 := stateL (Keccak.permute (absorbLanes a block)) 2,
            l1 := stateL (Keccak.permute (absorbLanes a block)) 1,
            l0 := stateL (Keccak.permute (absorbLanes a block)) 0 } := by
  unfold keccakAbsorbBlock; dsimp only
  let laneVal (lane : Nat) : Keccak.Lane :=
    if lane < 17 then
      a[lane]! ^^^ pack8le
        block[8 * lane]! block[8 * lane + 1]! block[8 * lane + 2]! block[8 * lane + 3]!
        block[8 * lane + 4]! block[8 * lane + 5]! block[8 * lane + 6]! block[8 * lane + 7]!
    else a[lane]!
  rw [tsForRange_inv 25 (by unfold MAX_SAFE_INT; omega) ([], [], [], []) _
    (fun k => ((List.range k).map (fun l => w64L (laneVal l) 0),
               (List.range k).map (fun l => w64L (laneVal l) 1),
               (List.range k).map (fun l => w64L (laneVal l) 2),
               (List.range k).map (fun l => w64L (laneVal l) 3))) rfl]
  rotate_left
  · intro k hk; dsimp only
    by_cases hlt : k < 17
    · simp only [hlt, ↓reduceIte]
      have hmul : k * 8 = 8 * k := Nat.mul_comm _ _
      have h0 : 8 * k < block.length := by omega
      have h1 : 8 * k + 1 < block.length := by omega
      have h2 : 8 * k + 2 < block.length := by omega
      have h3 : 8 * k + 3 < block.length := by omega
      have h4 : 8 * k + 4 < block.length := by omega
      have h5 : 8 * k + 5 < block.length := by omega
      have h6 : 8 * k + 6 < block.length := by omega
      have h7 : 8 * k + 7 < block.length := by omega
      have hb0 := (block[8 * k]'h0).isLt; have hb1 := (block[8 * k + 1]'h1).isLt
      have hb2 := (block[8 * k + 2]'h2).isLt; have hb3 := (block[8 * k + 3]'h3).isLt
      have hb4 := (block[8 * k + 4]'h4).isLt; have hb5 := (block[8 * k + 5]'h5).isLt
      have hb6 := (block[8 * k + 6]'h6).isLt; have hb7 := (block[8 * k + 7]'h7).isLt
      have hle := w64_bytes_le (block[8 * k]'h0) (block[8 * k + 1]'h1) (block[8 * k + 2]'h2) (block[8 * k + 3]'h3)
                               (block[8 * k + 4]'h4) (block[8 * k + 5]'h5) (block[8 * k + 6]'h6) (block[8 * k + 7]'h7)
      dsimp only at hle
      rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok, hmul,
          tsArrGet_stateL a 0 k (by omega), bind_ok, tsBytesGet_ok h0, bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h1, bind_ok,
          tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
          tsBitOr32_ok (by unfold I32_POS_LIMIT; omega) (by rw [Nat.shiftLeft_eq]; unfold I32_POS_LIMIT; omega), bind_ok,
          hle.1, tsBitXor32_ok (lt16_u32 (w64L_lt _ 0)) (lt16_u32 (w64L_lt _ 0)), bind_ok, w64_xor_limb,
          tsArrGet_stateL a 1 k (by omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h2, bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h3, bind_ok,
          tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
          tsBitOr32_ok (by unfold I32_POS_LIMIT; omega) (by rw [Nat.shiftLeft_eq]; unfold I32_POS_LIMIT; omega), bind_ok,
          hle.2.1, tsBitXor32_ok (lt16_u32 (w64L_lt _ 1)) (lt16_u32 (w64L_lt _ 1)), bind_ok, w64_xor_limb,
          tsArrGet_stateL a 2 k (by omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h4, bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h5, bind_ok,
          tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
          tsBitOr32_ok (by unfold I32_POS_LIMIT; omega) (by rw [Nat.shiftLeft_eq]; unfold I32_POS_LIMIT; omega), bind_ok,
          hle.2.2.1, tsBitXor32_ok (lt16_u32 (w64L_lt _ 2)) (lt16_u32 (w64L_lt _ 2)), bind_ok, w64_xor_limb,
          tsArrGet_stateL a 3 k (by omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h6, bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h7, bind_ok,
          tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
          tsBitOr32_ok (by unfold I32_POS_LIMIT; omega) (by rw [Nat.shiftLeft_eq]; unfold I32_POS_LIMIT; omega), bind_ok,
          hle.2.2.2, tsBitXor32_ok (lt16_u32 (w64L_lt _ 3)) (lt16_u32 (w64L_lt _ 3)), bind_ok, w64_xor_limb]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, laneVal, hlt, ↓reduceIte,
        pack8le_eq_append, pure_eq_ok, bind_ok,
        getElem!_pos block (8 * k) h0, getElem!_pos block (8 * k + 1) h1,
        getElem!_pos block (8 * k + 2) h2, getElem!_pos block (8 * k + 3) h3,
        getElem!_pos block (8 * k + 4) h4, getElem!_pos block (8 * k + 5) h5,
        getElem!_pos block (8 * k + 6) h6, getElem!_pos block (8 * k + 7) h7]
    · simp only [hlt, ↓reduceIte]
      rw [tsArrGet_stateL a 0 k (by omega), bind_ok, tsArrGet_stateL a 1 k (by omega), bind_ok,
          tsArrGet_stateL a 2 k (by omega), bind_ok, tsArrGet_stateL a 3 k (by omega), bind_ok]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, laneVal, hlt, ↓reduceIte, pure_eq_ok, bind_ok]
  rw [bind_ok]
  dsimp only
  have habs_st : ∀ j, (List.range 25).map (fun l => w64L (laneVal l) j) = stateL (absorbLanes a block) j := by
    intro j; rw [stateL, absorbLanes, list_ofFn_eq_range_map 25 laneVal, List.map_map]; rfl
  rw [habs_st 0, habs_st 1, habs_st 2, habs_st 3]
  exact keccakPermute_correct (absorbLanes a block) (absorbLanes_size a block)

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
  have hinit : tsForRange 25 ([], [], [], []) (fun (i3, i2, i1, i0) _ =>
      pure (i3 ++ [0], i2 ++ [0], i1 ++ [0], i0 ++ [0])) =
      .ok (stateL (Array.replicate 25 0) 3, stateL (Array.replicate 25 0) 2,
           stateL (Array.replicate 25 0) 1, stateL (Array.replicate 25 0) 0) := by
    have hinv : ∀ k ≤ 25, tsForRange k ([], [], [], []) (fun (i3, i2, i1, i0) _ =>
        pure (i3 ++ [0], i2 ++ [0], i1 ++ [0], i0 ++ [0])) =
        .ok (List.replicate k 0, List.replicate k 0, List.replicate k 0, List.replicate k 0) := by
      intro k hk; induction k with
      | zero => simp [tsForRange, tsForRangeGo]
      | succ k ih =>
        rw [tsForRange_succ _ _ k (by unfold MAX_SAFE_INT; omega), ih (by omega), bind_ok]
        simp [List.replicate_succ']; rfl
    rw [hinv 25 (Nat.le_refl 25)]; rfl
  rw [hinit, bind_ok]; dsimp only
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
    | succ k _ =>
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
  rw [tsForRange_inv (List.length msg / 136) (by unfold MAX_SAFE_INT; omega) (stateL (Array.replicate 25 0) 3, stateL (Array.replicate 25 0) 2, stateL (Array.replicate 25 0) 1, stateL (Array.replicate 25 0) 0) _
    (fun k => (stateL (feedK k) 3, stateL (feedK k) 2, stateL (feedK k) 1, stateL (feedK k) 0)) rfl]
  rotate_left
  · intro k hk; dsimp only
    have hk1 : (k + 1) * 136 ≤ msg.length := by
      have := Nat.mul_le_mul_right 136 (show k + 1 ≤ fullBlocks by omega)
      have := Nat.div_mul_le_self msg.length 136; omega
    rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok, bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
    have hsl : tsBytesSlice msg (k * 136) (k * 136 + 136) = .ok ((msg.drop (k * 136)).take 136) := by
      unfold tsBytesSlice
      simp only [show k * 136 ≤ k * 136 + 136 ∧ k * 136 + 136 ≤ msg.length ∧ k * 136 + 136 ≤ MAX_SAFE_INT by unfold MAX_SAFE_INT; omega,
        and_self, ↓reduceIte, show k * 136 + 136 - k * 136 = 136 by omega]
    rw [hsl, bind_ok, keccakAbsorbBlock_correct (feedK k) (hfeedK_sz k) _ (by simp; omega), bind_ok]
    simp only [feedK, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pure_eq_ok]
  rw [bind_ok]
  dsimp only
  -- Step 3: tail block + domain sep (0x1f) + final bit (0x80)
  have hfb_mul : fullBlocks * 136 ≤ msg.length := Nat.div_mul_le_self msg.length 136
  rw [bind_ok,
      tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsSub_ok (by unfold MAX_SAFE_INT; omega) hfb_mul, bind_ok]
  let rem := msg.length - fullBlocks * 136
  have hrem_lt : rem < 136 := by dsimp only [rem, fullBlocks]; omega
  let tailByte (i : Nat) : Byte :=
    let base : Byte := if i < rem then msg[fullBlocks * 136 + i]! else 0#8
    let withDomain : Byte := if i = rem then base ^^^ 0x1f#8 else base
    if i = 135 then withDomain ^^^ 0x80#8 else withDomain
  let tailBytes : Bytes := (List.range 136).map tailByte
  rw [tsMapRange_eq_map _ (fun i => (tailByte i).toNat) 136 (by unfold MAX_SAFE_INT; omega)]
  rotate_left
  · intro i hi
    by_cases hlt : i < rem
    · have hidx : fullBlocks * 136 + i < msg.length := by omega
      have hne_rem : i ≠ rem := by omega
      have hne_135 : i ≠ 135 := by omega
      simp only [show i < List.length msg - fullBlocks * 136 from hlt, ↓reduceIte, bind_ok,
        beq_iff_eq, show i ≠ List.length msg - fullBlocks * 136 from hne_rem, hne_135, pure_eq_ok]
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok hidx, bind_ok]
      simp only [tailByte, hlt, ↓reduceIte, hne_rem, hne_135]
      rw [getElem!_pos msg (fullBlocks * 136 + i) hidx]
    · simp only [show ¬(i < List.length msg - fullBlocks * 136) from hlt, ↓reduceIte, pure_eq_ok, bind_ok]
      by_cases heq : i = rem
      · subst heq
        simp only [show rem = List.length msg - fullBlocks * 136 from rfl, beq_self_eq_true, ↓reduceIte]
        rw [tsBitXor32_ok (by decide) (by decide), bind_ok]
        by_cases h135 : rem = 135
        · simp only [show List.length msg - fullBlocks * 136 = 135 from h135, beq_self_eq_true, ↓reduceIte]
          rw [tsBitXor32_ok (by decide) (by decide), bind_ok]
          simp [tailByte, rem, show List.length msg - fullBlocks * 136 = 135 from h135]
        · simp only [beq_iff_eq, show List.length msg - fullBlocks * 136 ≠ 135 from h135, ↓reduceIte]
          simp [tailByte, rem, show List.length msg - fullBlocks * 136 ≠ 135 from h135]
      · simp only [beq_iff_eq, show i ≠ List.length msg - fullBlocks * 136 from heq, ↓reduceIte]
        by_cases h135 : i = 135
        · subst h135
          simp only [↓reduceIte]
          rw [tsBitXor32_ok (by decide) (by decide), bind_ok]
          simp [tailByte, hlt, heq]
        · simp only [h135, ↓reduceIte]
          simp [tailByte, hlt, heq, h135]
  rw [show List.map (fun i => (tailByte i).toNat) (List.range 136) = tailBytes.map BitVec.toNat by simp [tailBytes],
      bind_ok, tsBytesFromNums_map_toNat, bind_ok]
  rw [keccakAbsorbBlock_correct (feedK fullBlocks) (hfeedK_sz fullBlocks) tailBytes (by simp [tailBytes])]
  rw [bind_ok]
  dsimp only
  -- Match final absorbed state with Keccak.finalize (msg.foldl Keccak.feed Keccak.initial)
  have htail_len : tailBytes.length = 136 := by simp [tailBytes]
  let finSt : Keccak.State := Keccak.permute (absorbLanes (feedK fullBlocks) tailBytes)
  have hfin_eq : finSt = Keccak.finalize (msg.foldl Keccak.feed Keccak.initial) := by
    have hmsg_split : msg = msg.take (fullBlocks * 136) ++ msg.drop (fullBlocks * 136) := (List.take_append_drop _ _).symm
    have hdrop_len : (msg.drop (fullBlocks * 136)).length = rem := by simp [rem]
    rw [hmsg_split, List.foldl_append, hfeedK_spec fullBlocks (Nat.le_refl _),
        feed_prefix_lt136 (feedK fullBlocks) (msg.drop (fullBlocks * 136)) (by omega), hdrop_len]
    unfold Keccak.finalize; dsimp only [finSt]; apply congrArg Keccak.permute
    rw [← foldl_xorByte_eq_absorbLanes (feedK fullBlocks) (hfeedK_sz fullBlocks) tailBytes htail_len]
    have h136_split : List.range 136 = List.range rem ++ (List.range (136 - rem)).map (· + rem) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        by_cases hlt : i < rem
        · simp [List.getElem_append_left, hlt]
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [h136_split, List.foldl_append]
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
      intro p hp; rw [getElem!_pos tailBytes p (by omega)]; simp [tailBytes]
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
            · subst hlast; rw [List.getElem_append_right (by simp; omega)]; simp; omega
            · rw [List.getElem_append_left (by simp; omega)]; rw [List.getElem_append_right (by simp; omega)]; simp; omega
      rw [hsplit2, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil]
      have ht_rem : tailBytes[rem]! = 0x1f := by rw [htb_get rem (by omega)]; simp [tailByte, h135]
      have ht_135 : tailBytes[135]! = 0x80 := by rw [htb_get 135 (by decide)]; simp [tailByte, show ¬(135 < rem) by omega, show (135 : Nat) ≠ rem by omega]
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
            simp [tailByte, show ¬(k + (rem + 1) < rem) by omega, show k + (rem + 1) ≠ rem by omega, show k + (rem + 1) ≠ 135 by omega]
          rw [ht0, xorByte_zero _ (by rw [xorByte_size]; exact hs0_sz) _ (by omega)]
      rw [hmid_zero _ (Nat.le_refl _)]
  -- Step 4: squeeze outLen bytes
  have hfin_sz : finSt.size = 25 := permute_size _ (absorbLanes_size _ _)
  let sqStep (st : Keccak.State × Nat × Bytes) (_ : Nat) : Keccak.State × Nat × Bytes :=
    let (cur, p, out) := st
    let (blk, atP) := if p = 136 then (Keccak.permute cur, 0) else (cur, p)
    (blk, atP + 1, out ++ [Keccak.extractByte blk atP])
  let sqK (k : Nat) := (List.range k).foldl sqStep (finSt, 0, [])
  have hsqK_inv : ∀ k, (sqK k).1.size = 25 ∧ (sqK k).2.1 ≤ 136 := by
    intro k; induction k with
    | zero => exact ⟨hfin_sz, Nat.zero_le 136⟩
    | succ k ih =>
      rcases ih with ⟨hsz, hp⟩
      rw [show sqK (k + 1) = sqStep (sqK k) k by simp [sqK, List.range_succ, List.foldl_append]]
      rcases hsqk : sqK k with ⟨cur, p, out⟩
      rw [hsqk] at hsz hp
      dsimp only [sqStep] at hsz hp ⊢
      by_cases hp136 : p = 136
      · simp only [hp136, ↓reduceIte]; exact ⟨permute_size cur hsz, by decide⟩
      · simp only [hp136, ↓reduceIte]; exact ⟨hsz, by omega⟩
  have hsq_body : ∀ (blk : Keccak.State) (hblk_sz : blk.size = 25) (atP : Nat) (hatP_lt : atP < 136) (out : Bytes),
      (do
        let __div22 ← tsDivFloor atP 8
        let __t23 ← tsMod atP 8
        if __t23 < 2 then do
          let __ite26 ← tsArrGet (stateL blk 0) __div22
          if __t23 < 6 then do
            let __ite29 ← tsArrGet (stateL blk 2) __div22
            let __t31 ← tsMod __t23 2; let __t32 ← tsMul __t31 8
            let __t33 ← tsUshr32 (if __t23 < 4 then __ite26 else __ite29) __t32
            let __t34 ← tsBitAnd32 __t33 255; let __t35 ← tsAdd atP 1
            pure (stateL blk 3, stateL blk 2, stateL blk 1, stateL blk 0, __t35, out.map BitVec.toNat ++ [__t34])
          else do
            let __ite29 ← tsArrGet (stateL blk 3) __div22
            let __t31 ← tsMod __t23 2; let __t32 ← tsMul __t31 8
            let __t33 ← tsUshr32 (if __t23 < 4 then __ite26 else __ite29) __t32
            let __t34 ← tsBitAnd32 __t33 255; let __t35 ← tsAdd atP 1
            pure (stateL blk 3, stateL blk 2, stateL blk 1, stateL blk 0, __t35, out.map BitVec.toNat ++ [__t34])
        else do
          let __ite26 ← tsArrGet (stateL blk 1) __div22
          if __t23 < 6 then do
            let __ite29 ← tsArrGet (stateL blk 2) __div22
            let __t31 ← tsMod __t23 2; let __t32 ← tsMul __t31 8
            let __t33 ← tsUshr32 (if __t23 < 4 then __ite26 else __ite29) __t32
            let __t34 ← tsBitAnd32 __t33 255; let __t35 ← tsAdd atP 1
            pure (stateL blk 3, stateL blk 2, stateL blk 1, stateL blk 0, __t35, out.map BitVec.toNat ++ [__t34])
          else do
            let __ite29 ← tsArrGet (stateL blk 3) __div22
            let __t31 ← tsMod __t23 2; let __t32 ← tsMul __t31 8
            let __t33 ← tsUshr32 (if __t23 < 4 then __ite26 else __ite29) __t32
            let __t34 ← tsBitAnd32 __t33 255; let __t35 ← tsAdd atP 1
            pure (stateL blk 3, stateL blk 2, stateL blk 1, stateL blk 0, __t35, out.map BitVec.toNat ++ [__t34])) =
      .ok (stateL blk 3, stateL blk 2, stateL blk 1, stateL blk 0, atP + 1, (out ++ [Keccak.extractByte blk atP]).map BitVec.toNat) := by
    intro blk hblk_sz atP hatP_lt out
    have hbi_lt : atP % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
        tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok]
    have hextr := w64_extractByte_limb blk[atP / 8]! (atP % 8) hbi_lt
    have finish : ∀ (v : Nat), v < 65536 → ((v >>> ((atP % 8 % 2) * 8)) &&& 255) = (Keccak.extractByte blk atP).toNat →
        (do let __t31 ← tsMod (atP % 8) 2; let __t32 ← tsMul __t31 8; let __t33 ← tsUshr32 v __t32
            let __t34 ← tsBitAnd32 __t33 255; let __t35 ← tsAdd atP 1
            pure (stateL blk 3, stateL blk 2, stateL blk 1, stateL blk 0, __t35, out.map BitVec.toNat ++ [__t34])) =
        .ok (stateL blk 3, stateL blk 2, stateL blk 1, stateL blk 0, atP + 1, (out ++ [Keccak.extractByte blk atP]).map BitVec.toNat) := by
      intro v hv hveq
      rw [tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
          tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsUshr32_ok (lt16_u32 hv) (by omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 (nat_shr_lt16 hv)) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, hveq]
      simp only [List.map_append, List.map_cons, List.map_nil, pure_eq_ok]
    by_cases h2 : atP % 8 < 2
    · simp only [h2, show atP % 8 < 6 by omega, show atP % 8 < 4 by omega, ↓reduceIte]
      rw [tsArrGet_stateL blk 0 (atP / 8) (by omega), bind_ok, tsArrGet_stateL blk 2 (atP / 8) (by omega), bind_ok]
      exact finish _ (w64L_lt _ 0) (by unfold Keccak.extractByte; rw [← hextr, BitVec.toNat_ofNat]; simp only [h2, show atP % 8 < 4 by omega, ↓reduceIte, nat_and_ff_eq, show (2 : Nat) ^ 8 = 256 by decide, Nat.mod_mod])
    · by_cases h4 : atP % 8 < 4
      · simp only [h2, h4, show atP % 8 < 6 by omega, ↓reduceIte]
        rw [tsArrGet_stateL blk 1 (atP / 8) (by omega), bind_ok, tsArrGet_stateL blk 2 (atP / 8) (by omega), bind_ok]
        exact finish _ (w64L_lt _ 1) (by unfold Keccak.extractByte; rw [← hextr, BitVec.toNat_ofNat]; simp only [h2, h4, ↓reduceIte, nat_and_ff_eq, show (2 : Nat) ^ 8 = 256 by decide, Nat.mod_mod])
      · by_cases h6 : atP % 8 < 6
        · simp only [h2, h4, h6, ↓reduceIte]
          rw [tsArrGet_stateL blk 1 (atP / 8) (by omega), bind_ok, tsArrGet_stateL blk 2 (atP / 8) (by omega), bind_ok]
          exact finish _ (w64L_lt _ 2) (by unfold Keccak.extractByte; rw [← hextr, BitVec.toNat_ofNat]; simp only [h4, h6, ↓reduceIte, nat_and_ff_eq, show (2 : Nat) ^ 8 = 256 by decide, Nat.mod_mod])
        · simp only [h2, h4, h6, ↓reduceIte]
          rw [tsArrGet_stateL blk 1 (atP / 8) (by omega), bind_ok, tsArrGet_stateL blk 3 (atP / 8) (by omega), bind_ok]
          exact finish _ (w64L_lt _ 3) (by unfold Keccak.extractByte; rw [← hextr, BitVec.toNat_ofNat]; simp only [h4, h6, ↓reduceIte, nat_and_ff_eq, show (2 : Nat) ^ 8 = 256 by decide, Nat.mod_mod])
  rw [tsForRange_inv outLen (by unfold MAX_SAFE_INT; omega) (stateL finSt 3, stateL finSt 2, stateL finSt 1, stateL finSt 0, 0, []) _
    (fun k => (stateL (sqK k).1 3, stateL (sqK k).1 2, stateL (sqK k).1 1, stateL (sqK k).1 0,
               (sqK k).2.1, (sqK k).2.2.map BitVec.toNat)) rfl]
  rotate_left
  · intro k hk; dsimp only
    have ⟨hsz, hp⟩ := hsqK_inv k
    have hsq_succ : sqK (k + 1) = sqStep (sqK k) k := by simp [sqK, List.range_succ, List.foldl_append]
    rw [hsq_succ]
    rcases hsqk : sqK k with ⟨cur, p, out⟩
    rw [hsqk] at hsz hp
    dsimp only [sqStep] at hsz hp ⊢
    by_cases hp136 : p = 136
    · subst hp136
      simp only [beq_self_eq_true, ↓reduceIte, keccakPermute_correct cur hsz, bind_ok, pure_eq_ok]
      exact hsq_body (Keccak.permute cur) (permute_size cur hsz) 0 (by decide) out
    · simp only [beq_iff_eq, hp136, ↓reduceIte, pure_eq_ok, bind_ok]
      exact hsq_body cur hsz p (by omega) out
  rw [bind_ok]
  dsimp only
  rw [tsBytesFromNums_map_toNat, squeeze_append finSt 0 outLen, hfin_eq]
  rfl

end Proofs.PrimShake256

