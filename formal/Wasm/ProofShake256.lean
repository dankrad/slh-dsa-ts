import Wasm.ProofHelpers
import Spec.Shake256

namespace Wasm.ProofShake256

open Wasm Wasm.Rules Wasm.ProofHelpers Wasm.PrimitivesModule Spec

/-! ## Pure Spec & BitVec Helpers -/

private theorem rotations_lt64 : ∀ i < 25, Keccak.rotations[i]! < 64 := by
  decide

private theorem piSrc_lt25 (i : Nat) : (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5) < 25 := by
  omega

private theorem zext8_32_64_toNat_mod64 (n : Nat) (h : n < 64) :
    (((BitVec.ofNat 8 n).zeroExtend 32).zeroExtend 64).toNat % 64 = n := by
  have h1 : (BitVec.ofNat 8 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem zext8_32_toNat (n : Nat) (h : n < 256) :
    ((BitVec.ofNat 8 n).zeroExtend 32) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 8 n).toNat = n := Nat.mod_eq_of_lt h
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

private theorem xor_zext32_trunc8 (a b : BitVec 8) :
    (a.zeroExtend 32 ^^^ b.zeroExtend 32).truncate 8 = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem xor_zext32_nat_trunc8 (a : BitVec 8) (n : Nat) (hn : n < 256) :
    (a.zeroExtend 32 ^^^ BitVec.ofNat 32 n).truncate 8 = a ^^^ BitVec.ofNat 8 n := by
  rw [← zext8_32_toNat n hn]
  exact xor_zext32_trunc8 a (BitVec.ofNat 8 n)

private theorem keccak_round_size (a : Keccak.State) (c : Keccak.Lane) :
    (Keccak.round a c).size = 25 := by
  simp [Keccak.round, Id.run, pure]

private theorem keccak_round_getElem (a : Keccak.State) (c : Keccak.Lane) (i : Nat) (hi : i < 25) :
    (Keccak.round a c)[i]! =
      let b := Array.ofFn (n := 25) fun j => Keccak.rhoPi a j.val
      if i = 0 then Keccak.chi b 0 ^^^ c else Keccak.chi b i := by
  simp only [Keccak.round, Id.run, pure]
  rw [getElem!_pos (c := Array.ofFn (n := 25) fun j =>
    if j.val = 0 then Keccak.chi (Array.ofFn (n := 25) fun k => Keccak.rhoPi a k.val) j.val ^^^ c
    else Keccak.chi (Array.ofFn (n := 25) fun k => Keccak.rhoPi a k.val) j.val) i (by simp [hi])]
  simp only [Array.getElem_ofFn]
  split <;> simp_all

private theorem keccak_rc_size : Keccak.rc.size = 24 := by decide

private theorem keccak_foldl_take_size (a : Keccak.State) (ha : a.size = 25) (k : Nat) :
    ((Keccak.rc.toList.take k).foldl Keccak.round a).size = 25 := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    by_cases hk : k < Keccak.rc.toList.length
    · rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
      simp [keccak_round_size]
    · have hge : Keccak.rc.toList.length ≤ k := by omega
      rw [List.take_of_length_le (by omega)]
      rw [List.take_of_length_le hge] at ih
      exact ih

private theorem keccak_permute_eq_take24 (a : Keccak.State) :
    Keccak.permute a = (Keccak.rc.toList.take 24).foldl Keccak.round a := by
  unfold Keccak.permute
  rw [← Array.foldl_toList]
  have hlen : Keccak.rc.toList.length = 24 := by simp [keccak_rc_size]
  rw [List.take_of_length_le (by omega)]

private theorem keccak_permute_size (a : Keccak.State) (ha : a.size = 25) :
    (Keccak.permute a).size = 25 := by
  rw [keccak_permute_eq_take24]
  exact keccak_foldl_take_size a ha 24

private theorem keccak_xorByte_size (a : Keccak.State) (ha : a.size = 25) (pos : Nat) (b : BitVec 8) :
    (Keccak.xorByte a pos b).size = 25 := by
  simp [Keccak.xorByte, ha]

private theorem keccak_xorByte_getElem (a : Keccak.State) (ha : a.size = 25) (pos : Nat)
    (hpos : pos < 200) (b : BitVec 8) (j : Nat) (hj : j < 25) :
    (Keccak.xorByte a pos b)[j]! =
      if j = pos / 8 then a[j]! ^^^ (b.zeroExtend 64 <<< (8 * (pos % 8))) else a[j]! := by
  unfold Keccak.xorByte
  have hlt : pos / 8 < a.size := by omega
  have hsz : (a.setIfInBounds (pos / 8) (a[pos / 8]! ^^^ (b.zeroExtend 64 <<< (8 * (pos % 8))))).size = 25 := by
    simp [ha]
  rw [getElem!_pos _ j (by omega)]
  by_cases hjeq : j = pos / 8
  · subst hjeq; simp
  · rw [Array.getElem_setIfInBounds_ne (by omega) (by omega)]; simp [hjeq, getElem!_pos a j (by omega)]

private theorem keccak_feed_size (s : Keccak.State × Nat) (hs : s.1.size = 25) (b : BitVec 8) :
    (Keccak.feed s b).1.size = 25 := by
  dsimp only [Keccak.feed]
  by_cases h : s.2 + 1 = 136
  · simp only [h, ↓reduceIte]
    exact keccak_permute_size _ (keccak_xorByte_size _ hs _ _)
  · simp only [h, ↓reduceIte]
    exact keccak_xorByte_size _ hs _ _

private theorem keccak_feed_snd (s : Keccak.State × Nat) (b : BitVec 8) :
    (Keccak.feed s b).2 = if s.2 + 1 = 136 then 0 else s.2 + 1 := by
  dsimp only [Keccak.feed]
  by_cases h : s.2 + 1 = 136 <;> simp [h]

private theorem keccak_feed_foldl_props (msg : List (BitVec 8)) (k : Nat) (hk : k ≤ msg.length) :
    ((msg.take k).foldl Keccak.feed Keccak.initial).1.size = 25 ∧
    ((msg.take k).foldl Keccak.feed Keccak.initial).2 = k % 136 := by
  induction k with
  | zero => simp [Keccak.initial]
  | succ k ih =>
    have hlt : k < msg.length := by omega
    obtain ⟨hsz, hpos⟩ := ih (by omega)
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨keccak_feed_size _ hsz _, ?_⟩
    rw [keccak_feed_snd, hpos]
    split <;> omega

private def squeezePos (k : Nat) : Nat :=
  if k = 0 then 0 else ((k - 1) % 136) + 1

private theorem squeezePos_le (k : Nat) : squeezePos k ≤ 136 := by
  unfold squeezePos; split <;> omega

private theorem squeezePos_succ (k : Nat) :
    squeezePos (k + 1) = (if squeezePos k = 136 then 0 else squeezePos k) + 1 := by
  unfold squeezePos
  cases k with
  | zero => simp
  | succ k =>
    have hne1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hne2 : k + 1 + 1 ≠ 0 := Nat.succ_ne_zero (k + 1)
    simp only [hne1, hne2, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h : k % 136 + 1 = 136
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

private def squeezeStep (a0 : Keccak.State) : Nat → Keccak.State × Nat × List (BitVec 8)
  | 0 => (a0, 0, [])
  | k + 1 =>
    let (st, p, acc) := squeezeStep a0 k
    let (st', p') := if p = 136 then (Keccak.permute st, 0) else (st, p)
    (st', p' + 1, acc ++ [Keccak.extractByte st' p'])

private theorem squeezeStep_props (a0 : Keccak.State) (ha : a0.size = 25) (k : Nat) :
    let (st, p, acc) := squeezeStep a0 k
    st.size = 25 ∧ p = squeezePos k ∧ acc.length = k := by
  induction k with
  | zero => simp [squeezeStep, squeezePos, ha]
  | succ k ih =>
    rcases hst : squeezeStep a0 k with ⟨st, p, acc⟩
    rw [hst] at ih
    rcases ih with ⟨hsz, hp, hlen⟩
    simp only [squeezeStep, hst]
    by_cases hp136 : p = 136
    · simp only [hp136, ↓reduceIte, List.length_append, List.length_singleton]
      refine ⟨keccak_permute_size st hsz, ?_, by omega⟩
      rw [squeezePos_succ, ← hp, hp136]; simp
    · simp only [hp136, ↓reduceIte, List.length_append, List.length_singleton]
      refine ⟨hsz, ?_, by omega⟩
      rw [squeezePos_succ, ← hp]; simp [hp136]

private theorem squeezeStep_eq_squeeze (a0 : Keccak.State) (k rem : Nat) :
    let (st, p, acc) := squeezeStep a0 k
    acc ++ Keccak.squeeze st p rem = Keccak.squeeze a0 0 (k + rem) := by
  induction k generalizing rem with
  | zero => simp [squeezeStep]
  | succ k ih =>
    rcases hst : squeezeStep a0 k with ⟨st, p, acc⟩
    have ih1 := ih (rem + 1)
    rw [hst] at ih1
    dsimp only at ih1
    simp only [squeezeStep, hst]
    have hsplit : Keccak.squeeze st p (rem + 1) =
        let (st', p') := if p = 136 then (Keccak.permute st, 0) else (st, p)
        Keccak.extractByte st' p' :: Keccak.squeeze st' (p' + 1) rem := rfl
    rw [hsplit] at ih1
    by_cases hp : p = 136
    · simp only [hp, ↓reduceIte] at ih1 ⊢
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm 1 rem] using ih1
    · simp only [hp, ↓reduceIte] at ih1 ⊢
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm 1 rem] using ih1

/-! ## Lane Abstraction -/

def LanesAt (mem : Mem) (base : Nat) (a : Keccak.State) : Prop :=
  a.size = 25 ∧ base + 200 ≤ mem.size ∧
  ∀ i, i < 25 → memLoad64LE mem (base + 8 * i) = .ok a[i]!

private theorem lanesAt_frame {mem1 mem2 base a lo hi}
    (hla : LanesAt mem1 base a)
    (hf : MemEqOutside mem1 mem2 lo hi)
    (hdisj : hi ≤ base ∨ base + 200 ≤ lo) :
    LanesAt mem2 base a := by
  rcases hla with ⟨hsz, hbound, hloads⟩
  have hszEq := hf.size_eq
  refine ⟨hsz, by omega, fun i hi25 => ?_⟩
  have hdisj' : base + 8 * i + 8 ≤ lo ∨ hi ≤ base + 8 * i := by
    rcases hdisj with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  rw [memLoad64LE_frame hf hdisj']
  exact hloads i hi25

/-! ## Explicit Closed-Form Traces -/

def keccakLoopCTrace : List WasmLeak :=
  wasmForTrace 5 fun i =>
    [.load (ADDR_KECCAK_A + 8 * i) 8,
     .load (ADDR_KECCAK_A + 8 * (i + 5)) 8,
     .load (ADDR_KECCAK_A + 8 * (i + 10)) 8,
     .load (ADDR_KECCAK_A + 8 * (i + 15)) 8,
     .load (ADDR_KECCAK_A + 8 * (i + 20)) 8,
     .store (ADDR_KECCAK_C + 8 * i) 8]

def keccakLoopDTrace : List WasmLeak :=
  wasmForTrace 5 fun i =>
    [.load (ADDR_KECCAK_C + 8 * ((i + 4) % 5)) 8,
     .load (ADDR_KECCAK_C + 8 * ((i + 1) % 5)) 8,
     .store (ADDR_KECCAK_D + 8 * i) 8]

def keccakLoopBTrace : List WasmLeak :=
  wasmForTrace 25 fun i =>
    let src := (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)
    [.load (ADDR_KECCAK_PI_SRC + i) 1,
     .load (ADDR_KECCAK_A + 8 * src) 8,
     .load (ADDR_KECCAK_D + 8 * (src % 5)) 8,
     .load (ADDR_KECCAK_ROT + src) 1,
     .store (ADDR_KECCAK_B + 8 * i) 8]

def keccakLoopChiTrace : List WasmLeak :=
  wasmForTrace 25 fun i =>
    let row := i / 5 * 5
    [.load (ADDR_KECCAK_B + 8 * i) 8,
     .load (ADDR_KECCAK_B + 8 * (row + (i + 1) % 5)) 8,
     .load (ADDR_KECCAK_B + 8 * (row + (i + 2) % 5)) 8,
     .store (ADDR_KECCAK_A + 8 * i) 8]

def keccakRcTrace (r : Nat) : List WasmLeak :=
  [.load ADDR_KECCAK_A 8, .load (ADDR_KECCAK_RC + 8 * r) 8, .store ADDR_KECCAK_A 8]

def keccakRoundTrace (r : Nat) : List WasmLeak :=
  keccakLoopCTrace ++ keccakLoopDTrace ++ keccakLoopBTrace ++ keccakLoopChiTrace ++ keccakRcTrace r

def keccakPermuteTrace : List WasmLeak :=
  wasmForTrace 24 keccakRoundTrace

def shake256AbsorbIterTrace (msgPtr k : Nat) : List WasmLeak :=
  let pos := k % 136
  [.load (ADDR_KECCAK_A + pos) 1, .load (msgPtr + k) 1, .store (ADDR_KECCAK_A + pos) 1] ++
  (if pos + 1 = 136 then .br true :: keccakPermuteTrace else [.br false])

def shake256SqueezeIterTrace (outPtr k : Nat) : List WasmLeak :=
  let p := squeezePos k
  let p' := if p = 136 then 0 else p
  (if p = 136 then .br true :: keccakPermuteTrace else [.br false]) ++
  [.load (ADDR_KECCAK_A + p') 1, .store (outPtr + k) 1]

def shake256Trace (msgPtr msgLen outPtr outLen : Nat) : List WasmLeak :=
  let endPos := msgLen % 136
  [.fill ADDR_KECCAK_A 200] ++
  wasmForTrace msgLen (shake256AbsorbIterTrace msgPtr) ++
  [.load (ADDR_KECCAK_A + endPos) 1, .store (ADDR_KECCAK_A + endPos) 1,
   .load (ADDR_KECCAK_A + 135) 1, .store (ADDR_KECCAK_A + 135) 1] ++
  keccakPermuteTrace ++
  wasmForTrace outLen (shake256SqueezeIterTrace outPtr) ++
  [.fill SCRATCH_BASE SCRATCH_LEN]

/-! ## Keccak Permute Sub-Loops -/

private theorem keccak_loopC {locs0 mem0 a rVal}
    (hsize0 : locs0.size = 6)
    (hr0 : locs0[0]? = some (.i32 (BitVec.ofNat 32 rVal)))
    (ha : LanesAt mem0 ADDR_KECCAK_A a)
    (hmemSz : ADDR_KECCAK_D + 40 ≤ mem0.size) :
    ∃ locs1 mem1,
      Steps primitivesModule { stack := [], locals := locs0, mem := mem0 }
        (wasmFor 1 [u32 5] [
          u32 ADDR_KECCAK_C, .localGet 1, u32 8, .i32Mul, .i32Add,
          u32 ADDR_KECCAK_A, .localGet 1, u32 8, .i32Mul, .i32Add, .i64Load 0,
          u32 ADDR_KECCAK_A, .localGet 1, u32 5, .i32Add, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
          u32 ADDR_KECCAK_A, .localGet 1, u32 10, .i32Add, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
          u32 ADDR_KECCAK_A, .localGet 1, u32 15, .i32Add, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
          u32 ADDR_KECCAK_A, .localGet 1, u32 20, .i32Add, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
          .i64Store 0
        ]) .normal { stack := [], locals := locs1, mem := mem1 } keccakLoopCTrace ∧
      locs1.size = 6 ∧
      locs1[0]? = some (.i32 (BitVec.ofNat 32 rVal)) ∧
      MemEqOutside mem0 mem1 ADDR_KECCAK_C (ADDR_KECCAK_C + 40) ∧
      (∀ x < 5, memLoad64LE mem1 (ADDR_KECCAK_C + 8 * x) = .ok (Keccak.parity a x)) := by
  let Inv : Nat → Array Val → Mem → Prop := fun k locs mem =>
    locs[0]? = some (.i32 (BitVec.ofNat 32 rVal)) ∧
    MemEqOutside mem0 mem ADDR_KECCAK_C (ADDR_KECCAK_C + 40) ∧
    (∀ x < k, memLoad64LE mem (ADDR_KECCAK_C + 8 * x) = .ok (Keccak.parity a x))
  obtain ⟨locs1, mem1, hsteps, hsize1, _, hinv1⟩ :=
    steps_wasmFor_explicit (mod := primitivesModule) (idx := 1) (n := 5) (nLocals := 6) (stk := [])
      (by decide) (by decide) _ Inv
      (fun k _ locs mem _ _ => steps_bound_const _ _ _ _ _)
      (fun k hk locs mem hinv hsize hloc1 => by
        rcases hinv with ⟨hr, hfr, hc⟩
        have ha' : LanesAt mem ADDR_KECCAK_A a :=
          lanesAt_frame ha hfr (Or.inr (by simp [ADDR_KECCAK_A, ADDR_KECCAK_C]))
        have hsz : mem.size = mem0.size := hfr.size_eq.symm
        have hstBounds : ADDR_KECCAK_C + 8 * k + 8 ≤ mem.size := by
          simp [ADDR_KECCAK_C, ADDR_KECCAK_D] at hmemSz ⊢; omega
        obtain ⟨mem', hstore, _, hfrStore, hloadNew⟩ :=
          memStore64LE_ok (m := mem) (addr := ADDR_KECCAK_C + 8 * k) (v := Keccak.parity a k) hstBounds
        refine ⟨locs, mem', ?_, hsize, hloc1, ?_⟩
        · apply steps_addrMul (k := k) (stride := 8) hloc1
          apply steps_addrMul (k := k) (stride := 8) hloc1
          apply step_i64Load0 (by simp [ADDR_KECCAK_A]; omega) (ha'.2.2 k (by omega))
          apply steps_addrOffMul (k := k) (off := 5) (stride := 8) hloc1
          apply step_i64Load0 (by simp [ADDR_KECCAK_A]; omega) (ha'.2.2 (k + 5) (by omega))
          apply step_i64Xor
          apply steps_addrOffMul (k := k) (off := 10) (stride := 8) hloc1
          apply step_i64Load0 (by simp [ADDR_KECCAK_A]; omega) (ha'.2.2 (k + 10) (by omega))
          apply step_i64Xor
          apply steps_addrOffMul (k := k) (off := 15) (stride := 8) hloc1
          apply step_i64Load0 (by simp [ADDR_KECCAK_A]; omega) (ha'.2.2 (k + 15) (by omega))
          apply step_i64Xor
          apply steps_addrOffMul (k := k) (off := 20) (stride := 8) hloc1
          apply step_i64Load0 (by simp [ADDR_KECCAK_A]; omega) (ha'.2.2 (k + 20) (by omega))
          apply step_i64Xor
          exact step_i64Store0 (by simp [ADDR_KECCAK_C]; omega) hstore (steps_nil _ _)
        · refine ⟨?_, ?_, ?_⟩
          · rw [getElem?_set!_ne (by omega)]; exact hr
          · exact memEqOutside_trans hfr (memEqOutside_mono (by omega) (by omega) hfrStore)
          · intro x hx
            by_cases hxk : x = k
            · subst hxk; exact hloadNew
            · rw [memLoad64LE_frame hfrStore (by omega)]
              exact hc x (by omega))
      hsize0 ⟨by rw [getElem?_set!_ne (by omega)]; exact hr0,
        memEqOutside_refl mem0 _ _, fun _ hx => by omega⟩
  exact ⟨locs1, mem1, hsteps, hsize1, hinv1.1, hinv1.2.1, hinv1.2.2⟩

private theorem keccak_loopD {locs0 mem0 a rVal}
    (hsize0 : locs0.size = 6)
    (hr0 : locs0[0]? = some (.i32 (BitVec.ofNat 32 rVal)))
    (hc : ∀ x < 5, memLoad64LE mem0 (ADDR_KECCAK_C + 8 * x) = .ok (Keccak.parity a x))
    (hmemSz : ADDR_KECCAK_D + 40 ≤ mem0.size) :
    ∃ locs1 mem1,
      Steps primitivesModule { stack := [], locals := locs0, mem := mem0 }
        (wasmFor 1 [u32 5] [
          u32 ADDR_KECCAK_D, .localGet 1, u32 8, .i32Mul, .i32Add,
          u32 ADDR_KECCAK_C, .localGet 1, u32 4, .i32Add, u32 5, .i32RemU, u32 8, .i32Mul, .i32Add, .i64Load 0,
          u32 ADDR_KECCAK_C, .localGet 1, u32 1, .i32Add, u32 5, .i32RemU, u32 8, .i32Mul, .i32Add, .i64Load 0,
          u64 1, .i64Rotl, .i64Xor,
          .i64Store 0
        ]) .normal { stack := [], locals := locs1, mem := mem1 } keccakLoopDTrace ∧
      locs1.size = 6 ∧
      locs1[0]? = some (.i32 (BitVec.ofNat 32 rVal)) ∧
      MemEqOutside mem0 mem1 ADDR_KECCAK_D (ADDR_KECCAK_D + 40) ∧
      (∀ x < 5, memLoad64LE mem1 (ADDR_KECCAK_D + 8 * x) = .ok (Keccak.delta a x)) := by
  let Inv : Nat → Array Val → Mem → Prop := fun k locs mem =>
    locs[0]? = some (.i32 (BitVec.ofNat 32 rVal)) ∧
    MemEqOutside mem0 mem ADDR_KECCAK_D (ADDR_KECCAK_D + 40) ∧
    (∀ x < k, memLoad64LE mem (ADDR_KECCAK_D + 8 * x) = .ok (Keccak.delta a x))
  obtain ⟨locs1, mem1, hsteps, hsize1, _, hinv1⟩ :=
    steps_wasmFor_explicit (mod := primitivesModule) (idx := 1) (n := 5) (nLocals := 6) (stk := [])
      (by decide) (by decide) _ Inv
      (fun k _ locs mem _ _ => steps_bound_const _ _ _ _ _)
      (fun k hk locs mem hinv hsize hloc1 => by
        rcases hinv with ⟨hr, hfr, hd⟩
        have hsz : mem.size = mem0.size := hfr.size_eq.symm
        have hstBounds : ADDR_KECCAK_D + 8 * k + 8 ≤ mem.size := by omega
        obtain ⟨mem', hstore, _, hfrStore, hloadNew⟩ :=
          memStore64LE_ok (m := mem) (addr := ADDR_KECCAK_D + 8 * k) (v := Keccak.delta a k) hstBounds
        have hc4 : memLoad64LE mem (ADDR_KECCAK_C + 8 * ((k + 4) % 5)) = .ok (Keccak.parity a ((k + 4) % 5)) := by
          rw [memLoad64LE_frame hfr (Or.inl (by simp [ADDR_KECCAK_C, ADDR_KECCAK_D]; omega))]
          exact hc ((k + 4) % 5) (by omega)
        have hc1 : memLoad64LE mem (ADDR_KECCAK_C + 8 * ((k + 1) % 5)) = .ok (Keccak.parity a ((k + 1) % 5)) := by
          rw [memLoad64LE_frame hfr (Or.inl (by simp [ADDR_KECCAK_C, ADDR_KECCAK_D]; omega))]
          exact hc ((k + 1) % 5) (by omega)
        refine ⟨locs, mem', ?_, hsize, hloc1, ?_⟩
        · apply steps_addrMul (k := k) (stride := 8) hloc1
          apply steps_addrMod5Mul8 (k := k) (off := 4) (by omega) hloc1
          apply step_i64Load0 (by simp [ADDR_KECCAK_C]; omega) hc4
          apply steps_addrMod5Mul8 (k := k) (off := 1) (by omega) hloc1
          apply step_i64Load0 (by simp [ADDR_KECCAK_C]; omega) hc1
          apply step_u64
          apply step_i64Rotl
          rw [show (BitVec.ofNat 64 1).toNat % 64 = 1 from by decide]
          apply step_i64Xor
          exact step_i64Store0 (by simp [ADDR_KECCAK_D]; omega) hstore (steps_nil _ _)
        · refine ⟨?_, ?_, ?_⟩
          · rw [getElem?_set!_ne (by omega)]; exact hr
          · exact memEqOutside_trans hfr (memEqOutside_mono (by omega) (by omega) hfrStore)
          · intro x hx
            by_cases hxk : x = k
            · subst hxk; exact hloadNew
            · rw [memLoad64LE_frame hfrStore (by omega)]
              exact hd x (by omega))
      hsize0 ⟨by rw [getElem?_set!_ne (by omega)]; exact hr0,
        memEqOutside_refl mem0 _ _, fun _ hx => by omega⟩
  exact ⟨locs1, mem1, hsteps, hsize1, hinv1.1, hinv1.2.1, hinv1.2.2⟩

private theorem keccak_loopB {locs0 mem0 a rVal}
    (hsize0 : locs0.size = 6)
    (hr0 : locs0[0]? = some (.i32 (BitVec.ofNat 32 rVal)))
    (hconst : ConstantsOK mem0)
    (ha : LanesAt mem0 ADDR_KECCAK_A a)
    (hd : ∀ x < 5, memLoad64LE mem0 (ADDR_KECCAK_D + 8 * x) = .ok (Keccak.delta a x)) :
    ∃ locs1 mem1,
      Steps primitivesModule { stack := [], locals := locs0, mem := mem0 }
        (wasmFor 1 [u32 25] [
          u32 ADDR_KECCAK_PI_SRC, .localGet 1, .i32Add, .i32Load8U 0, .localSet 2,
          u32 ADDR_KECCAK_B, .localGet 1, u32 8, .i32Mul, .i32Add,
          u32 ADDR_KECCAK_A, .localGet 2, u32 8, .i32Mul, .i32Add, .i64Load 0,
          u32 ADDR_KECCAK_D, .localGet 2, u32 5, .i32RemU, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
          u32 ADDR_KECCAK_ROT, .localGet 2, .i32Add, .i32Load8U 0, .i64ExtendI32U, .i64Rotl,
          .i64Store 0
        ]) .normal { stack := [], locals := locs1, mem := mem1 } keccakLoopBTrace ∧
      locs1.size = 6 ∧
      locs1[0]? = some (.i32 (BitVec.ofNat 32 rVal)) ∧
      MemEqOutside mem0 mem1 ADDR_KECCAK_B (ADDR_KECCAK_B + 200) ∧
      LanesAt mem1 ADDR_KECCAK_B (Array.ofFn (n := 25) fun j => Keccak.rhoPi a j.val) := by
  let bArr : Keccak.State := Array.ofFn (n := 25) fun j => Keccak.rhoPi a j.val
  let Inv : Nat → Array Val → Mem → Prop := fun k locs mem =>
    locs[0]? = some (.i32 (BitVec.ofNat 32 rVal)) ∧
    MemEqOutside mem0 mem ADDR_KECCAK_B (ADDR_KECCAK_B + 200) ∧
    (∀ j < k, memLoad64LE mem (ADDR_KECCAK_B + 8 * j) = .ok (Keccak.rhoPi a j))
  obtain ⟨locs1, mem1, hsteps, hsize1, _, hinv1⟩ :=
    steps_wasmFor_explicit (mod := primitivesModule) (idx := 1) (n := 25) (nLocals := 6) (stk := [])
      (by decide) (by decide) _ Inv
      (fun k _ locs mem _ _ => steps_bound_const _ _ _ _ _)
      (fun k hk locs mem hinv hsize hloc1 => by
        rcases hinv with ⟨hr, hfr, hb⟩
        have hconst' : ConstantsOK mem := hconst.preserve hfr (by simp [SCRATCH_BASE, ADDR_KECCAK_B])
        have ha' : LanesAt mem ADDR_KECCAK_A a :=
          lanesAt_frame ha hfr (Or.inr (by simp [ADDR_KECCAK_A, ADDR_KECCAK_B]))
        let src := (k % 5 + 3 * (k / 5)) % 5 + 5 * (k % 5)
        have hsrcLt : src < 25 := piSrc_lt25 k
        have hpiLoad : memLoad8 mem (ADDR_KECCAK_PI_SRC + k) = .ok (BitVec.ofNat 8 src) :=
          hconst'.2.2.2.2.2.2.2 k hk
        have hrotLoad : memLoad8 mem (ADDR_KECCAK_ROT + src) = .ok (BitVec.ofNat 8 Keccak.rotations[src]!) :=
          hconst'.2.2.2.2.2.2.1 src hsrcLt
        have hrotLt : Keccak.rotations[src]! < 64 := rotations_lt64 src hsrcLt
        have hdLoad : memLoad64LE mem (ADDR_KECCAK_D + 8 * (src % 5)) = .ok (Keccak.delta a (src % 5)) := by
          rw [memLoad64LE_frame hfr (Or.inr (by simp [ADDR_KECCAK_B, ADDR_KECCAK_D]; omega))]
          exact hd (src % 5) (by omega)
        have hstBounds : ADDR_KECCAK_B + 8 * k + 8 ≤ mem.size := by
          have := hconst'.1; simp [IO_BASE, ADDR_KECCAK_B] at this ⊢; omega
        obtain ⟨mem', hstore, _, hfrStore, hloadNew⟩ :=
          memStore64LE_ok (m := mem) (addr := ADDR_KECCAK_B + 8 * k) (v := Keccak.rhoPi a k) hstBounds
        let locs' := locs.set! 2 (.i32 (BitVec.ofNat 32 src))
        have hloc2 : locs'[2]? = some (.i32 (BitVec.ofNat 32 src)) := by
          simp [locs', hsize]
        have hloc1' : locs'[1]? = some (.i32 (BitVec.ofNat 32 k)) := by
          rw [getElem?_set!_ne (by omega)]; exact hloc1
        refine ⟨locs', mem', ?_, by simp [locs', hsize], hloc1', ?_⟩
        · apply steps_addrAddConst (k := k) hloc1
          apply step_i32Load8U0 (by simp [ADDR_KECCAK_PI_SRC]; omega) hpiLoad
          rw [zext8_32_toNat src (by omega)]
          apply step_localSet (idx := 2) (by omega)
          change Steps _ { stack := [], locals := locs', mem := mem } _ _ _ _
          apply steps_addrMul (k := k) (stride := 8) hloc1'
          apply steps_addrMul (k := src) (stride := 8) hloc2
          apply step_i64Load0 (by simp [ADDR_KECCAK_A]; omega) (ha'.2.2 src hsrcLt)
          apply step_u32 (n := ADDR_KECCAK_D); apply step_localGet hloc2; apply step_u32 (n := 5); apply step_i32RemU (by decide)
          rw [bv32_rem (by omega) (by decide) (by omega)]
          apply step_u32 (n := 8); apply step_i32Mul
          rw [bv32_mul, show (src % 5) * 8 = 8 * (src % 5) by omega]
          apply step_i32Add; rw [bv32_add]
          apply step_i64Load0 (by simp [ADDR_KECCAK_D]; omega) hdLoad
          apply step_i64Xor
          apply steps_addrAddConst (k := src) hloc2
          apply step_i32Load8U0 (by simp [ADDR_KECCAK_ROT]; omega) hrotLoad
          apply step_i64ExtendI32U
          apply step_i64Rotl
          rw [zext8_32_64_toNat_mod64 _ hrotLt]
          have hval : (a[src]! ^^^ Keccak.delta a (src % 5)).rotateLeft Keccak.rotations[src]! =
              Keccak.rhoPi a k := rfl
          rw [hval]
          exact step_i64Store0 (by simp [ADDR_KECCAK_B]; omega) hstore (steps_nil _ _)
        · refine ⟨?_, ?_, ?_⟩
          · rw [getElem?_set!_ne (by omega)]
            rw [getElem?_set!_ne (by omega)]; exact hr
          · exact memEqOutside_trans hfr (memEqOutside_mono (by omega) (by omega) hfrStore)
          · intro j hj
            by_cases hjk : j = k
            · subst hjk; exact hloadNew
            · rw [memLoad64LE_frame hfrStore (by omega)]
              exact hb j (by omega))
      hsize0 ⟨by rw [getElem?_set!_ne (by omega)]; exact hr0,
        memEqOutside_refl mem0 _ _, fun _ hj => by omega⟩
  have hsz1 : mem1.size = mem0.size := hinv1.2.1.size_eq.symm
  have hIO := hconst.1
  refine ⟨locs1, mem1, hsteps, hsize1, hinv1.1, hinv1.2.1, ?_⟩
  refine ⟨by simp, by simp [IO_BASE, ADDR_KECCAK_B] at hIO ⊢; omega, fun j hj => ?_⟩
  have hget : bArr[j]! = Keccak.rhoPi a j := by
    rw [getElem!_pos bArr j (by simp [bArr, hj])]
    simp [bArr]
  rw [hget]
  exact hinv1.2.2 j hj

private theorem keccak_loopChi {locs0 mem0 b rVal}
    (hsize0 : locs0.size = 6)
    (hr0 : locs0[0]? = some (.i32 (BitVec.ofNat 32 rVal)))
    (hb : LanesAt mem0 ADDR_KECCAK_B b)
    (hmemSz : IO_BASE ≤ mem0.size) :
    ∃ locs1 mem1,
      Steps primitivesModule { stack := [], locals := locs0, mem := mem0 }
        (wasmFor 1 [u32 25] [
          .localGet 1, u32 5, .i32DivU, u32 5, .i32Mul, .localSet 3,
          .localGet 3, .localGet 1, u32 1, .i32Add, u32 5, .i32RemU, .i32Add, .localSet 4,
          .localGet 3, .localGet 1, u32 2, .i32Add, u32 5, .i32RemU, .i32Add, .localSet 5,
          u32 ADDR_KECCAK_A, .localGet 1, u32 8, .i32Mul, .i32Add,
          u32 ADDR_KECCAK_B, .localGet 1, u32 8, .i32Mul, .i32Add, .i64Load 0,
          u32 ADDR_KECCAK_B, .localGet 4, u32 8, .i32Mul, .i32Add, .i64Load 0,
          .i64Const 0xFFFFFFFFFFFFFFFF#64, .i64Xor,
          u32 ADDR_KECCAK_B, .localGet 5, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64And, .i64Xor,
          .i64Store 0
        ]) .normal { stack := [], locals := locs1, mem := mem1 } keccakLoopChiTrace ∧
      locs1.size = 6 ∧
      locs1[0]? = some (.i32 (BitVec.ofNat 32 rVal)) ∧
      MemEqOutside mem0 mem1 ADDR_KECCAK_A (ADDR_KECCAK_A + 200) ∧
      (∀ j < 25, memLoad64LE mem1 (ADDR_KECCAK_A + 8 * j) = .ok (Keccak.chi b j)) := by
  let Inv : Nat → Array Val → Mem → Prop := fun k locs mem =>
    locs[0]? = some (.i32 (BitVec.ofNat 32 rVal)) ∧
    MemEqOutside mem0 mem ADDR_KECCAK_A (ADDR_KECCAK_A + 200) ∧
    (∀ j < k, memLoad64LE mem (ADDR_KECCAK_A + 8 * j) = .ok (Keccak.chi b j))
  obtain ⟨locs1, mem1, hsteps, hsize1, _, hinv1⟩ :=
    steps_wasmFor_explicit (mod := primitivesModule) (idx := 1) (n := 25) (nLocals := 6) (stk := [])
      (by decide) (by decide) _ Inv
      (fun k _ locs mem _ _ => steps_bound_const _ _ _ _ _)
      (fun k hk locs mem hinv hsize hloc1 => by
        rcases hinv with ⟨hr, hfr, ha⟩
        have hb' : LanesAt mem ADDR_KECCAK_B b :=
          lanesAt_frame hb hfr (Or.inl (by simp [ADDR_KECCAK_A, ADDR_KECCAK_B]))
        have hsz : mem.size = mem0.size := hfr.size_eq.symm
        let row := k / 5 * 5
        let i1 := row + (k + 1) % 5
        let i2 := row + (k + 2) % 5
        have hi1 : i1 < 25 := by omega
        have hi2 : i2 < 25 := by omega
        have hstBounds : ADDR_KECCAK_A + 8 * k + 8 ≤ mem.size := by
          simp [IO_BASE, ADDR_KECCAK_A] at hmemSz ⊢; omega
        obtain ⟨mem', hstore, _, hfrStore, hloadNew⟩ :=
          memStore64LE_ok (m := mem) (addr := ADDR_KECCAK_A + 8 * k) (v := Keccak.chi b k) hstBounds
        let l3 := locs.set! 3 (.i32 (BitVec.ofNat 32 row))
        let l4 := l3.set! 4 (.i32 (BitVec.ofNat 32 i1))
        let l5 := l4.set! 5 (.i32 (BitVec.ofNat 32 i2))
        have hsz3 : l3.size = 6 := by simp [l3, hsize]
        have hsz4 : l4.size = 6 := by simp [l4, hsz3]
        have hsz5 : l5.size = 6 := by simp [l5, hsz4]
        have hl3_1 : l3[1]? = some (.i32 (BitVec.ofNat 32 k)) := by
          rw [getElem?_set!_ne (by omega)]; exact hloc1
        have hl3_3 : l3[3]? = some (.i32 (BitVec.ofNat 32 row)) := by simp [l3, hsize]
        have hl4_1 : l4[1]? = some (.i32 (BitVec.ofNat 32 k)) := by
          rw [getElem?_set!_ne (by omega)]; exact hl3_1
        have hl4_3 : l4[3]? = some (.i32 (BitVec.ofNat 32 row)) := by
          rw [getElem?_set!_ne (by omega)]; exact hl3_3
        have hl5_1 : l5[1]? = some (.i32 (BitVec.ofNat 32 k)) := by
          rw [getElem?_set!_ne (by omega)]; exact hl4_1
        have hl5_4 : l5[4]? = some (.i32 (BitVec.ofNat 32 i1)) := by
          rw [getElem?_set!_ne (by omega)]; simp [l4, hsz3]
        have hl5_5 : l5[5]? = some (.i32 (BitVec.ofNat 32 i2)) := by simp [l5, hsz4]
        refine ⟨l5, mem', ?_, hsz5, hl5_1, ?_⟩
        · apply step_localGet hloc1; apply step_u32 (n := 5); apply step_i32DivU (by decide)
          rw [bv32_div (by omega) (by decide)]
          apply step_u32 (n := 5); apply step_i32Mul; rw [bv32_mul]
          apply step_localSet (idx := 3) (by omega)
          change Steps _ { stack := [], locals := l3, mem := mem } _ _ _ _
          apply step_localGet hl3_3; apply step_localGet hl3_1; apply step_u32 (n := 1); apply step_i32Add
          rw [bv32_add]
          apply step_u32 (n := 5); apply step_i32RemU (by decide)
          rw [bv32_rem (by omega) (by decide) (by omega)]
          apply step_i32Add; rw [bv32_add]
          apply step_localSet (idx := 4) (by omega)
          change Steps _ { stack := [], locals := l4, mem := mem } _ _ _ _
          apply step_localGet hl4_3; apply step_localGet hl4_1; apply step_u32 (n := 2); apply step_i32Add
          rw [bv32_add]
          apply step_u32 (n := 5); apply step_i32RemU (by decide)
          rw [bv32_rem (by omega) (by decide) (by omega)]
          apply step_i32Add; rw [bv32_add]
          apply step_localSet (idx := 5) (by omega)
          change Steps _ { stack := [], locals := l5, mem := mem } _ _ _ _
          apply steps_addrMul (k := k) (stride := 8) hl5_1
          apply steps_addrMul (k := k) (stride := 8) hl5_1
          apply step_i64Load0 (by simp [ADDR_KECCAK_B]; omega) (hb'.2.2 k hk)
          apply steps_addrMul (k := i1) (stride := 8) hl5_4
          apply step_i64Load0 (by simp [ADDR_KECCAK_B]; omega) (hb'.2.2 i1 hi1)
          apply step_i64Const; apply step_i64Xor
          rw [bv64_xor_allOnes]
          apply steps_addrMul (k := i2) (stride := 8) hl5_5
          apply step_i64Load0 (by simp [ADDR_KECCAK_B]; omega) (hb'.2.2 i2 hi2)
          apply step_i64And; apply step_i64Xor
          exact step_i64Store0 (by simp [ADDR_KECCAK_A]; omega) hstore (steps_nil _ _)
        · refine ⟨?_, ?_, ?_⟩
          · simp only [l5, l4, l3]
            rw [getElem?_set!_ne (by omega),
                getElem?_set!_ne (by omega),
                getElem?_set!_ne (by omega),
                getElem?_set!_ne (by omega)]
            exact hr
          · exact memEqOutside_trans hfr (memEqOutside_mono (by omega) (by omega) hfrStore)
          · intro j hj
            by_cases hjk : j = k
            · subst hjk; exact hloadNew
            · rw [memLoad64LE_frame hfrStore (by omega)]
              exact ha j (by omega))
      hsize0 ⟨by rw [getElem?_set!_ne (by omega)]; exact hr0,
        memEqOutside_refl mem0 _ _, fun _ hj => by omega⟩
  exact ⟨locs1, mem1, hsteps, hsize1, hinv1.1, hinv1.2.1, hinv1.2.2⟩

/-! ## fnKeccakPermute Verified -/

private theorem keccak_fn_lookup :
    primitivesModule.funcs[FN_KECCAK_PERMUTE]? = some fnKeccakPermute := by
  simp [primitivesModule, FN_KECCAK_PERMUTE]

theorem fnKeccakPermute_verified_explicit (mem : Mem) (a : Keccak.State)
    (ha : a.size = 25) (hconst : ConstantsOK mem)
    (hlanes : ∀ i, i < 25 → memLoad64LE mem (ADDR_KECCAK_A + 8 * i) = .ok a[i]!) :
    ∃ mem',
      (∀ stk locs, Steps primitivesModule
        { stack := stk, locals := locs, mem := mem } [.call FN_KECCAK_PERMUTE]
        .normal { stack := stk, locals := locs, mem := mem' } keccakPermuteTrace) ∧
      (∀ i, i < 25 → memLoad64LE mem' (ADDR_KECCAK_A + 8 * i) =
        .ok (Keccak.permute a)[i]!) ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' ADDR_KECCAK_A (ADDR_KECCAK_D + 40) := by
  have hIO : IO_BASE ≤ mem.size := hconst.1
  let stateAt (r : Nat) : Keccak.State := (Keccak.rc.toList.take r).foldl Keccak.round a
  let Inv : Nat → Array Val → Mem → Prop := fun r _ m =>
    MemEqOutside mem m ADDR_KECCAK_A (ADDR_KECCAK_D + 40) ∧
    LanesAt m ADDR_KECCAK_A (stateAt r)
  let initLocs : Array Val := ([] ++ fnKeccakPermute.locals.map defaultVal).toArray
  have hinitSz : initLocs.size = 6 := by decide
  obtain ⟨locsEnd, memEnd, hbody, _, _, hinvEnd⟩ :=
    steps_wasmFor_explicit (mod := primitivesModule) (idx := 0) (n := 24) (nLocals := 6) (stk := [])
      (by decide) (by decide) keccakRoundTrace Inv
      (fun r _ locs m _ _ => steps_bound_const _ _ _ _ _)
      (fun r hr locs m hinv hsize hloc0 => by
        rcases hinv with ⟨hfr0, hlanes0⟩
        have hconst0 : ConstantsOK m := hconst.preserve hfr0 (by simp [SCRATCH_BASE, ADDR_KECCAK_A])
        have hsz0 : IO_BASE ≤ m.size := hconst0.1
        have hdm0 : ADDR_KECCAK_D + 40 ≤ m.size := by simp [IO_BASE, ADDR_KECCAK_D] at hsz0 ⊢; omega
        obtain ⟨l1, m1, hs1, hsz1, hr1, hfr1, hc1⟩ :=
          keccak_loopC hsize hloc0 hlanes0 hdm0
        have hdm1 : ADDR_KECCAK_D + 40 ≤ m1.size := by rw [← hfr1.size_eq]; exact hdm0
        obtain ⟨l2, m2, hs2, hsz2, hr2, hfr2, hd2⟩ :=
          keccak_loopD hsz1 hr1 hc1 hdm1
        have hfr12 : MemEqOutside m m2 ADDR_KECCAK_C (ADDR_KECCAK_D + 40) :=
          memEqOutside_trans (memEqOutside_mono (by omega) (by simp [ADDR_KECCAK_C, ADDR_KECCAK_D]) hfr1)
            (memEqOutside_mono (by simp [ADDR_KECCAK_C, ADDR_KECCAK_D]) (by omega) hfr2)
        have hconst2 : ConstantsOK m2 := hconst0.preserve hfr12 (by simp [SCRATCH_BASE, ADDR_KECCAK_C])
        have ha2 : LanesAt m2 ADDR_KECCAK_A (stateAt r) :=
          lanesAt_frame hlanes0 hfr12 (Or.inr (by simp [ADDR_KECCAK_A, ADDR_KECCAK_C]))
        obtain ⟨l3, m3, hs3, hsz3, hr3, hfr3, hb3⟩ :=
          keccak_loopB hsz2 hr2 hconst2 ha2 hd2
        have hszm3 : IO_BASE ≤ m3.size := by rw [← hfr3.size_eq]; exact hconst2.1
        obtain ⟨l4, m4, hs4, hsz4, hr4, hfr4, hchi4⟩ :=
          keccak_loopChi hsz3 hr3 hb3 hszm3
        have hfrAll : MemEqOutside m m4 ADDR_KECCAK_A (ADDR_KECCAK_D + 40) := by
          have h12' : MemEqOutside m m2 ADDR_KECCAK_A (ADDR_KECCAK_D + 40) :=
            memEqOutside_mono (by simp [ADDR_KECCAK_A, ADDR_KECCAK_C]) (by omega) hfr12
          have h3' : MemEqOutside m2 m3 ADDR_KECCAK_A (ADDR_KECCAK_D + 40) :=
            memEqOutside_mono (by simp [ADDR_KECCAK_A, ADDR_KECCAK_B]) (by simp [ADDR_KECCAK_B, ADDR_KECCAK_D]) hfr3
          have h4' : MemEqOutside m3 m4 ADDR_KECCAK_A (ADDR_KECCAK_D + 40) :=
            memEqOutside_mono (by omega) (by simp [ADDR_KECCAK_A, ADDR_KECCAK_D]) hfr4
          exact memEqOutside_trans (memEqOutside_trans h12' h3') h4'
        have hconst4 : ConstantsOK m4 := hconst0.preserve hfrAll (by simp [SCRATCH_BASE, ADDR_KECCAK_A])
        have hrcLoad : memLoad64LE m4 (ADDR_KECCAK_RC + 8 * r) = .ok Keccak.rc[r]! :=
          hconst4.2.2.2.2.2.1 r hr
        let bArr : Keccak.State := Array.ofFn (n := 25) fun j => Keccak.rhoPi (stateAt r) j.val
        have hchi0 : memLoad64LE m4 ADDR_KECCAK_A = .ok (Keccak.chi bArr 0) := by
          simpa using hchi4 0 (by omega)
        have hstBounds : ADDR_KECCAK_A + 8 ≤ m4.size := by
          have := hconst4.1; simp [IO_BASE, ADDR_KECCAK_A] at this ⊢; omega
        obtain ⟨m5, hstore5, _, hfr5, hload5⟩ :=
          memStore64LE_ok (m := m4) (addr := ADDR_KECCAK_A) (v := Keccak.chi bArr 0 ^^^ Keccak.rc[r]!) hstBounds
        have hs5 : Steps primitivesModule { stack := [], locals := l4, mem := m4 }
            [u32 ADDR_KECCAK_A,
             u32 ADDR_KECCAK_A, .i64Load 0,
             u32 ADDR_KECCAK_RC, .localGet 0, u32 8, .i32Mul, .i32Add, .i64Load 0, .i64Xor,
             .i64Store 0]
            .normal { stack := [], locals := l4, mem := m5 } (keccakRcTrace r) := by
          apply step_u32
          apply step_u32
          apply step_i64Load0 (by simp [ADDR_KECCAK_A]) hchi0
          apply steps_addrMul (k := r) (stride := 8) hr4
          apply step_i64Load0 (by simp [ADDR_KECCAK_RC]; omega) hrcLoad
          apply step_i64Xor
          exact step_i64Store0 (by simp [ADDR_KECCAK_A]) hstore5 (steps_nil _ _)
        have hroundSteps :=
          steps_append (steps_append (steps_append (steps_append hs1 hs2) hs3) hs4) hs5
        have hfr5' : MemEqOutside m4 m5 ADDR_KECCAK_A (ADDR_KECCAK_D + 40) :=
          memEqOutside_mono (by omega) (by simp [ADDR_KECCAK_A, ADDR_KECCAK_D]) hfr5
        have hfrFinal : MemEqOutside mem m5 ADDR_KECCAK_A (ADDR_KECCAK_D + 40) :=
          memEqOutside_trans hfr0 (memEqOutside_trans hfrAll hfr5')
        have hstateNext : stateAt (r + 1) = Keccak.round (stateAt r) Keccak.rc[r]! := by
          have hrLen : r < Keccak.rc.toList.length := by simp [keccak_rc_size, hr]
          simp only [stateAt]
          rw [List.take_succ_eq_append_getElem hrLen, List.foldl_append, List.foldl_cons, List.foldl_nil]
          congr 1
          rw [getElem!_pos Keccak.rc r (by rw [keccak_rc_size]; exact hr)]
          rfl
        refine ⟨l4, m5, by simpa [List.append_assoc, keccakRoundTrace] using hroundSteps, hsz4, hr4, hfrFinal, ?_⟩
        refine ⟨by rw [hstateNext]; exact keccak_round_size _ _,
          by rw [← hfrFinal.size_eq]; simp [IO_BASE, ADDR_KECCAK_A] at hIO ⊢; omega, fun i hi => ?_⟩
        rw [hstateNext, keccak_round_getElem _ _ i hi]
        dsimp only
        by_cases hi0 : i = 0
        · subst hi0; simpa using hload5
        · simp only [hi0, ↓reduceIte]
          rw [memLoad64LE_frame hfr5 (Or.inr (by omega))]
          exact hchi4 i hi)
      hinitSz ⟨memEqOutside_refl mem _ _, ha, by simp [IO_BASE, ADDR_KECCAK_A] at hIO ⊢; omega, hlanes⟩
  refine ⟨memEnd, ?_, ?_, hinvEnd.1.size_eq.symm, hinvEnd.1⟩
  · intro stk locs
    exact steps_call_void (args := []) keccak_fn_lookup rfl rfl rfl (Or.inl rfl) hbody
  · intro i hi
    have heq := keccak_permute_eq_take24 a
    rw [heq]
    exact hinvEnd.2.2.2 i hi

theorem fnKeccakPermute_verified :
    ∃ tr, ∀ (mem : Mem) (a : Keccak.State),
      a.size = 25 → ConstantsOK mem →
      (∀ i, i < 25 → memLoad64LE mem (ADDR_KECCAK_A + 8 * i) = .ok a[i]!) →
      ∃ mem',
        (∀ stk locs, Steps primitivesModule
          { stack := stk, locals := locs, mem := mem } [.call FN_KECCAK_PERMUTE]
          .normal { stack := stk, locals := locs, mem := mem' } tr) ∧
        (∀ i, i < 25 → memLoad64LE mem' (ADDR_KECCAK_A + 8 * i) =
          .ok (Keccak.permute a)[i]!) ∧
        mem'.size = mem.size ∧
        MemEqOutside mem mem' ADDR_KECCAK_A (ADDR_KECCAK_D + 40) :=
  ⟨keccakPermuteTrace, fun mem a ha hconst hlanes =>
    fnKeccakPermute_verified_explicit mem a ha hconst hlanes⟩

/-! ## XOR-byte in Keccak State Memory Helper -/

private theorem lanesAt_xorByte {mem mem' a pos oldB b}
    (ha : LanesAt mem ADDR_KECCAK_A a)
    (hpos : pos < 136)
    (hload : memLoad8 mem (ADDR_KECCAK_A + pos) = .ok oldB)
    (hstore : memStore8 mem (ADDR_KECCAK_A + pos) (oldB ^^^ b) = .ok mem')
    (hfr : MemEqOutside mem mem' (ADDR_KECCAK_A + pos) (ADDR_KECCAK_A + pos + 1)) :
    LanesAt mem' ADDR_KECCAK_A (Keccak.xorByte a pos b) := by
  refine ⟨keccak_xorByte_size a ha.1 pos b, by rw [← hfr.size_eq]; exact ha.2.1, fun j hj => ?_⟩
  rw [keccak_xorByte_getElem a ha.1 pos (by omega) b j hj]
  by_cases hjp : j = pos / 8
  · simp only [hjp, ↓reduceIte]
    have hsplit : ADDR_KECCAK_A + pos = ADDR_KECCAK_A + 8 * (pos / 8) + pos % 8 := by omega
    rw [hsplit] at hload hstore
    exact memLoad64LE_xor_byte (by omega) (ha.2.2 (pos / 8) (by omega)) hload hstore
  · simp only [hjp, ↓reduceIte]
    rw [memLoad64LE_frame hfr (by omega)]
    exact ha.2.2 j hj

/-! ## shake256_core Verified -/

private theorem shake256_export_lookup :
    lookupExport primitivesModule "shake256_core" = some FN_SHAKE256_CORE := by
  decide

private theorem shake256_fn_lookup :
    primitivesModule.funcs[FN_SHAKE256_CORE]? = some fnShake256Core := by
  simp [primitivesModule, FN_SHAKE256_CORE]

theorem shake256_core_verified_explicit (msgPtr msgLen outPtr outLen : Nat)
    (hMsgBase : IO_BASE ≤ msgPtr) (hOutBase : IO_BASE ≤ outPtr)
    (hMsgBound : msgPtr + msgLen < 2 ^ 32) (hOutBound : outPtr + outLen < 2 ^ 32)
    (hMsgSmall : msgLen < 2 ^ 30) (hOutSmall : outLen < 2 ^ 30)
    (mem : Mem) (msg : List (BitVec 8))
    (hconst : ConstantsOK mem) (hMsgMem : msgPtr + msgLen ≤ mem.size)
    (hOutMem : outPtr + outLen ≤ mem.size)
    (hMsgLen : msg.length = msgLen) (hMsgBytes : readBytes mem msgPtr msgLen = msg) :
    ∃ mem', RunsExport primitivesModule "shake256_core"
        [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen),
         .i32 (BitVec.ofNat 32 outPtr), .i32 (BitVec.ofNat 32 outLen)] mem [] mem'
        (shake256Trace msgPtr msgLen outPtr outLen) ∧
      mem'.size = mem.size ∧
      MemEqOutside2 mem mem' SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + outLen) ∧
      ConstantsOK mem' ∧ ScratchZero mem' ∧
      readBytes mem' outPtr outLen = Spec.shake256 msg outLen := by
  have hIO : IO_BASE ≤ mem.size := hconst.1
  let initArgs : List Val :=
    [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen),
     .i32 (BitVec.ofNat 32 outPtr), .i32 (BitVec.ofNat 32 outLen)]
  let initLocs : Array Val := (initArgs ++ fnShake256Core.locals.map defaultVal).toArray
  have hinitSz : initLocs.size = 6 := rfl
  -- Step 1: memoryFill ADDR_KECCAK_A 0 200; pos := 0
  have hfillBound : ADDR_KECCAK_A + 200 ≤ mem.size := by simp [IO_BASE, ADDR_KECCAK_A] at hIO ⊢; omega
  obtain ⟨mem1, hfill, hsz1, hfr1, hzero1⟩ :=
    memFill_ok (m := mem) (dst := ADDR_KECCAK_A) (b := 0#8) (len := 200) hfillBound
  let locs1 := initLocs.set! 5 (.i32 0#32)
  have hsteps1 : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
      [u32 ADDR_KECCAK_A, u32 0, u32 200, .memoryFill, u32 0, .localSet 5]
      .normal { stack := [], locals := locs1, mem := mem1 } [.fill ADDR_KECCAK_A 200] := by
    apply step_u32; apply step_u32; apply step_u32
    apply step_memFillNat (by simp [ADDR_KECCAK_A]) (by decide) hfill
    apply step_u32
    exact step_localSet (by rw [hinitSz]; omega) (steps_nil _ _)
  have hlanes1 : LanesAt mem1 ADDR_KECCAK_A Keccak.initial.1 := by
    refine ⟨by simp [Keccak.initial], by omega, fun j hj => ?_⟩
    have hz : ∀ k < 8, memLoad8 mem1 (ADDR_KECCAK_A + 8 * j + k) = .ok 0#8 := fun k hk =>
      hzero1 (ADDR_KECCAK_A + 8 * j + k) (by omega) (by omega)
    have h64 := memLoad64LE_of_bytes (v := 0#64) (by simpa using hz 0 (by omega))
      (by simpa using hz 1 (by omega)) (by simpa using hz 2 (by omega))
      (by simpa using hz 3 (by omega)) (by simpa using hz 4 (by omega))
      (by simpa using hz 5 (by omega)) (by simpa using hz 6 (by omega))
      (by simpa using hz 7 (by omega))
    rw [h64]
    have hget : Keccak.initial.1[j]! = 0#64 := by
      rw [getElem!_pos _ j (by simp [Keccak.initial, hj])]; simp [Keccak.initial]
    rw [hget]
  have hfr1_k : MemEqOutside mem mem1 ADDR_KECCAK_A (ADDR_KECCAK_D + 40) :=
    memEqOutside_mono (by omega) (by simp [ADDR_KECCAK_A, ADDR_KECCAK_D]) hfr1
  -- Step 2: Absorb loop
  let absState (k : Nat) : Keccak.State × Nat := (msg.take k).foldl Keccak.feed Keccak.initial
  let InvAbs : Nat → Array Val → Mem → Prop := fun k locs m =>
    locs[0]? = some (.i32 (BitVec.ofNat 32 msgPtr)) ∧
    locs[1]? = some (.i32 (BitVec.ofNat 32 msgLen)) ∧
    locs[2]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
    locs[3]? = some (.i32 (BitVec.ofNat 32 outLen)) ∧
    locs[5]? = some (.i32 (BitVec.ofNat 32 (k % 136))) ∧
    MemEqOutside mem m ADDR_KECCAK_A (ADDR_KECCAK_D + 40) ∧
    LanesAt m ADDR_KECCAK_A (absState k).1
  obtain ⟨locs2, mem2, hsteps2, hsz2, _, hinv2⟩ :=
    steps_wasmFor_explicit (mod := primitivesModule) (idx := 4) (n := msgLen) (nLocals := 6) (stk := []) (locs := locs1) (mem := mem1)
      (by omega) (by decide) (shake256AbsorbIterTrace msgPtr) InvAbs
      (fun k _ locs m hinv _ => steps_bound_local _ _ _ _ _ _ hinv.2.1)
      (fun k hk locs m hinv hsize hloc4 => by
        rcases hinv with ⟨hl0, hl1, hl2, hl3, hl5, hfr, hlanes⟩
        have hconstM : ConstantsOK m := hconst.preserve hfr (by simp [SCRATCH_BASE, ADDR_KECCAK_A])
        let p := k % 136
        have hpLt : p < 136 := Nat.mod_lt k (by omega)
        have hstProps := keccak_feed_foldl_props msg k (by omega)
        have hbyte : memLoad8 m (msgPtr + k) = .ok msg[k]! := by
          rw [memLoad8_frame hfr (Or.inr (by simp [IO_BASE, ADDR_KECCAK_D] at hMsgBase ⊢; omega))]
          have hrb := memLoad8_of_readBytes (by rw [hMsgLen]; exact hMsgMem) (by simpa [hMsgLen] using hMsgBytes) (show k < msg.length by omega)
          simpa [getElem!_pos msg k (by omega)] using hrb
        have hOldLoad : memLoad8 m (ADDR_KECCAK_A + p) = .ok (((absState k).1[p / 8]! >>> (8 * (p % 8))).truncate 8) := by
          have hsp : ADDR_KECCAK_A + p = ADDR_KECCAK_A + 8 * (p / 8) + p % 8 := by omega
          rw [hsp]
          exact memLoad8_of_memLoad64LE (by omega) (hlanes.2.2 (p / 8) (by omega))
        let oldB := ((absState k).1[p / 8]! >>> (8 * (p % 8))).truncate 8
        have hstBound : ADDR_KECCAK_A + p < m.size := by
          have := hconstM.1; simp [IO_BASE, ADDR_KECCAK_A] at this ⊢; omega
        obtain ⟨mXor, hstoreXor, _, hfrXor, _⟩ :=
          memStore8_ok (m := m) (addr := ADDR_KECCAK_A + p) (b := oldB ^^^ msg[k]!) hstBound
        have hlanesXor : LanesAt mXor ADDR_KECCAK_A (Keccak.xorByte (absState k).1 p msg[k]!) :=
          lanesAt_xorByte hlanes hpLt hOldLoad hstoreXor hfrXor
        have hfrXorK : MemEqOutside m mXor ADDR_KECCAK_A (ADDR_KECCAK_D + 40) :=
          memEqOutside_mono (by omega) (by simp [ADDR_KECCAK_A, ADDR_KECCAK_D]; omega) hfrXor
        have hconstXor : ConstantsOK mXor := hconstM.preserve hfrXorK (by simp [SCRATCH_BASE, ADDR_KECCAK_A])
        let locsT := locs.set! 5 (.i32 (BitVec.ofNat 32 (p + 1)))
        have hpre : Steps primitivesModule { stack := [], locals := locs, mem := m }
            [u32 ADDR_KECCAK_A, .localGet 5, .i32Add,
             u32 ADDR_KECCAK_A, .localGet 5, .i32Add, .i32Load8U 0,
             .localGet 0, .localGet 4, .i32Add, .i32Load8U 0, .i32Xor,
             .i32Store8 0,
             .localGet 5, u32 1, .i32Add, .localTee 5,
             u32 136, .i32Eq]
            .normal
            { stack := [.i32 (if BitVec.ofNat 32 (p + 1) == BitVec.ofNat 32 136 then 1#32 else 0#32)],
              locals := locsT, mem := mXor }
            [.load (ADDR_KECCAK_A + p) 1, .load (msgPtr + k) 1, .store (ADDR_KECCAK_A + p) 1] := by
          apply steps_addrAddConst (k := p) hl5
          apply steps_addrAddConst (k := p) hl5
          apply step_i32Load8U0 (by simp [ADDR_KECCAK_A]; omega) hOldLoad
          apply steps_addrAddLoc (pVal := msgPtr) (iVal := k) hl0 hloc4
          apply step_i32Load8U0 (by omega) hbyte
          apply step_i32Xor
          apply step_i32Store80 (by simp [ADDR_KECCAK_A]; omega)
            (by rw [xor_zext32_trunc8]; exact hstoreXor)
          apply step_localGet hl5; apply step_u32; apply step_i32Add; rw [bv32_add]
          apply step_localTee (by omega)
          apply step_u32; apply step_i32Eq
          exact steps_nil _ _
        have hstepNext : absState (k + 1) = Keccak.feed (absState k) msg[k]! := by
          simp only [absState]
          rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons, List.foldl_nil]
          congr 1; exact (getElem!_pos msg k (by omega)).symm
        by_cases h136 : p + 1 = 136
        · have heqBv : (BitVec.ofNat 32 (p + 1) == BitVec.ofNat 32 136) = true := by simp [h136]
          obtain ⟨mPerm, hcallPerm, hlanesPerm, _, hfrPerm⟩ :=
            fnKeccakPermute_verified_explicit mXor (Keccak.xorByte (absState k).1 p msg[k]!)
              hlanesXor.1 hconstXor hlanesXor.2.2
          let locsNext := locsT.set! 5 (.i32 0#32)
          have hif : Steps primitivesModule
              { stack := [.i32 1#32], locals := locsT, mem := mXor }
              [.ifElse [.call FN_KECCAK_PERMUTE, u32 0, .localSet 5] []]
              .normal { stack := [], locals := locsNext, mem := mPerm }
              (.br true :: keccakPermuteTrace) := by
            apply steps_if_true_normal (by decide)
            have hc := hcallPerm [] locsT
            have hs0 : Steps primitivesModule { stack := [], locals := locsT, mem := mPerm }
                [u32 0, .localSet 5] .normal { stack := [], locals := locsNext, mem := mPerm } [] :=
              step_u32 (step_localSet (by simp [locsT, hsize]) (steps_nil _ _))
            exact steps_append_right0 hc hs0
          rw [heqBv] at hpre; simp only [↓reduceIte] at hpre
          have hall := steps_append hpre hif
          refine ⟨locsNext, mPerm, by simpa [shake256AbsorbIterTrace, p, h136] using hall,
            by simp [locsNext, locsT, hsize],
            by simp only [locsNext, locsT]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hloc4, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [locsNext, locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl0
          · simp only [locsNext, locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl1
          · simp only [locsNext, locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl2
          · simp only [locsNext, locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl3
          · rw [getElem?_set!_ne (by omega)]
            have hmod : (k + 1) % 136 = 0 := by omega
            rw [hmod]; simp [locsNext, locsT, hsize]
          · exact memEqOutside_trans hfr (memEqOutside_trans hfrXorK hfrPerm)
          · have hfeedEq : (absState (k + 1)).1 = Keccak.permute (Keccak.xorByte (absState k).1 p msg[k]!) := by
              rw [hstepNext]; unfold Keccak.feed; rw [hstProps.2]; simp [p, h136]
            rw [hfeedEq]
            exact ⟨keccak_permute_size _ hlanesXor.1,
              by rw [← hfrPerm.size_eq]; exact hlanesXor.2.1, hlanesPerm⟩
        · have hneBv : (BitVec.ofNat 32 (p + 1) == BitVec.ofNat 32 136) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq
            have htn := congrArg BitVec.toNat heq
            rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)] at htn
            omega
          have hif : Steps primitivesModule
              { stack := [.i32 0#32], locals := locsT, mem := mXor }
              [.ifElse [.call FN_KECCAK_PERMUTE, u32 0, .localSet 5] []]
              .normal { stack := [], locals := locsT, mem := mXor } [.br false] :=
            steps_if_false_normal (steps_nil _ _)
          rw [hneBv] at hpre; simp only [Bool.false_eq_true, ↓reduceIte] at hpre
          have hall := steps_append hpre hif
          refine ⟨locsT, mXor, by simpa [shake256AbsorbIterTrace, p, h136] using hall,
            by simp [locsT, hsize],
            by rw [getElem?_set!_ne (by omega)]; exact hloc4, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl0
          · simp only [locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl1
          · simp only [locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl2
          · simp only [locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl3
          · rw [getElem?_set!_ne (by omega)]
            have hmod : (k + 1) % 136 = p + 1 := by omega
            rw [hmod]; simp [locsT, hsize]
          · exact memEqOutside_trans hfr hfrXorK
          · have hfeedEq : (absState (k + 1)).1 = Keccak.xorByte (absState k).1 p msg[k]! := by
              rw [hstepNext]; unfold Keccak.feed; rw [hstProps.2]; simp [p, h136]
            rw [hfeedEq]; exact hlanesXor)
      (by simp [locs1, hinitSz])
      ⟨by simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl,
       by simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl,
       by simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl,
       by simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl,
       by simp only [locs1]; rw [getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega),
       hfr1_k, by simpa [absState] using hlanes1⟩
  rcases hinv2 with ⟨_, _, hl2_2, hl2_3, hl2_5, hfr2, hlanes2⟩
  -- Step 3: Finalize (XOR 0x1F at endPos, XOR 0x80 at 135, permute, pos := 0)
  let endPos := msgLen % 136
  have hendLt : endPos < 136 := Nat.mod_lt msgLen (by omega)
  have hconst2 : ConstantsOK mem2 := hconst.preserve hfr2 (by simp [SCRATCH_BASE, ADDR_KECCAK_A])
  have hAbsEnd : absState msgLen = msg.foldl Keccak.feed Keccak.initial := by
    simp [absState, ← hMsgLen]
  have hAbsPos : (msg.foldl Keccak.feed Keccak.initial).2 = endPos := by
    have hp := (keccak_feed_foldl_props msg msgLen (by omega)).2
    rw [← hMsgLen, List.take_length] at hp
    simpa [endPos, hMsgLen] using hp
  -- XOR 0x1F
  have hOld1F : memLoad8 mem2 (ADDR_KECCAK_A + endPos) =
      .ok (((absState msgLen).1[endPos / 8]! >>> (8 * (endPos % 8))).truncate 8) := by
    have hsp : ADDR_KECCAK_A + endPos = ADDR_KECCAK_A + 8 * (endPos / 8) + endPos % 8 := by omega
    rw [hsp]
    exact memLoad8_of_memLoad64LE (by omega) (hlanes2.2.2 (endPos / 8) (by omega))
  let old1F := ((absState msgLen).1[endPos / 8]! >>> (8 * (endPos % 8))).truncate 8
  obtain ⟨mem3a, hstore3a, _, hfr3a, _⟩ :=
    memStore8_ok (m := mem2) (addr := ADDR_KECCAK_A + endPos) (b := old1F ^^^ BitVec.ofNat 8 0x1F)
      (by have := hconst2.1; simp [IO_BASE, ADDR_KECCAK_A] at this ⊢; omega)
  have hlanes3a : LanesAt mem3a ADDR_KECCAK_A (Keccak.xorByte (absState msgLen).1 endPos 0x1F#8) :=
    lanesAt_xorByte hlanes2 hendLt hOld1F hstore3a hfr3a
  -- XOR 0x80 at 135
  have hOld80 : memLoad8 mem3a (ADDR_KECCAK_A + 135) =
      .ok (((Keccak.xorByte (absState msgLen).1 endPos 0x1F#8)[135 / 8]! >>> (8 * (135 % 8))).truncate 8) := by
    have hsp : ADDR_KECCAK_A + 135 = ADDR_KECCAK_A + 8 * (135 / 8) + 135 % 8 := by omega
    rw [hsp]
    exact memLoad8_of_memLoad64LE (by omega) (hlanes3a.2.2 (135 / 8) (by omega))
  let old80 := ((Keccak.xorByte (absState msgLen).1 endPos 0x1F#8)[135 / 8]! >>> (8 * (135 % 8))).truncate 8
  obtain ⟨mem3b, hstore3b, _, hfr3b, _⟩ :=
    memStore8_ok (m := mem3a) (addr := ADDR_KECCAK_A + 135) (b := old80 ^^^ BitVec.ofNat 8 0x80)
      (by rw [← hfr3a.size_eq]; have := hconst2.1; simp [IO_BASE, ADDR_KECCAK_A] at this ⊢; omega)
  have hlanes3b : LanesAt mem3b ADDR_KECCAK_A
      (Keccak.xorByte (Keccak.xorByte (absState msgLen).1 endPos 0x1F#8) 135 0x80#8) :=
    lanesAt_xorByte hlanes3a (by decide) hOld80 hstore3b hfr3b
  have hfr2_3b : MemEqOutside mem2 mem3b ADDR_KECCAK_A (ADDR_KECCAK_D + 40) :=
    memEqOutside_trans (memEqOutside_mono (by omega) (by simp [ADDR_KECCAK_A, ADDR_KECCAK_D]; omega) hfr3a)
      (memEqOutside_mono (by omega) (by simp [ADDR_KECCAK_A, ADDR_KECCAK_D]) hfr3b)
  have hconst3b : ConstantsOK mem3b := hconst2.preserve hfr2_3b (by simp [SCRATCH_BASE, ADDR_KECCAK_A])
  obtain ⟨mem3, hcallFin, hlanesFin, _, hfrFin⟩ :=
    fnKeccakPermute_verified_explicit mem3b _ hlanes3b.1 hconst3b hlanes3b.2.2
  let aFinal : Keccak.State := Keccak.finalize (msg.foldl Keccak.feed Keccak.initial)
  have hFinalEq : Keccak.permute (Keccak.xorByte (Keccak.xorByte (absState msgLen).1 endPos 0x1F#8) 135 0x80#8) =
      aFinal := by
    simp only [aFinal, Keccak.finalize, hAbsEnd, hAbsPos]
    rfl
  have hlanes3 : LanesAt mem3 ADDR_KECCAK_A aFinal := by
    rw [← hFinalEq]
    exact ⟨keccak_permute_size _ hlanes3b.1, by rw [← hfrFin.size_eq]; exact hlanes3b.2.1, hlanesFin⟩
  have hfr3 : MemEqOutside mem mem3 ADDR_KECCAK_A (ADDR_KECCAK_D + 40) :=
    memEqOutside_trans hfr2 (memEqOutside_trans hfr2_3b hfrFin)
  let locs3 := locs2.set! 5 (.i32 0#32)
  have hsteps3a : Steps primitivesModule { stack := [], locals := locs2, mem := mem2 }
      [u32 ADDR_KECCAK_A, .localGet 5, .i32Add,
       u32 ADDR_KECCAK_A, .localGet 5, .i32Add, .i32Load8U 0, u32 0x1F, .i32Xor, .i32Store8 0,
       u32 (ADDR_KECCAK_A + 135),
       u32 (ADDR_KECCAK_A + 135), .i32Load8U 0, u32 0x80, .i32Xor, .i32Store8 0]
      .normal { stack := [], locals := locs2, mem := mem3b }
      [.load (ADDR_KECCAK_A + endPos) 1, .store (ADDR_KECCAK_A + endPos) 1,
       .load (ADDR_KECCAK_A + 135) 1, .store (ADDR_KECCAK_A + 135) 1] := by
    apply steps_addrAddConst (k := endPos) hl2_5
    apply steps_addrAddConst (k := endPos) hl2_5
    apply step_i32Load8U0 (by simp [ADDR_KECCAK_A]; omega) hOld1F
    apply step_u32; apply step_i32Xor
    apply step_i32Store80 (by simp [ADDR_KECCAK_A]; omega)
      (by rw [xor_zext32_nat_trunc8 old1F 0x1F (by decide)]; exact hstore3a)
    apply step_u32; apply step_u32
    apply step_i32Load8U0 (by simp [ADDR_KECCAK_A]) hOld80
    apply step_u32; apply step_i32Xor
    exact step_i32Store80 (by simp [ADDR_KECCAK_A])
      (by rw [xor_zext32_nat_trunc8 old80 0x80 (by decide)]; exact hstore3b) (steps_nil _ _)
  have hsteps3 : Steps primitivesModule { stack := [], locals := locs2, mem := mem2 }
      [u32 ADDR_KECCAK_A, .localGet 5, .i32Add,
       u32 ADDR_KECCAK_A, .localGet 5, .i32Add, .i32Load8U 0, u32 0x1F, .i32Xor, .i32Store8 0,
       u32 (ADDR_KECCAK_A + 135),
       u32 (ADDR_KECCAK_A + 135), .i32Load8U 0, u32 0x80, .i32Xor, .i32Store8 0,
       .call FN_KECCAK_PERMUTE,
       u32 0, .localSet 5]
      .normal { stack := [], locals := locs3, mem := mem3 }
      ([.load (ADDR_KECCAK_A + endPos) 1, .store (ADDR_KECCAK_A + endPos) 1,
        .load (ADDR_KECCAK_A + 135) 1, .store (ADDR_KECCAK_A + 135) 1] ++ keccakPermuteTrace) := by
    have hmid := steps_append hsteps3a (hcallFin [] locs2)
    have htail : Steps primitivesModule { stack := [], locals := locs2, mem := mem3 }
        [u32 0, .localSet 5] .normal { stack := [], locals := locs3, mem := mem3 } [] :=
      step_u32 (step_localSet (by omega) (steps_nil _ _))
    simpa [List.append_assoc] using steps_append_right0 hmid htail
  -- Step 4: Squeeze loop
  let InvSq : Nat → Array Val → Mem → Prop := fun k locs m =>
    locs[2]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
    locs[3]? = some (.i32 (BitVec.ofNat 32 outLen)) ∧
    locs[5]? = some (.i32 (BitVec.ofNat 32 (squeezePos k))) ∧
    MemEqOutside2 mem m ADDR_KECCAK_A (ADDR_KECCAK_D + 40) outPtr (outPtr + outLen) ∧
    LanesAt m ADDR_KECCAK_A (squeezeStep aFinal k).1 ∧
    readBytes m outPtr k = (squeezeStep aFinal k).2.2
  obtain ⟨locs4, mem4, hsteps4, hsz4, _, hinv4⟩ :=
    steps_wasmFor_explicit (mod := primitivesModule) (idx := 4) (n := outLen) (nLocals := 6) (stk := []) (locs := locs3) (mem := mem3)
      (by omega) (by decide) (shake256SqueezeIterTrace outPtr) InvSq
      (fun k _ locs m hinv _ => steps_bound_local _ _ _ _ _ _ hinv.2.1)
      (fun k hk locs m hinv hsize hloc4 => by
        rcases hinv with ⟨hl2, hl3, hl5, hfr, hlanes, hrb⟩
        have hconstM : ConstantsOK m :=
          hconst.preserve2 hfr (by simp [SCRATCH_BASE, ADDR_KECCAK_A]) (by simp [SCRATCH_BASE, IO_BASE] at hOutBase ⊢; omega)
        rcases hstK : squeezeStep aFinal k with ⟨st, p, acc⟩
        rw [hstK] at hlanes hrb
        have hsp := squeezeStep_props aFinal hlanes3.1 k
        rw [hstK] at hsp
        rcases hsp with ⟨hstSz, hpEq, hlenAcc⟩
        have hpLe : squeezePos k ≤ 136 := squeezePos_le k
        -- First branch: if pos == 136 then permute, pos := 0
        let p' := if squeezePos k = 136 then 0 else squeezePos k
        let st' := if squeezePos k = 136 then Keccak.permute st else st
        have hbranch : ∃ locsB memB,
            Steps primitivesModule { stack := [], locals := locs, mem := m }
              [.localGet 5, u32 136, .i32Eq,
               .ifElse [.call FN_KECCAK_PERMUTE, u32 0, .localSet 5] []]
              .normal { stack := [], locals := locsB, mem := memB }
              (if squeezePos k = 136 then .br true :: keccakPermuteTrace else [.br false]) ∧
            locsB.size = 6 ∧
            locsB[2]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
            locsB[3]? = some (.i32 (BitVec.ofNat 32 outLen)) ∧
            locsB[4]? = some (.i32 (BitVec.ofNat 32 k)) ∧
            locsB[5]? = some (.i32 (BitVec.ofNat 32 p')) ∧
            MemEqOutside m memB ADDR_KECCAK_A (ADDR_KECCAK_D + 40) ∧
            LanesAt memB ADDR_KECCAK_A st' := by
          by_cases h136 : squeezePos k = 136
          · obtain ⟨memP, hcallP, hlanesP, _, hfrP⟩ :=
              fnKeccakPermute_verified_explicit m st hlanes.1 hconstM hlanes.2.2
            let locsB := locs.set! 5 (.i32 0#32)
            have hcmp : Steps primitivesModule { stack := [], locals := locs, mem := m }
                [.localGet 5, u32 136, .i32Eq] .normal
                { stack := [.i32 1#32], locals := locs, mem := m } [] := by
              apply step_localGet hl5; apply step_u32; apply step_i32Eq
              simp [h136]; exact steps_nil _ _
            have hif : Steps primitivesModule { stack := [.i32 1#32], locals := locs, mem := m }
                [.ifElse [.call FN_KECCAK_PERMUTE, u32 0, .localSet 5] []]
                .normal { stack := [], locals := locsB, mem := memP }
                (.br true :: keccakPermuteTrace) := by
              apply steps_if_true_normal (by decide)
              have hs0 : Steps primitivesModule { stack := [], locals := locs, mem := memP }
                  [u32 0, .localSet 5] .normal { stack := [], locals := locsB, mem := memP } [] :=
                step_u32 (step_localSet (by omega) (steps_nil _ _))
              exact steps_append_right0 (hcallP [] locs) hs0
            refine ⟨locsB, memP, by simpa [h136] using steps_append0 hcmp hif,
              by simp [locsB, hsize],
              by rw [getElem?_set!_ne (by omega)]; exact hl2,
              by rw [getElem?_set!_ne (by omega)]; exact hl3,
              by rw [getElem?_set!_ne (by omega)]; exact hloc4,
              by simp [locsB, hsize, p', h136],
              hfrP,
              by simp only [st', h136, ↓reduceIte]; exact ⟨keccak_permute_size st hlanes.1,
                by rw [← hfrP.size_eq]; exact hlanes.2.1, hlanesP⟩⟩
          · have hneBv : (BitVec.ofNat 32 (squeezePos k) == BitVec.ofNat 32 136) = false := by
              rw [beq_eq_false_iff_ne]
              intro heq; have htn := congrArg BitVec.toNat heq
              rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)] at htn; omega
            have hcmp : Steps primitivesModule { stack := [], locals := locs, mem := m }
                [.localGet 5, u32 136, .i32Eq] .normal
                { stack := [.i32 0#32], locals := locs, mem := m } [] := by
              apply step_localGet hl5; apply step_u32; apply step_i32Eq
              simp [hneBv]; exact steps_nil _ _
            have hif : Steps primitivesModule { stack := [.i32 0#32], locals := locs, mem := m }
                [.ifElse [.call FN_KECCAK_PERMUTE, u32 0, .localSet 5] []]
                .normal { stack := [], locals := locs, mem := m } [.br false] :=
              steps_if_false_normal (steps_nil _ _)
            refine ⟨locs, m, by simpa [h136] using steps_append0 hcmp hif,
              hsize, hl2, hl3, hloc4, by simp [p', h136, hl5],
              memEqOutside_refl m _ _, by simp [st', h136, hlanes]⟩
        obtain ⟨locsB, memB, hstepB, hszB, hlB2, hlB3, hlB4, hlB5, hfrB, hlanesB⟩ := hbranch
        have hp'Lt : p' < 136 := by simp only [p']; split <;> omega
        have hbyteB : memLoad8 memB (ADDR_KECCAK_A + p') = .ok (Keccak.extractByte st' p') := by
          have hsp : ADDR_KECCAK_A + p' = ADDR_KECCAK_A + 8 * (p' / 8) + p' % 8 := by omega
          rw [hsp]
          exact memLoad8_of_memLoad64LE (by omega) (hlanesB.2.2 (p' / 8) (by omega))
        have houtBoundK : outPtr + k < memB.size := by
          rw [← hfrB.size_eq, ← hfr.size_eq]; omega
        obtain ⟨memC, hstoreC, _, hfrC, hloadC⟩ :=
          memStore8_ok (m := memB) (addr := outPtr + k) (b := Keccak.extractByte st' p') houtBoundK
        let locsC := locsB.set! 5 (.i32 (BitVec.ofNat 32 (p' + 1)))
        have hstepC : Steps primitivesModule { stack := [], locals := locsB, mem := memB }
            [.localGet 2, .localGet 4, .i32Add,
             u32 ADDR_KECCAK_A, .localGet 5, .i32Add, .i32Load8U 0,
             .i32Store8 0,
             .localGet 5, u32 1, .i32Add, .localSet 5]
            .normal { stack := [], locals := locsC, mem := memC }
            [.load (ADDR_KECCAK_A + p') 1, .store (outPtr + k) 1] := by
          apply steps_addrAddLoc (pVal := outPtr) (iVal := k) hlB2 hlB4
          apply steps_addrAddConst (k := p') hlB5
          apply step_i32Load8U0 (by simp [ADDR_KECCAK_A]; omega) hbyteB
          apply step_i32Store80 (by omega)
            (by rw [show ((Keccak.extractByte st' p').zeroExtend 32).truncate 8 = Keccak.extractByte st' p' by
              apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, BitVec.zeroExtend, hj]]
                exact hstoreC)
          apply step_localGet hlB5; apply step_u32; apply step_i32Add; rw [bv32_add]
          exact step_localSet (by omega) (steps_nil _ _)
        have hall := steps_append hstepB hstepC
        have hfrTotal : MemEqOutside2 mem memC ADDR_KECCAK_A (ADDR_KECCAK_D + 40) outPtr (outPtr + outLen) :=
          memEqOutside2_trans (memEqOutside2_union_right hfr hfrB (by omega) (by omega))
            (memEqOutside_to_2_right (memEqOutside_mono (by omega) (by omega) hfrC))
        have hstepNext : squeezeStep aFinal (k + 1) = (st', p' + 1, acc ++ [Keccak.extractByte st' p']) := by
          simp only [squeezeStep, hstK, hpEq, st', p']
          split <;> rfl
        have hrbB : readBytes memB outPtr k = acc := by
          rw [readBytes_frame hfrB (Or.inr (by simp [IO_BASE, ADDR_KECCAK_D] at hOutBase ⊢; omega))]
          exact hrb
        have hrbC : readBytes memC outPtr (k + 1) = acc ++ [Keccak.extractByte st' p'] := by
          have hlenCat : (acc ++ [Keccak.extractByte st' p']).length = k + 1 := by simp [hlenAcc]
          rw [← hlenCat]
          apply readBytes_eq_of_memLoad8
          intro j hj
          by_cases hjk : j < k
          · rw [memLoad8_frame hfrC (Or.inl (by omega))]
            have h1 := memLoad8_of_readBytes (src := outPtr) (by rw [← hfrB.size_eq, ← hfr.size_eq, hlenAcc]; omega)
              (by simpa [hlenAcc] using hrbB) (show j < acc.length by omega)
            simpa [List.getElem_append_left (by omega : j < acc.length)] using h1
          · have hjeq : j = k := by omega
            subst hjeq
            rw [hloadC]
            simp [List.getElem_append_right (by omega : acc.length ≤ j), hlenAcc]
        refine ⟨locsC, memC, by simpa [shake256SqueezeIterTrace, p'] using hall,
          by simp [locsC, hszB],
          by rw [getElem?_set!_ne (by omega)]; exact hlB4, ?_⟩
        refine ⟨?_, ?_, ?_, hfrTotal, ?_, ?_⟩
        · rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hlB2
        · rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hlB3
        · rw [getElem?_set!_ne (by omega)]
          rw [squeezePos_succ]; simp [locsC, hszB, p']
        · rw [hstepNext]
          exact lanesAt_frame hlanesB hfrC (Or.inr (by simp [IO_BASE, ADDR_KECCAK_A] at hOutBase ⊢; omega))
        · rw [hstepNext]; exact hrbC)
      (by simp [locs3, hsz2])
      ⟨by simp only [locs3]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl2_2,
       by simp only [locs3]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl2_3,
       by simp only [locs3, squeezePos, ↓reduceIte]; rw [getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega),
       memEqOutside_to_2_left hfr3,
       by simpa [squeezeStep] using hlanes3,
       by simp [squeezeStep, readBytes]⟩
  rcases hinv4 with ⟨_, _, _, hfr4, _, hrb4⟩
  -- Step 5: zeroScratch
  have hscrSz : SCRATCH_BASE + SCRATCH_LEN ≤ mem4.size := by
    rw [← hfr4.size_eq]; simp [IO_BASE, SCRATCH_BASE, SCRATCH_LEN] at hIO ⊢; omega
  obtain ⟨mem5, hsteps5, hsz5, hfr5, hzero5⟩ := steps_zeroScratch primitivesModule [] locs4 mem4 hscrSz
  have hbody : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
      fnShake256Core.body .normal { stack := [], locals := locs4, mem := mem5 }
      (shake256Trace msgPtr msgLen outPtr outLen) := by
    have h12 := steps_append hsteps1 hsteps2
    have h123 := steps_append h12 hsteps3
    have h1234 := steps_append h123 hsteps4
    have h12345 := steps_append h1234 hsteps5
    simpa [fnShake256Core, shake256Trace, List.append_assoc] using h12345
  have hfrAll : MemEqOutside2 mem mem5 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + outLen) :=
    memEqOutside2_union_right
      (memEqOutside2_mono hfr4 (by simp [SCRATCH_BASE, ADDR_KECCAK_A])
        (by simp [SCRATCH_BASE, SCRATCH_LEN, ADDR_KECCAK_D]) (by omega) (by omega))
      hfr5 (by omega) (by omega)
  have hconst5 : ConstantsOK mem5 :=
    hconst.preserve2 hfrAll (Nat.le_refl _) (by simp [SCRATCH_BASE, IO_BASE] at hOutBase ⊢; omega)
  have hrb5 : readBytes mem5 outPtr outLen = Spec.shake256 msg outLen := by
    rw [readBytes_frame hfr5 (Or.inr (by simp [IO_BASE, SCRATCH_BASE, SCRATCH_LEN] at hOutBase ⊢; omega))]
    rw [hrb4]
    have hsq := squeezeStep_eq_squeeze aFinal outLen 0
    rcases hstE : squeezeStep aFinal outLen with ⟨stE, pE, accE⟩
    rw [hstE] at hsq
    simpa [Spec.shake256, aFinal, Keccak.squeeze] using hsq
  refine ⟨mem5, ?_, hfrAll.size_eq.symm, hfrAll, hconst5, hzero5, hrb5⟩
  exact runsExport_of_steps shake256_export_lookup shake256_fn_lookup rfl (Or.inl rfl) hbody rfl rfl

theorem shake256_core_verified (msgPtr msgLen outPtr outLen : Nat)
    (hMsgBase : IO_BASE ≤ msgPtr) (hOutBase : IO_BASE ≤ outPtr)
    (hMsgBound : msgPtr + msgLen < 2 ^ 32) (hOutBound : outPtr + outLen < 2 ^ 32)
    (hMsgSmall : msgLen < 2 ^ 30) (hOutSmall : outLen < 2 ^ 30) :
    ∃ tr, ∀ (mem : Mem) (msg : List (BitVec 8)),
      ConstantsOK mem → msgPtr + msgLen ≤ mem.size → outPtr + outLen ≤ mem.size →
      msg.length = msgLen → readBytes mem msgPtr msgLen = msg →
      ∃ mem', RunsExport primitivesModule "shake256_core"
          [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen),
           .i32 (BitVec.ofNat 32 outPtr), .i32 (BitVec.ofNat 32 outLen)] mem [] mem' tr ∧
        mem'.size = mem.size ∧
        MemEqOutside2 mem mem' SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + outLen) ∧
        ConstantsOK mem' ∧ ScratchZero mem' ∧
        readBytes mem' outPtr outLen = Spec.shake256 msg outLen :=
  ⟨shake256Trace msgPtr msgLen outPtr outLen, fun mem msg hconst hMsgMem hOutMem hMsgLen hMsgBytes =>
    shake256_core_verified_explicit msgPtr msgLen outPtr outLen hMsgBase hOutBase hMsgBound hOutBound
      hMsgSmall hOutSmall mem msg hconst hMsgMem hOutMem hMsgLen hMsgBytes⟩

end Wasm.ProofShake256
