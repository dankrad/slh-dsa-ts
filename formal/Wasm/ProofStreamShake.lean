import Wasm.SlhRules

/-!
# Streaming SHAKE256 Verification (`FN_SHAKE256_STREAM_INIT/UPDATE/FINAL`)

Proves functional correctness, memory framing, and public constant-time leak traces
for the three streaming SHAKE256 functions in `slhDsaModule`:
- `fnShake256StreamInit` (`FN_SHAKE256_STREAM_INIT`)
- `fnShake256StreamUpdate` (`FN_SHAKE256_STREAM_UPDATE`)
- `fnShake256StreamFinal` (`FN_SHAKE256_STREAM_FINAL`)
-/

namespace Wasm.ProofStreamShake

open Wasm Wasm.Rules Wasm.ProofHelpers Wasm.PrimitivesModule Wasm.SlhDsaModule Wasm.SlhRules Spec

/-! ## 1. Pure Spec & BitVec Helpers -/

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

private theorem keccak_feed_foldl_from_props (s0 : Keccak.State × Nat)
    (hsz : s0.1.size = 25) (hpos : s0.2 < 136) (bs : List (BitVec 8)) :
    (bs.foldl Keccak.feed s0).1.size = 25 ∧
    (bs.foldl Keccak.feed s0).2 = (s0.2 + bs.length) % 136 := by
  induction bs generalizing s0 with
  | nil =>
    simp [hsz, Nat.mod_eq_of_lt hpos]
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hsz1 : (Keccak.feed s0 b).1.size = 25 := keccak_feed_size s0 hsz b
    have hsnd : (Keccak.feed s0 b).2 = if s0.2 + 1 = 136 then 0 else s0.2 + 1 := keccak_feed_snd s0 b
    have hpos1 : (Keccak.feed s0 b).2 < 136 := by rw [hsnd]; split <;> omega
    obtain ⟨h1, h2⟩ := ih (Keccak.feed s0 b) hsz1 hpos1
    refine ⟨h1, ?_⟩
    rw [h2, hsnd]
    split <;> omega

private theorem keccak_feed_foldl_props (acc : List (BitVec 8)) :
    (acc.foldl Keccak.feed Keccak.initial).1.size = 25 ∧
    (acc.foldl Keccak.feed Keccak.initial).2 = acc.length % 136 := by
  simpa [Keccak.initial] using keccak_feed_foldl_from_props Keccak.initial (by simp [Keccak.initial]) (by decide) acc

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

/-! ## 2. Memory & Lane Helpers -/

private theorem lanesAt_frame {mem1 mem2 base a lo hi}
    (hla : ProofShake256.LanesAt mem1 base a)
    (hf : MemEqOutside mem1 mem2 lo hi)
    (hdisj : hi ≤ base ∨ base + 200 ≤ lo) :
    ProofShake256.LanesAt mem2 base a := by
  rcases hla with ⟨hsz, hbound, hloads⟩
  have hszEq := hf.size_eq
  refine ⟨hsz, by omega, fun i hi25 => ?_⟩
  have hdisj' : base + 8 * i + 8 ≤ lo ∨ hi ≤ base + 8 * i := by
    rcases hdisj with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  rw [memLoad64LE_frame hf hdisj']
  exact hloads i hi25

private theorem lanesAt_frame2 {mem1 mem2 base a lo1 hi1 lo2 hi2}
    (hla : ProofShake256.LanesAt mem1 base a)
    (hf : MemEqOutside2 mem1 mem2 lo1 hi1 lo2 hi2)
    (hdisj1 : hi1 ≤ base ∨ base + 200 ≤ lo1)
    (hdisj2 : hi2 ≤ base ∨ base + 200 ≤ lo2) :
    ProofShake256.LanesAt mem2 base a := by
  rcases hla with ⟨hsz, hbound, hloads⟩
  have hszEq := hf.size_eq
  refine ⟨hsz, by omega, fun i hi25 => ?_⟩
  have h1 : base + 8 * i + 8 ≤ lo1 ∨ hi1 ≤ base + 8 * i := by
    rcases hdisj1 with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have h2 : base + 8 * i + 8 ≤ lo2 ∨ hi2 ≤ base + 8 * i := by
    rcases hdisj2 with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  rw [memLoad64LE_frame2 hf h1 h2]
  exact hloads i hi25

private theorem lanesAt_xorByte {mem mem' base a pos oldB b}
    (ha : ProofShake256.LanesAt mem base a)
    (hpos : pos < 136)
    (hload : memLoad8 mem (base + pos) = .ok oldB)
    (hstore : memStore8 mem (base + pos) (oldB ^^^ b) = .ok mem')
    (hfr : MemEqOutside mem mem' (base + pos) (base + pos + 1)) :
    ProofShake256.LanesAt mem' base (Keccak.xorByte a pos b) := by
  refine ⟨keccak_xorByte_size a ha.1 pos b, by rw [← hfr.size_eq]; exact ha.2.1, fun j hj => ?_⟩
  rw [keccak_xorByte_getElem a ha.1 pos (by omega) b j hj]
  by_cases hjp : j = pos / 8
  · simp only [hjp, ↓reduceIte]
    have hsplit : base + pos = base + 8 * (pos / 8) + pos % 8 := by omega
    rw [hsplit] at hload hstore
    exact memLoad64LE_xor_byte (by omega) (ha.2.2 (pos / 8) (by omega)) hload hstore
  · simp only [hjp, ↓reduceIte]
    rw [memLoad64LE_frame hfr (by omega)]
    exact ha.2.2 j hj

private theorem lanesAt_of_memCopy {m m' : Mem} {dst src : Nat} {a : Keccak.State}
    (hsrc : ProofShake256.LanesAt m src a)
    (hdst : dst + 200 ≤ m.size)
    (hsz : m'.size = m.size)
    (hrb : readBytes m' dst 200 = readBytes m src 200) :
    ProofShake256.LanesAt m' dst a := by
  refine ⟨hsrc.1, by omega, fun i hi => ?_⟩
  have hbyte : ∀ k < 8, memLoad8 m' (dst + 8 * i + k) = .ok ((a[i]! >>> (8 * k)).truncate 8) := by
    intro k hk
    let off := 8 * i + k
    have hoff : off < 200 := by omega
    have hsrcB : memLoad8 m (src + off) = .ok ((a[i]! >>> (8 * k)).truncate 8) := by
      have hsp : src + off = src + 8 * i + k := by omega
      rw [hsp]
      exact memLoad8_of_memLoad64LE hk (hsrc.2.2 i hi)
    let bs := readBytes m src 200
    have hbsLen : bs.length = 200 := by simp [bs, readBytes]
    have hmLoadSrc : memLoad8 m (src + off) = .ok (bs[off]'(by omega)) :=
      memLoad8_of_readBytes (by rw [hbsLen]; exact hsrc.2.1) (by rw [hbsLen]) (by omega)
    have hmLoadDst : memLoad8 m' (dst + off) = .ok (bs[off]'(by omega)) :=
      memLoad8_of_readBytes (by rw [hbsLen, hsz]; exact hdst) (by simpa [hbsLen, bs] using hrb) (by omega)
    have hspDst : dst + 8 * i + k = dst + off := by omega
    rw [hspDst, hmLoadDst, ← hmLoadSrc, hsrcB]
  exact memLoad64LE_of_bytes
    (by simpa using hbyte 0 (by omega))
    (by simpa using hbyte 1 (by omega))
    (by simpa using hbyte 2 (by omega))
    (by simpa using hbyte 3 (by omega))
    (by simpa using hbyte 4 (by omega))
    (by simpa using hbyte 5 (by omega))
    (by simpa using hbyte 6 (by omega))
    (by simpa using hbyte 7 (by omega))

private theorem step_memoryCopyNat {mod dst src len stk locs mem mem1 is out st' tr}
    (hdst : dst < 2 ^ 32) (hsrc : src < 2 ^ 32) (hlen : len < 2 ^ 32)
    (hcopy : memCopy mem dst src len = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod
      { stack := .i32 (BitVec.ofNat 32 len) :: .i32 (BitVec.ofNat 32 src) :: .i32 (BitVec.ofNat 32 dst) :: stk,
        locals := locs, mem := mem }
      (.memoryCopy :: is) out st' (.copy dst src len :: tr) := by
  have hcopy' : memCopy mem (BitVec.ofNat 32 dst).toNat (BitVec.ofNat 32 src).toNat (BitVec.ofNat 32 len).toNat = .ok mem1 := by
    rw [bv32_toNat_lt hdst, bv32_toNat_lt hsrc, bv32_toNat_lt hlen]; exact hcopy
  simpa [bv32_toNat_lt hdst, bv32_toNat_lt hsrc, bv32_toNat_lt hlen] using step_memoryCopy hcopy' h

/-! ## 3. Streaming State Predicate -/

/-- State invariant for streaming SHAKE256 in `slhDsaModule`.
`ADDR_STR_KECCAK_A` (200 bytes) holds the exact Keccak sponge state after absorbing `acc`
via `acc.foldl Spec.Keccak.feed Spec.Keccak.initial`, and `ADDR_STR_KECCAK_POS` (4 bytes)
holds `acc.length % 136`. -/
def Shake256StreamState (m : Mem) (acc : Spec.Bytes) : Prop :=
  262144 ≤ m.size ∧
  SlhConstantsOK m ∧
  acc.length < 2 ^ 58 ∧
  ProofShake256.LanesAt m ADDR_STR_KECCAK_A (acc.foldl Keccak.feed Keccak.initial).1 ∧
  memLoad32LE m ADDR_STR_KECCAK_POS = .ok (BitVec.ofNat 32 (acc.length % 136))

theorem Shake256StreamState.preserve {m m' : Mem} {acc : Spec.Bytes} {lo hi : Nat}
    (hst : Shake256StreamState m acc)
    (hfr : MemEqOutside m m' lo hi)
    (hconstLo : FULL_SCRATCH_BASE ≤ lo)
    (hdisj : hi ≤ ADDR_STR_KECCAK_A ∨ ADDR_STR_KECCAK_POS + 4 ≤ lo) :
    Shake256StreamState m' acc := by
  rcases hst with ⟨hsz, hconst, hlen, hlanes, hpos⟩
  have hszEq := hfr.size_eq
  refine ⟨by omega, hconst.preserve hfr hconstLo, hlen, ?_, ?_⟩
  · exact lanesAt_frame hlanes hfr (by
      rcases hdisj with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS] at h ⊢; omega))
  · rw [memLoad32LE_frame hfr (by
      rcases hdisj with h | h
      · exact Or.inr (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS] at h ⊢; omega)
      · exact Or.inl h)]
    exact hpos

theorem Shake256StreamState.preserve2 {m m' : Mem} {acc : Spec.Bytes} {lo1 hi1 lo2 hi2 : Nat}
    (hst : Shake256StreamState m acc)
    (hfr : MemEqOutside2 m m' lo1 hi1 lo2 hi2)
    (h1 : FULL_SCRATCH_BASE ≤ lo1) (h2 : FULL_SCRATCH_BASE ≤ lo2)
    (hdisj1 : hi1 ≤ ADDR_STR_KECCAK_A ∨ ADDR_STR_KECCAK_POS + 4 ≤ lo1)
    (hdisj2 : hi2 ≤ ADDR_STR_KECCAK_A ∨ ADDR_STR_KECCAK_POS + 4 ≤ lo2) :
    Shake256StreamState m' acc := by
  rcases hst with ⟨hsz, hconst, hlen, hlanes, hpos⟩
  have hszEq := hfr.size_eq
  refine ⟨by omega, hconst.preserve2 hfr h1 h2, hlen, ?_, ?_⟩
  · exact lanesAt_frame2 hlanes hfr
      (by rcases hdisj1 with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS] at h ⊢; omega))
      (by rcases hdisj2 with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS] at h ⊢; omega))
  · rw [memLoad32LE_frame2 hfr
      (by rcases hdisj1 with h | h
          · exact Or.inr (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS] at h ⊢; omega)
          · exact Or.inl h)
      (by rcases hdisj2 with h | h
          · exact Or.inr (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS] at h ⊢; omega)
          · exact Or.inl h)]
    exact hpos

/-! ## 4. Public Constant-Time Leak Traces -/

def shake256StreamInitTrace : List WasmLeak :=
  [.fill ADDR_STR_KECCAK_A 200, .store ADDR_STR_KECCAK_POS 4]

def shake256StreamUpdateIterTrace (pos0 ptr k : Nat) : List WasmLeak :=
  let p := (pos0 + k) % 136
  [.load (ADDR_STR_KECCAK_A + p) 1, .load (ptr + k) 1, .store (ADDR_STR_KECCAK_A + p) 1] ++
    if p + 1 = 136 then
      .br true :: .copy ADDR_KECCAK_A ADDR_STR_KECCAK_A 200 ::
        ProofShake256.keccakPermuteTrace ++
        [.copy ADDR_STR_KECCAK_A ADDR_KECCAK_A 200]
    else [.br false]

def shake256StreamUpdateTrace (pos0 ptr len : Nat) : List WasmLeak :=
  [.load ADDR_STR_KECCAK_POS 4] ++
  wasmForTrace len (shake256StreamUpdateIterTrace pos0 ptr) ++
  [.store ADDR_STR_KECCAK_POS 4]

def shake256StreamSqueezeIterTrace (outPtr k : Nat) : List WasmLeak :=
  let p := if k = 0 then 0 else ((k - 1) % 136) + 1
  (if p = 136 then .br true :: ProofShake256.keccakPermuteTrace else [.br false]) ++
    [.load (ADDR_KECCAK_A + (if p = 136 then 0 else p)) 1, .store (outPtr + k) 1]

def shake256StreamFinalTrace (pos0 outPtr outLen : Nat) : List WasmLeak :=
  [.load ADDR_STR_KECCAK_POS 4,
   .load (ADDR_STR_KECCAK_A + pos0) 1, .store (ADDR_STR_KECCAK_A + pos0) 1,
   .load (ADDR_STR_KECCAK_A + 135) 1, .store (ADDR_STR_KECCAK_A + 135) 1,
   .copy ADDR_KECCAK_A ADDR_STR_KECCAK_A 200] ++
  ProofShake256.keccakPermuteTrace ++
  wasmForTrace outLen (shake256StreamSqueezeIterTrace outPtr)

/-! ## 5. Function Lookups in `slhDsaModule` -/

private theorem shake256StreamInit_fn_lookup :
    slhDsaModule.funcs[FN_SHAKE256_STREAM_INIT]? = some fnShake256StreamInit := by
  simp [slhDsaModule, primitivesModule, FN_SHAKE256_STREAM_INIT]

private theorem shake256StreamUpdate_fn_lookup :
    slhDsaModule.funcs[FN_SHAKE256_STREAM_UPDATE]? = some fnShake256StreamUpdate := by
  simp [slhDsaModule, primitivesModule, FN_SHAKE256_STREAM_UPDATE]

private theorem shake256StreamFinal_fn_lookup :
    slhDsaModule.funcs[FN_SHAKE256_STREAM_FINAL]? = some fnShake256StreamFinal := by
  simp [slhDsaModule, primitivesModule, FN_SHAKE256_STREAM_FINAL]

/-! ## 6. `FN_SHAKE256_STREAM_INIT` Verified -/

theorem fnShake256StreamInit_verified (m : Mem)
    (hsz : 262144 ≤ m.size)
    (hconst : SlhConstantsOK m) :
    ∃ m',
      (∀ stk locs, Steps slhDsaModule
        { stack := stk, locals := locs, mem := m }
        [.call FN_SHAKE256_STREAM_INIT] .normal
        { stack := stk, locals := locs, mem := m' }
        shake256StreamInitTrace) ∧
      Shake256StreamState m' [] ∧
      m'.size = m.size ∧
      MemEqOutside m m' ADDR_STR_KECCAK_A (ADDR_STR_KECCAK_POS + 4) := by
  obtain ⟨m1, hfill, hsz1, hfr1, hzero1⟩ :=
    memFill_ok (m := m) (dst := ADDR_STR_KECCAK_A) (b := 0#8) (len := 200)
      (by simp [ADDR_STR_KECCAK_A]; omega)
  obtain ⟨m2, hstPos, hsz2, hfr2, hloadPos⟩ :=
    memStore32LE_ok (m := m1) (addr := ADDR_STR_KECCAK_POS) (v := 0#32)
      (by simp [ADDR_STR_KECCAK_POS]; omega)
  have hfr : MemEqOutside m m2 ADDR_STR_KECCAK_A (ADDR_STR_KECCAK_POS + 4) :=
    memEqOutside_trans
      (memEqOutside_mono (by omega) (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS]) hfr1)
      (memEqOutside_mono (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS]) (by omega) hfr2)
  have hlanes1 : ProofShake256.LanesAt m1 ADDR_STR_KECCAK_A Keccak.initial.1 := by
    refine ⟨by simp [Keccak.initial], by simp [ADDR_STR_KECCAK_A]; omega, fun j hj => ?_⟩
    have hz : ∀ k < 8, memLoad8 m1 (ADDR_STR_KECCAK_A + 8 * j + k) = .ok 0#8 := fun k hk =>
      hzero1 (ADDR_STR_KECCAK_A + 8 * j + k) (by omega) (by omega)
    have h64 := memLoad64LE_of_bytes (v := 0#64)
      (by simpa using hz 0 (by omega)) (by simpa using hz 1 (by omega))
      (by simpa using hz 2 (by omega)) (by simpa using hz 3 (by omega))
      (by simpa using hz 4 (by omega)) (by simpa using hz 5 (by omega))
      (by simpa using hz 6 (by omega)) (by simpa using hz 7 (by omega))
    rw [h64]
    have hget : Keccak.initial.1[j]! = 0#64 := by
      rw [getElem!_pos _ j (by simp [Keccak.initial, hj])]; simp [Keccak.initial]
    rw [hget]
  have hlanes2 : ProofShake256.LanesAt m2 ADDR_STR_KECCAK_A Keccak.initial.1 :=
    lanesAt_frame hlanes1 hfr2 (Or.inr (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS]))
  have hbody : Steps slhDsaModule
      { stack := [], locals := (([] : List Val) ++ fnShake256StreamInit.locals.map defaultVal).toArray, mem := m }
      fnShake256StreamInit.body .normal
      { stack := [], locals := (([] : List Val) ++ fnShake256StreamInit.locals.map defaultVal).toArray, mem := m2 }
      shake256StreamInitTrace := by
    unfold fnShake256StreamInit shake256StreamInitTrace
    dsimp only
    apply step_u32; apply step_u32; apply step_u32
    apply step_memFillNat (by simp [ADDR_STR_KECCAK_A]) (by decide) hfill
    apply step_u32; apply step_u32
    exact step_i32Store0 (by simp [ADDR_STR_KECCAK_POS]) hstPos (steps_nil _ _)
  refine ⟨m2, ?_, ?_, by omega, hfr⟩
  · intro stk locs
    exact steps_call_void (args := []) shake256StreamInit_fn_lookup rfl rfl rfl (Or.inl rfl) hbody
  · refine ⟨by omega, hconst.preserve hfr (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]), by decide, ?_, ?_⟩
    · simpa using hlanes2
    · simpa using hloadPos

/-! ## 7. `FN_SHAKE256_STREAM_UPDATE` Verified -/

theorem fnShake256StreamUpdate_verified (ptr len : Nat) (m : Mem) (acc chunk : Spec.Bytes)
    (hst : Shake256StreamState m acc)
    (hptrMem : ptr + len ≤ m.size)
    (hptr32 : ptr + len < 2 ^ 32)
    (hdisjScratch : ptr + len ≤ FULL_SCRATCH_BASE ∨ 16384 ≤ ptr)
    (hdisjStream : ptr + len ≤ ADDR_STR_KECCAK_A ∨ ADDR_STR_KECCAK_POS + 4 ≤ ptr)
    (haccLen : acc.length + len < 2 ^ 58)
    (hchunkBytes : readBytes m ptr len = chunk) :
    ∃ m',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 len) :: .i32 (BitVec.ofNat 32 ptr) :: stk,
          locals := locs, mem := m }
        [.call FN_SHAKE256_STREAM_UPDATE] .normal
        { stack := stk, locals := locs, mem := m' }
        (shake256StreamUpdateTrace (acc.length % 136) ptr len)) ∧
      Shake256StreamState m' (acc ++ chunk) ∧
      m'.size = m.size ∧
      MemEqOutside2 m m' FULL_SCRATCH_BASE 16384 ADDR_STR_KECCAK_A (ADDR_STR_KECCAK_POS + 4) := by
  rcases hst with ⟨hmSz, hconst, _, hlanes0, hposLoad0⟩
  have hchunkLen : chunk.length = len := by rw [← hchunkBytes]; simp [readBytes]
  let pos0 := acc.length % 136
  have hpos0Lt : pos0 < 136 := Nat.mod_lt acc.length (by omega)
  let initArgs : List Val := [.i32 (BitVec.ofNat 32 ptr), .i32 (BitVec.ofNat 32 len)]
  let initLocs : Array Val := (initArgs ++ fnShake256StreamUpdate.locals.map defaultVal).toArray
  have hinitSz : initLocs.size = 4 := rfl
  let locs1 := initLocs.set! 3 (.i32 (BitVec.ofNat 32 pos0))
  have hpre : Steps slhDsaModule { stack := [], locals := initLocs, mem := m }
      [u32 ADDR_STR_KECCAK_POS, .i32Load 0, .localSet 3]
      .normal { stack := [], locals := locs1, mem := m } [.load ADDR_STR_KECCAK_POS 4] := by
    apply step_u32
    apply step_i32Load0 (by simp [ADDR_STR_KECCAK_POS]) hposLoad0
    exact step_localSet (by rw [hinitSz]; omega) (steps_nil _ _)
  let s0 : Keccak.State × Nat := acc.foldl Keccak.feed Keccak.initial
  have hs0Props : s0.1.size = 25 ∧ s0.2 = pos0 := keccak_feed_foldl_props acc
  let absState (k : Nat) : Keccak.State × Nat := (chunk.take k).foldl Keccak.feed s0
  let Inv : Nat → Array Val → Mem → Prop := fun k locs mem =>
    locs[0]? = some (.i32 (BitVec.ofNat 32 ptr)) ∧
    locs[1]? = some (.i32 (BitVec.ofNat 32 len)) ∧
    locs[3]? = some (.i32 (BitVec.ofNat 32 ((pos0 + k) % 136))) ∧
    MemEqOutside2 m mem FULL_SCRATCH_BASE 16384 ADDR_STR_KECCAK_A (ADDR_STR_KECCAK_POS + 4) ∧
    ProofShake256.LanesAt mem ADDR_STR_KECCAK_A (absState k).1
  obtain ⟨locs2, m2, hloop, hsz2, _, hinv2⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 2) (n := len) (nLocals := 4)
      (stk := []) (locs := locs1) (mem := m)
      (by omega) (by decide) (shake256StreamUpdateIterTrace pos0 ptr) Inv
      (fun k _ locs mem hinv _ => steps_bound_local _ _ _ _ _ _ hinv.2.1)
      (fun k hk locs mem hinv hsize hloc2 => by
        rcases hinv with ⟨hl0, hl1, hl3, hfr, hlanes⟩
        have hconstM : SlhConstantsOK mem :=
          hconst.preserve2 hfr (Nat.le_refl _) (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A])
        have hmemSz : mem.size = m.size := hfr.size_eq.symm
        let p := (pos0 + k) % 136
        have hpLt : p < 136 := Nat.mod_lt (pos0 + k) (by omega)
        have hstProps : (absState k).1.size = 25 ∧ (absState k).2 = p := by
          have hp := keccak_feed_foldl_from_props s0 hs0Props.1 (by rw [hs0Props.2]; exact hpos0Lt) (chunk.take k)
          have htk : (chunk.take k).length = k := by simp [hchunkLen, Nat.min_eq_left (by omega : k ≤ len)]
          rw [hs0Props.2, htk] at hp
          exact hp
        have hbyte : memLoad8 mem (ptr + k) = .ok chunk[k]! := by
          have hd1 : ptr + k < FULL_SCRATCH_BASE ∨ 16384 ≤ ptr + k := by
            rcases hdisjScratch with h | h <;> omega
          have hd2 : ptr + k < ADDR_STR_KECCAK_A ∨ ADDR_STR_KECCAK_POS + 4 ≤ ptr + k := by
            rcases hdisjStream with h | h <;> omega
          have heqByte : memLoad8 mem (ptr + k) = memLoad8 m (ptr + k) := by
            unfold memLoad8
            have hlt1 : ptr + k < m.size := by omega
            have hlt2 : ptr + k < mem.size := by omega
            simp only [hlt1, hlt2, ↓reduceDIte]
            congr 1
            exact (hfr.eq_out (ptr + k) hd1 hd2 hlt1 hlt2).symm
          rw [heqByte]
          have hrb := memLoad8_of_readBytes (by rw [hchunkLen]; exact hptrMem)
            (by simpa [hchunkLen] using hchunkBytes) (show k < chunk.length by omega)
          simpa [getElem!_pos chunk k (by omega)] using hrb
        have hOldLoad : memLoad8 mem (ADDR_STR_KECCAK_A + p) =
            .ok (((absState k).1[p / 8]! >>> (8 * (p % 8))).truncate 8) := by
          have hsp : ADDR_STR_KECCAK_A + p = ADDR_STR_KECCAK_A + 8 * (p / 8) + p % 8 := by omega
          rw [hsp]
          exact memLoad8_of_memLoad64LE (by omega) (hlanes.2.2 (p / 8) (by omega))
        let oldB := ((absState k).1[p / 8]! >>> (8 * (p % 8))).truncate 8
        have hstBound : ADDR_STR_KECCAK_A + p < mem.size := by
          simp [ADDR_STR_KECCAK_A]; omega
        obtain ⟨mXor, hstoreXor, hszXor, hfrXor, _⟩ :=
          memStore8_ok (m := mem) (addr := ADDR_STR_KECCAK_A + p) (b := oldB ^^^ chunk[k]!) hstBound
        have hlanesXor : ProofShake256.LanesAt mXor ADDR_STR_KECCAK_A (Keccak.xorByte (absState k).1 p chunk[k]!) :=
          lanesAt_xorByte hlanes hpLt hOldLoad hstoreXor hfrXor
        have hfrXorStr : MemEqOutside mem mXor ADDR_STR_KECCAK_A (ADDR_STR_KECCAK_POS + 4) :=
          memEqOutside_mono (by omega) (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS]; omega) hfrXor
        have hfrXor2 : MemEqOutside2 m mXor FULL_SCRATCH_BASE 16384 ADDR_STR_KECCAK_A (ADDR_STR_KECCAK_POS + 4) :=
          memEqOutside2_trans hfr (memEqOutside_to_2_right hfrXorStr)
        let locsT := locs.set! 3 (.i32 (BitVec.ofNat 32 (p + 1)))
        have hstepPre : Steps slhDsaModule { stack := [], locals := locs, mem := mem }
            [u32 ADDR_STR_KECCAK_A, .localGet 3, .i32Add,
             u32 ADDR_STR_KECCAK_A, .localGet 3, .i32Add, .i32Load8U 0,
             .localGet 0, .localGet 2, .i32Add, .i32Load8U 0, .i32Xor, .i32Store8 0,
             .localGet 3, u32 1, .i32Add, .localTee 3,
             u32 136, .i32Eq]
            .normal
            { stack := [.i32 (if BitVec.ofNat 32 (p + 1) == BitVec.ofNat 32 136 then 1#32 else 0#32)],
              locals := locsT, mem := mXor }
            [.load (ADDR_STR_KECCAK_A + p) 1, .load (ptr + k) 1, .store (ADDR_STR_KECCAK_A + p) 1] := by
          apply steps_addrAddConst (k := p) hl3
          apply steps_addrAddConst (k := p) hl3
          apply step_i32Load8U0 (by simp [ADDR_STR_KECCAK_A]; omega) hOldLoad
          apply steps_addrAddLoc (pVal := ptr) (iVal := k) hl0 hloc2
          apply step_i32Load8U0 (by omega) hbyte
          apply step_i32Xor
          apply step_i32Store80 (by simp [ADDR_STR_KECCAK_A]; omega)
            (by rw [xor_zext32_trunc8]; exact hstoreXor)
          apply step_localGet hl3; apply step_u32; apply step_i32Add; rw [bv32_add]
          apply step_localTee (by omega)
          apply step_u32; apply step_i32Eq
          exact steps_nil _ _
        have hstepNext : absState (k + 1) = Keccak.feed (absState k) chunk[k]! := by
          simp only [absState]
          rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons, List.foldl_nil]
          congr 1; exact (getElem!_pos chunk k (by omega)).symm
        by_cases h136 : p + 1 = 136
        · have heqBv : (BitVec.ofNat 32 (p + 1) == BitVec.ofNat 32 136) = true := by simp [h136]
          -- Copy ADDR_STR_KECCAK_A -> ADDR_KECCAK_A
          obtain ⟨mCp1, hcp1, hszCp1, hfrCp1, hrbCp1⟩ :=
            memCopy_ok (m := mXor) (dst := ADDR_KECCAK_A) (src := ADDR_STR_KECCAK_A) (len := 200)
              (by simp [ADDR_STR_KECCAK_A]; omega) (by simp [ADDR_KECCAK_A]; omega)
          have hlanesCp1 : ProofShake256.LanesAt mCp1 ADDR_KECCAK_A (Keccak.xorByte (absState k).1 p chunk[k]!) :=
            lanesAt_of_memCopy hlanesXor (by simp [ADDR_KECCAK_A]; omega) hszCp1 hrbCp1
          have hfrCp1S : MemEqOutside mXor mCp1 FULL_SCRATCH_BASE 16384 :=
            memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_KECCAK_A]) (by simp [ADDR_KECCAK_A]) hfrCp1
          have hconstCp1 : ConstantsOK mCp1 :=
            (hconst.preserve2 (memEqOutside2_trans hfrXor2 (memEqOutside_to_2_left hfrCp1S))
              (Nat.le_refl _) (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A])).1
          -- Permute at ADDR_KECCAK_A
          obtain ⟨mPerm, hcallPerm, hlanesPerm, hszPerm, hfrPerm⟩ :=
            slh_keccak_permute mCp1 (Keccak.xorByte (absState k).1 p chunk[k]!)
              hlanesCp1.1 hconstCp1 hlanesCp1.2.2
          have hlanesPermAt : ProofShake256.LanesAt mPerm ADDR_KECCAK_A
              (Keccak.permute (Keccak.xorByte (absState k).1 p chunk[k]!)) :=
            ⟨keccak_permute_size _ hlanesCp1.1, by simp [ADDR_KECCAK_A]; omega, hlanesPerm⟩
          have hfrPermS : MemEqOutside mCp1 mPerm FULL_SCRATCH_BASE 16384 :=
            memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_KECCAK_A])
              (by simp [ADDR_KECCAK_D]) hfrPerm
          -- Copy ADDR_KECCAK_A -> ADDR_STR_KECCAK_A
          obtain ⟨mCp2, hcp2, hszCp2, hfrCp2, hrbCp2⟩ :=
            memCopy_ok (m := mPerm) (dst := ADDR_STR_KECCAK_A) (src := ADDR_KECCAK_A) (len := 200)
              (by simp [ADDR_KECCAK_A]; omega) (by simp [ADDR_STR_KECCAK_A]; omega)
          have hlanesCp2 : ProofShake256.LanesAt mCp2 ADDR_STR_KECCAK_A
              (Keccak.permute (Keccak.xorByte (absState k).1 p chunk[k]!)) :=
            lanesAt_of_memCopy hlanesPermAt (by simp [ADDR_STR_KECCAK_A]; omega) hszCp2 hrbCp2
          have hfrCp2Str : MemEqOutside mPerm mCp2 ADDR_STR_KECCAK_A (ADDR_STR_KECCAK_POS + 4) :=
            memEqOutside_mono (by omega) (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS]) hfrCp2
          have hfrTotal : MemEqOutside2 m mCp2 FULL_SCRATCH_BASE 16384 ADDR_STR_KECCAK_A (ADDR_STR_KECCAK_POS + 4) :=
            memEqOutside2_trans hfrXor2 <|
            memEqOutside2_trans (memEqOutside_to_2_left (memEqOutside_trans hfrCp1S hfrPermS))
              (memEqOutside_to_2_right hfrCp2Str)
          let locsNext := locsT.set! 3 (.i32 0#32)
          have hif : Steps slhDsaModule
              { stack := [.i32 1#32], locals := locsT, mem := mXor }
              [.ifElse [
                u32 ADDR_KECCAK_A, u32 ADDR_STR_KECCAK_A, u32 200, .memoryCopy,
                .call FN_KECCAK_PERMUTE,
                u32 ADDR_STR_KECCAK_A, u32 ADDR_KECCAK_A, u32 200, .memoryCopy,
                u32 0, .localSet 3
              ] []]
              .normal { stack := [], locals := locsNext, mem := mCp2 }
              (.br true :: .copy ADDR_KECCAK_A ADDR_STR_KECCAK_A 200 ::
                ProofShake256.keccakPermuteTrace ++ [.copy ADDR_STR_KECCAK_A ADDR_KECCAK_A 200]) := by
            apply steps_if_true_normal (by decide)
            have hs1 : Steps slhDsaModule { stack := [], locals := locsT, mem := mXor }
                [u32 ADDR_KECCAK_A, u32 ADDR_STR_KECCAK_A, u32 200, .memoryCopy]
                .normal { stack := [], locals := locsT, mem := mCp1 }
                [.copy ADDR_KECCAK_A ADDR_STR_KECCAK_A 200] := by
              apply step_u32; apply step_u32; apply step_u32
              exact step_memoryCopyNat (by simp [ADDR_KECCAK_A]) (by simp [ADDR_STR_KECCAK_A]) (by decide) hcp1 (steps_nil _ _)
            have hs2 := hcallPerm [] locsT
            have hs3 : Steps slhDsaModule { stack := [], locals := locsT, mem := mPerm }
                [u32 ADDR_STR_KECCAK_A, u32 ADDR_KECCAK_A, u32 200, .memoryCopy, u32 0, .localSet 3]
                .normal { stack := [], locals := locsNext, mem := mCp2 }
                [.copy ADDR_STR_KECCAK_A ADDR_KECCAK_A 200] := by
              apply step_u32; apply step_u32; apply step_u32
              apply step_memoryCopyNat (by simp [ADDR_STR_KECCAK_A]) (by simp [ADDR_KECCAK_A]) (by decide) hcp2
              apply step_u32
              exact step_localSet (by simp [locsT, hsize]) (steps_nil _ _)
            simpa [List.append_assoc] using steps_append (steps_append hs1 hs2) hs3
          rw [heqBv] at hstepPre; simp only [↓reduceIte] at hstepPre
          have hall := steps_append hstepPre hif
          refine ⟨locsNext, mCp2, by simpa [shake256StreamUpdateIterTrace, p, h136] using hall,
            by simp [locsNext, locsT, hsize],
            by simp only [locsNext, locsT]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hloc2, ?_⟩
          refine ⟨?_, ?_, ?_, hfrTotal, ?_⟩
          · simp only [locsNext, locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl0
          · simp only [locsNext, locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl1
          · rw [getElem?_set!_ne (by omega)]
            have hmod : (pos0 + (k + 1)) % 136 = 0 := by omega
            rw [hmod]; simp [locsNext, locsT, hsize]
          · have hfeedEq : (absState (k + 1)).1 = Keccak.permute (Keccak.xorByte (absState k).1 p chunk[k]!) := by
              rw [hstepNext]; unfold Keccak.feed; rw [hstProps.2]; simp [p, h136]
            rw [hfeedEq]; exact hlanesCp2
        · have hneBv : (BitVec.ofNat 32 (p + 1) == BitVec.ofNat 32 136) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq
            have htn := congrArg BitVec.toNat heq
            rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)] at htn
            omega
          have hif : Steps slhDsaModule
              { stack := [.i32 0#32], locals := locsT, mem := mXor }
              [.ifElse [
                u32 ADDR_KECCAK_A, u32 ADDR_STR_KECCAK_A, u32 200, .memoryCopy,
                .call FN_KECCAK_PERMUTE,
                u32 ADDR_STR_KECCAK_A, u32 ADDR_KECCAK_A, u32 200, .memoryCopy,
                u32 0, .localSet 3
              ] []]
              .normal { stack := [], locals := locsT, mem := mXor } [.br false] :=
            steps_if_false_normal (steps_nil _ _)
          rw [hneBv] at hstepPre; simp only [Bool.false_eq_true, ↓reduceIte] at hstepPre
          have hall := steps_append hstepPre hif
          refine ⟨locsT, mXor, by simpa [shake256StreamUpdateIterTrace, p, h136] using hall,
            by simp [locsT, hsize],
            by rw [getElem?_set!_ne (by omega)]; exact hloc2, ?_⟩
          refine ⟨?_, ?_, ?_, hfrXor2, ?_⟩
          · simp only [locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl0
          · simp only [locsT]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl1
          · rw [getElem?_set!_ne (by omega)]
            have hmod : (pos0 + (k + 1)) % 136 = p + 1 := by omega
            rw [hmod]; simp [locsT, hsize]
          · have hfeedEq : (absState (k + 1)).1 = Keccak.xorByte (absState k).1 p chunk[k]! := by
              rw [hstepNext]; unfold Keccak.feed; rw [hstProps.2]; simp [p, h136]
            rw [hfeedEq]; exact hlanesXor)
      (by simp [locs1, hinitSz])
      ⟨by simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl,
       by simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl,
       by simp only [locs1]; rw [getElem?_set!_ne (by omega)]; simpa [Nat.mod_eq_of_lt hpos0Lt] using (getElem?_set!_eq (a := initLocs) (i := 3) (v := .i32 (BitVec.ofNat 32 pos0)) (by omega)),
       memEqOutside2_refl m _ _ _ _,
       by simpa [absState, s0] using hlanes0⟩
  rcases hinv2 with ⟨_, _, hl2_3, hfr2, hlanes2⟩
  have hposMod : (pos0 + len) % 136 = (acc ++ chunk).length % 136 := by
    simp only [pos0, List.length_append, hchunkLen]
    omega
  rw [hposMod] at hl2_3
  have hszM2 : m2.size = m.size := hfr2.size_eq.symm
  obtain ⟨m3, hstPos3, hsz3, hfr3, hloadPos3⟩ :=
    memStore32LE_ok (m := m2) (addr := ADDR_STR_KECCAK_POS)
      (v := BitVec.ofNat 32 ((acc ++ chunk).length % 136))
      (by simp [ADDR_STR_KECCAK_POS]; omega)
  have hpost : Steps slhDsaModule { stack := [], locals := locs2, mem := m2 }
      [u32 ADDR_STR_KECCAK_POS, .localGet 3, .i32Store 0]
      .normal { stack := [], locals := locs2, mem := m3 } [.store ADDR_STR_KECCAK_POS 4] := by
    apply step_u32
    apply step_localGet hl2_3
    exact step_i32Store0 (by simp [ADDR_STR_KECCAK_POS]) hstPos3 (steps_nil _ _)
  have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := m }
      fnShake256StreamUpdate.body .normal { stack := [], locals := locs2, mem := m3 }
      (shake256StreamUpdateTrace pos0 ptr len) := by
    unfold fnShake256StreamUpdate shake256StreamUpdateTrace
    dsimp only
    exact steps_append (steps_append hpre hloop) hpost
  have hfrFinal : MemEqOutside2 m m3 FULL_SCRATCH_BASE 16384 ADDR_STR_KECCAK_A (ADDR_STR_KECCAK_POS + 4) :=
    memEqOutside2_trans hfr2
      (memEqOutside_to_2_right (memEqOutside_mono (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS]) (by omega) hfr3))
  have hlanes3 : ProofShake256.LanesAt m3 ADDR_STR_KECCAK_A ((acc ++ chunk).foldl Keccak.feed Keccak.initial).1 := by
    have heq : absState len = (acc ++ chunk).foldl Keccak.feed Keccak.initial := by
      simp [absState, s0, ← hchunkLen, List.foldl_append]
    rw [← heq]
    exact lanesAt_frame hlanes2 hfr3 (Or.inr (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS]))
  refine ⟨m3, ?_, ?_, by omega, hfrFinal⟩
  · intro stk locs
    exact steps_call_void (args := initArgs) shake256StreamUpdate_fn_lookup rfl rfl rfl (Or.inl rfl) hbody
  · refine ⟨by omega,
      hconst.preserve2 hfrFinal (Nat.le_refl _) (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]),
      by simp [List.length_append, hchunkLen]; omega,
      hlanes3, hloadPos3⟩

/-! ## 8. `FN_SHAKE256_STREAM_FINAL` Verified -/

theorem fnShake256StreamFinal_verified (outPtr outLen : Nat) (m : Mem) (acc : Spec.Bytes)
    (hst : Shake256StreamState m acc)
    (houtBase : ADDR_STR_KECCAK_POS + 4 ≤ outPtr)
    (houtMem : outPtr + outLen ≤ m.size)
    (hout32 : outPtr + outLen < 2 ^ 32) :
    ∃ m',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outLen) :: .i32 (BitVec.ofNat 32 outPtr) :: stk,
          locals := locs, mem := m }
        [.call FN_SHAKE256_STREAM_FINAL] .normal
        { stack := stk, locals := locs, mem := m' }
        (shake256StreamFinalTrace (acc.length % 136) outPtr outLen)) ∧
      readBytes m' outPtr outLen = Spec.shake256 acc outLen ∧
      SlhConstantsOK m' ∧
      m'.size = m.size ∧
      MemEqOutside2 m m' FULL_SCRATCH_BASE (ADDR_STR_KECCAK_POS + 4) outPtr (outPtr + outLen) := by
  rcases hst with ⟨hmSz, hconst, _, hlanes0, hposLoad0⟩
  let pos0 := acc.length % 136
  have hpos0Lt : pos0 < 136 := Nat.mod_lt acc.length (by omega)
  let s0 : Keccak.State × Nat := acc.foldl Keccak.feed Keccak.initial
  have hs0Props : s0.1.size = 25 ∧ s0.2 = pos0 := keccak_feed_foldl_props acc
  let initArgs : List Val := [.i32 (BitVec.ofNat 32 outPtr), .i32 (BitVec.ofNat 32 outLen)]
  let initLocs : Array Val := (initArgs ++ fnShake256StreamFinal.locals.map defaultVal).toArray
  have hinitSz : initLocs.size = 4 := rfl
  let locs1 := initLocs.set! 2 (.i32 (BitVec.ofNat 32 pos0))
  -- Step 1: XOR 0x1F at ADDR_STR_KECCAK_A + pos0
  have hOld1F : memLoad8 m (ADDR_STR_KECCAK_A + pos0) =
      .ok ((s0.1[pos0 / 8]! >>> (8 * (pos0 % 8))).truncate 8) := by
    have hsp : ADDR_STR_KECCAK_A + pos0 = ADDR_STR_KECCAK_A + 8 * (pos0 / 8) + pos0 % 8 := by omega
    rw [hsp]
    exact memLoad8_of_memLoad64LE (by omega) (hlanes0.2.2 (pos0 / 8) (by omega))
  let old1F := (s0.1[pos0 / 8]! >>> (8 * (pos0 % 8))).truncate 8
  obtain ⟨m1a, hst1a, hsz1a, hfr1a, _⟩ :=
    memStore8_ok (m := m) (addr := ADDR_STR_KECCAK_A + pos0) (b := old1F ^^^ BitVec.ofNat 8 0x1F)
      (by simp [ADDR_STR_KECCAK_A]; omega)
  have hlanes1a : ProofShake256.LanesAt m1a ADDR_STR_KECCAK_A (Keccak.xorByte s0.1 pos0 0x1F#8) :=
    lanesAt_xorByte hlanes0 hpos0Lt hOld1F hst1a hfr1a
  -- Step 2: XOR 0x80 at ADDR_STR_KECCAK_A + 135
  have hOld80 : memLoad8 m1a (ADDR_STR_KECCAK_A + 135) =
      .ok (((Keccak.xorByte s0.1 pos0 0x1F#8)[135 / 8]! >>> (8 * (135 % 8))).truncate 8) := by
    have hsp : ADDR_STR_KECCAK_A + 135 = ADDR_STR_KECCAK_A + 8 * (135 / 8) + 135 % 8 := by omega
    rw [hsp]
    exact memLoad8_of_memLoad64LE (by omega) (hlanes1a.2.2 (135 / 8) (by omega))
  let old80 := ((Keccak.xorByte s0.1 pos0 0x1F#8)[135 / 8]! >>> (8 * (135 % 8))).truncate 8
  obtain ⟨m1b, hst1b, hsz1b, hfr1b, _⟩ :=
    memStore8_ok (m := m1a) (addr := ADDR_STR_KECCAK_A + 135) (b := old80 ^^^ BitVec.ofNat 8 0x80)
      (by simp [ADDR_STR_KECCAK_A]; omega)
  have hlanes1b : ProofShake256.LanesAt m1b ADDR_STR_KECCAK_A
      (Keccak.xorByte (Keccak.xorByte s0.1 pos0 0x1F#8) 135 0x80#8) :=
    lanesAt_xorByte hlanes1a (by decide) hOld80 hst1b hfr1b
  -- Step 3: Copy ADDR_STR_KECCAK_A -> ADDR_KECCAK_A
  obtain ⟨m1c, hcp1c, hsz1c, hfr1c, hrb1c⟩ :=
    memCopy_ok (m := m1b) (dst := ADDR_KECCAK_A) (src := ADDR_STR_KECCAK_A) (len := 200)
      (by simp [ADDR_STR_KECCAK_A]; omega) (by simp [ADDR_KECCAK_A]; omega)
  have hlanes1c : ProofShake256.LanesAt m1c ADDR_KECCAK_A
      (Keccak.xorByte (Keccak.xorByte s0.1 pos0 0x1F#8) 135 0x80#8) :=
    lanesAt_of_memCopy hlanes1b (by simp [ADDR_KECCAK_A]; omega) hsz1c hrb1c
  have hfr0_1c : MemEqOutside m m1c FULL_SCRATCH_BASE (ADDR_STR_KECCAK_POS + 4) :=
    memEqOutside_trans
      (memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]; omega)
        (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS]; omega) hfr1a) <|
    memEqOutside_trans
      (memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A])
        (by simp [ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS]) hfr1b)
      (memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_KECCAK_A])
        (by simp [ADDR_KECCAK_A, ADDR_STR_KECCAK_POS]) hfr1c)
  have hconst1c : ConstantsOK m1c := (hconst.preserve hfr0_1c (Nat.le_refl _)).1
  -- Step 4: Permute at ADDR_KECCAK_A
  obtain ⟨m2, hcallFin, hlanesFin, hsz2, hfrFin⟩ :=
    slh_keccak_permute m1c _ hlanes1c.1 hconst1c hlanes1c.2.2
  let aFinal : Keccak.State := Keccak.finalize s0
  have hFinalEq : Keccak.permute (Keccak.xorByte (Keccak.xorByte s0.1 pos0 0x1F#8) 135 0x80#8) = aFinal := by
    simp only [aFinal, Keccak.finalize, hs0Props.2]; rfl
  have hlanes2 : ProofShake256.LanesAt m2 ADDR_KECCAK_A aFinal := by
    rw [← hFinalEq]
    exact ⟨keccak_permute_size _ hlanes1c.1, by simp [ADDR_KECCAK_A]; omega, hlanesFin⟩
  have hfr0_2 : MemEqOutside m m2 FULL_SCRATCH_BASE (ADDR_STR_KECCAK_POS + 4) :=
    memEqOutside_trans hfr0_1c
      (memEqOutside_mono (by simp [FULL_SCRATCH_BASE, ADDR_KECCAK_A])
        (by simp [ADDR_KECCAK_D, ADDR_STR_KECCAK_POS]) hfrFin)
  let locs2 := locs1.set! 2 (.i32 0#32)
  have hl1_2 : locs1[2]? = some (.i32 (BitVec.ofNat 32 pos0)) := by
    simpa [locs1] using getElem?_set!_eq (a := initLocs) (i := 2) (v := .i32 (BitVec.ofNat 32 pos0)) (by omega)
  have hstepsPreA : Steps slhDsaModule { stack := [], locals := initLocs, mem := m }
      [u32 ADDR_STR_KECCAK_POS, .i32Load 0, .localSet 2,
       u32 ADDR_STR_KECCAK_A, .localGet 2, .i32Add,
       u32 ADDR_STR_KECCAK_A, .localGet 2, .i32Add, .i32Load8U 0, u32 0x1F, .i32Xor, .i32Store8 0,
       u32 (ADDR_STR_KECCAK_A + 135),
       u32 (ADDR_STR_KECCAK_A + 135), .i32Load8U 0, u32 0x80, .i32Xor, .i32Store8 0,
       u32 ADDR_KECCAK_A, u32 ADDR_STR_KECCAK_A, u32 200, .memoryCopy]
      .normal { stack := [], locals := locs1, mem := m1c }
      [.load ADDR_STR_KECCAK_POS 4,
       .load (ADDR_STR_KECCAK_A + pos0) 1, .store (ADDR_STR_KECCAK_A + pos0) 1,
       .load (ADDR_STR_KECCAK_A + 135) 1, .store (ADDR_STR_KECCAK_A + 135) 1,
       .copy ADDR_KECCAK_A ADDR_STR_KECCAK_A 200] := by
    apply step_u32
    apply step_i32Load0 (by simp [ADDR_STR_KECCAK_POS]) hposLoad0
    apply step_localSet (by rw [hinitSz]; omega)
    apply steps_addrAddConst (k := pos0) hl1_2
    apply steps_addrAddConst (k := pos0) hl1_2
    apply step_i32Load8U0 (by simp [ADDR_STR_KECCAK_A]; omega) hOld1F
    apply step_u32; apply step_i32Xor
    apply step_i32Store80 (by simp [ADDR_STR_KECCAK_A]; omega)
      (by rw [xor_zext32_nat_trunc8 old1F 0x1F (by decide)]; exact hst1a)
    apply step_u32; apply step_u32
    apply step_i32Load8U0 (by simp [ADDR_STR_KECCAK_A]) hOld80
    apply step_u32; apply step_i32Xor
    apply step_i32Store80 (by simp [ADDR_STR_KECCAK_A])
      (by rw [xor_zext32_nat_trunc8 old80 0x80 (by decide)]; exact hst1b)
    apply step_u32; apply step_u32; apply step_u32
    exact step_memoryCopyNat (by simp [ADDR_KECCAK_A]) (by simp [ADDR_STR_KECCAK_A]) (by decide) hcp1c (steps_nil _ _)
  have hstepsPre : Steps slhDsaModule { stack := [], locals := initLocs, mem := m }
      [u32 ADDR_STR_KECCAK_POS, .i32Load 0, .localSet 2,
       u32 ADDR_STR_KECCAK_A, .localGet 2, .i32Add,
       u32 ADDR_STR_KECCAK_A, .localGet 2, .i32Add, .i32Load8U 0, u32 0x1F, .i32Xor, .i32Store8 0,
       u32 (ADDR_STR_KECCAK_A + 135),
       u32 (ADDR_STR_KECCAK_A + 135), .i32Load8U 0, u32 0x80, .i32Xor, .i32Store8 0,
       u32 ADDR_KECCAK_A, u32 ADDR_STR_KECCAK_A, u32 200, .memoryCopy,
       .call FN_KECCAK_PERMUTE,
       u32 0, .localSet 2]
      .normal { stack := [], locals := locs2, mem := m2 }
      ([.load ADDR_STR_KECCAK_POS 4,
        .load (ADDR_STR_KECCAK_A + pos0) 1, .store (ADDR_STR_KECCAK_A + pos0) 1,
        .load (ADDR_STR_KECCAK_A + 135) 1, .store (ADDR_STR_KECCAK_A + 135) 1,
        .copy ADDR_KECCAK_A ADDR_STR_KECCAK_A 200] ++ ProofShake256.keccakPermuteTrace) := by
    have hmid := steps_append hstepsPreA (hcallFin [] locs1)
    have htail : Steps slhDsaModule { stack := [], locals := locs1, mem := m2 }
        [u32 0, .localSet 2] .normal { stack := [], locals := locs2, mem := m2 } [] :=
      step_u32 (step_localSet (by simp [locs1, hinitSz]) (steps_nil _ _))
    simpa [List.append_assoc] using steps_append_right0 hmid htail
  -- Step 5: Squeeze loop
  let InvSq : Nat → Array Val → Mem → Prop := fun k locs mem =>
    locs[0]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
    locs[1]? = some (.i32 (BitVec.ofNat 32 outLen)) ∧
    locs[2]? = some (.i32 (BitVec.ofNat 32 (squeezePos k))) ∧
    MemEqOutside2 m mem FULL_SCRATCH_BASE (ADDR_STR_KECCAK_POS + 4) outPtr (outPtr + outLen) ∧
    ProofShake256.LanesAt mem ADDR_KECCAK_A (squeezeStep aFinal k).1 ∧
    readBytes mem outPtr k = (squeezeStep aFinal k).2.2
  obtain ⟨locs3, m3, hstepsSq, _, _, hinv3⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 3) (n := outLen) (nLocals := 4)
      (stk := []) (locs := locs2) (mem := m2)
      (by omega) (by decide) (shake256StreamSqueezeIterTrace outPtr) InvSq
      (fun k _ locs mem hinv _ => steps_bound_local _ _ _ _ _ _ hinv.2.1)
      (fun k hk locs mem hinv hsize hloc3 => by
        rcases hinv with ⟨hl0, hl1, hl2, hfr, hlanes, hrb⟩
        have hconstM : ConstantsOK mem :=
          (hconst.preserve2 hfr (Nat.le_refl _) (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_POS] at houtBase ⊢; omega)).1
        rcases hstK : squeezeStep aFinal k with ⟨st, p, outAcc⟩
        rw [hstK] at hlanes hrb
        have hsp := squeezeStep_props aFinal hlanes2.1 k
        rw [hstK] at hsp
        rcases hsp with ⟨_, hpEq, hlenAcc⟩
        have hpLe : squeezePos k ≤ 136 := squeezePos_le k
        let p' := if squeezePos k = 136 then 0 else squeezePos k
        let st' := if squeezePos k = 136 then Keccak.permute st else st
        have hbranch : ∃ locsB memB,
            Steps slhDsaModule { stack := [], locals := locs, mem := mem }
              [.localGet 2, u32 136, .i32Eq,
               .ifElse [.call FN_KECCAK_PERMUTE, u32 0, .localSet 2] []]
              .normal { stack := [], locals := locsB, mem := memB }
              (if squeezePos k = 136 then .br true :: ProofShake256.keccakPermuteTrace else [.br false]) ∧
            locsB.size = 4 ∧
            locsB[0]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
            locsB[1]? = some (.i32 (BitVec.ofNat 32 outLen)) ∧
            locsB[2]? = some (.i32 (BitVec.ofNat 32 p')) ∧
            locsB[3]? = some (.i32 (BitVec.ofNat 32 k)) ∧
            MemEqOutside mem memB ADDR_KECCAK_A (ADDR_KECCAK_D + 40) ∧
            ProofShake256.LanesAt memB ADDR_KECCAK_A st' := by
          by_cases h136 : squeezePos k = 136
          · obtain ⟨memP, hcallP, hlanesP, _, hfrP⟩ :=
              slh_keccak_permute mem st hlanes.1 hconstM hlanes.2.2
            let locsB := locs.set! 2 (.i32 0#32)
            have hcmp : Steps slhDsaModule { stack := [], locals := locs, mem := mem }
                [.localGet 2, u32 136, .i32Eq] .normal
                { stack := [.i32 1#32], locals := locs, mem := mem } [] := by
              apply step_localGet hl2; apply step_u32; apply step_i32Eq
              simp [h136]; exact steps_nil _ _
            have hif : Steps slhDsaModule { stack := [.i32 1#32], locals := locs, mem := mem }
                [.ifElse [.call FN_KECCAK_PERMUTE, u32 0, .localSet 2] []]
                .normal { stack := [], locals := locsB, mem := memP }
                (.br true :: ProofShake256.keccakPermuteTrace) := by
              apply steps_if_true_normal (by decide)
              have hs0 : Steps slhDsaModule { stack := [], locals := locs, mem := memP }
                  [u32 0, .localSet 2] .normal { stack := [], locals := locsB, mem := memP } [] :=
                step_u32 (step_localSet (by omega) (steps_nil _ _))
              exact steps_append_right0 (hcallP [] locs) hs0
            refine ⟨locsB, memP, by simpa [h136] using steps_append0 hcmp hif,
              by simp [locsB, hsize],
              by rw [getElem?_set!_ne (by omega)]; exact hl0,
              by rw [getElem?_set!_ne (by omega)]; exact hl1,
              by simp [locsB, hsize, p', h136],
              by rw [getElem?_set!_ne (by omega)]; exact hloc3,
              hfrP,
              by simp only [st', h136, ↓reduceIte]; exact ⟨keccak_permute_size st hlanes.1,
                by rw [← hfrP.size_eq]; exact hlanes.2.1, hlanesP⟩⟩
          · have hneBv : (BitVec.ofNat 32 (squeezePos k) == BitVec.ofNat 32 136) = false := by
              rw [beq_eq_false_iff_ne]
              intro heq; have htn := congrArg BitVec.toNat heq
              rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)] at htn; omega
            have hcmp : Steps slhDsaModule { stack := [], locals := locs, mem := mem }
                [.localGet 2, u32 136, .i32Eq] .normal
                { stack := [.i32 0#32], locals := locs, mem := mem } [] := by
              apply step_localGet hl2; apply step_u32; apply step_i32Eq
              simp [hneBv]; exact steps_nil _ _
            have hif : Steps slhDsaModule { stack := [.i32 0#32], locals := locs, mem := mem }
                [.ifElse [.call FN_KECCAK_PERMUTE, u32 0, .localSet 2] []]
                .normal { stack := [], locals := locs, mem := mem } [.br false] :=
              steps_if_false_normal (steps_nil _ _)
            refine ⟨locs, mem, by simpa [h136] using steps_append0 hcmp hif,
              hsize, hl0, hl1, by simp [p', h136, hl2], hloc3,
              memEqOutside_refl mem _ _, by simp [st', h136, hlanes]⟩
        obtain ⟨locsB, memB, hstepB, hszB, hlB0, hlB1, hlB2, hlB3, hfrB, hlanesB⟩ := hbranch
        have hp'Lt : p' < 136 := by simp only [p']; split <;> omega
        have hbyteB : memLoad8 memB (ADDR_KECCAK_A + p') = .ok (Keccak.extractByte st' p') := by
          have hsp : ADDR_KECCAK_A + p' = ADDR_KECCAK_A + 8 * (p' / 8) + p' % 8 := by omega
          rw [hsp]
          exact memLoad8_of_memLoad64LE (by omega) (hlanesB.2.2 (p' / 8) (by omega))
        have houtBoundK : outPtr + k < memB.size := by
          rw [← hfrB.size_eq, ← hfr.size_eq]; omega
        obtain ⟨memC, hstoreC, _, hfrC, hloadC⟩ :=
          memStore8_ok (m := memB) (addr := outPtr + k) (b := Keccak.extractByte st' p') houtBoundK
        let locsC := locsB.set! 2 (.i32 (BitVec.ofNat 32 (p' + 1)))
        have hstepC : Steps slhDsaModule { stack := [], locals := locsB, mem := memB }
            [.localGet 0, .localGet 3, .i32Add,
             u32 ADDR_KECCAK_A, .localGet 2, .i32Add, .i32Load8U 0, .i32Store8 0,
             .localGet 2, u32 1, .i32Add, .localSet 2]
            .normal { stack := [], locals := locsC, mem := memC }
            [.load (ADDR_KECCAK_A + p') 1, .store (outPtr + k) 1] := by
          apply steps_addrAddLoc (pVal := outPtr) (iVal := k) hlB0 hlB3
          apply steps_addrAddConst (k := p') hlB2
          apply step_i32Load8U0 (by simp [ADDR_KECCAK_A]; omega) hbyteB
          apply step_i32Store80 (by omega)
            (by rw [show ((Keccak.extractByte st' p').zeroExtend 32).truncate 8 = Keccak.extractByte st' p' by
              apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, BitVec.zeroExtend, hj]]
                exact hstoreC)
          apply step_localGet hlB2; apply step_u32; apply step_i32Add; rw [bv32_add]
          exact step_localSet (by omega) (steps_nil _ _)
        have hall := steps_append hstepB hstepC
        have hfrTotal : MemEqOutside2 m memC FULL_SCRATCH_BASE (ADDR_STR_KECCAK_POS + 4) outPtr (outPtr + outLen) :=
          memEqOutside2_trans
            (memEqOutside2_union_right hfr hfrB
              (by simp [FULL_SCRATCH_BASE, ADDR_KECCAK_A])
              (by simp [ADDR_KECCAK_D, ADDR_STR_KECCAK_POS]))
            (memEqOutside_to_2_right (memEqOutside_mono (by omega) (by omega) hfrC))
        have hstepNext : squeezeStep aFinal (k + 1) = (st', p' + 1, outAcc ++ [Keccak.extractByte st' p']) := by
          simp only [squeezeStep, hstK, hpEq, st', p']
          split <;> rfl
        have hrbB : readBytes memB outPtr k = outAcc := by
          rw [readBytes_frame hfrB (Or.inr (by simp [ADDR_KECCAK_D, ADDR_STR_KECCAK_POS] at houtBase ⊢; omega))]
          exact hrb
        have hrbC : readBytes memC outPtr (k + 1) = outAcc ++ [Keccak.extractByte st' p'] := by
          have hlenCat : (outAcc ++ [Keccak.extractByte st' p']).length = k + 1 := by simp [hlenAcc]
          rw [← hlenCat]
          apply readBytes_eq_of_memLoad8
          intro j hj
          by_cases hjk : j < k
          · rw [memLoad8_frame hfrC (Or.inl (by omega))]
            have h1 := memLoad8_of_readBytes (src := outPtr)
              (by rw [← hfrB.size_eq, ← hfr.size_eq, hlenAcc]; omega)
              (by simpa [hlenAcc] using hrbB) (show j < outAcc.length by omega)
            simpa [List.getElem_append_left (by omega : j < outAcc.length)] using h1
          · have hjeq : j = k := by omega
            subst hjeq
            rw [hloadC]
            simp [List.getElem_append_right (by omega : outAcc.length ≤ j), hlenAcc]
        have hall' : Steps slhDsaModule { stack := [], locals := locs, mem := mem }
            [.localGet 2, u32 136, .i32Eq,
             .ifElse [.call FN_KECCAK_PERMUTE, u32 0, .localSet 2] [],
             .localGet 0, .localGet 3, .i32Add,
             u32 ADDR_KECCAK_A, .localGet 2, .i32Add, .i32Load8U 0, .i32Store8 0,
             .localGet 2, u32 1, .i32Add, .localSet 2]
            .normal { stack := [], locals := locsC, mem := memC }
            (shake256StreamSqueezeIterTrace outPtr k) := by
          unfold shake256StreamSqueezeIterTrace
          dsimp only [squeezePos, p'] at hall ⊢
          exact hall
        refine ⟨locsC, memC, hall',
          by simp [locsC, hszB],
          by rw [getElem?_set!_ne (by omega)]; exact hlB3, ?_⟩
        refine ⟨?_, ?_, ?_, hfrTotal, ?_, ?_⟩
        · rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hlB0
        · rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hlB1
        · rw [getElem?_set!_ne (by omega)]
          have hspSucc : squeezePos (k + 1) = p' + 1 := squeezePos_succ k
          rw [hspSucc]; simp [locsC, hszB]
        · rw [hstepNext]
          exact lanesAt_frame hlanesB hfrC
            (Or.inr (by simp [ADDR_KECCAK_A, ADDR_STR_KECCAK_POS] at houtBase ⊢; omega))
        · rw [hstepNext]; exact hrbC)
      (by simp [locs2, locs1, hinitSz])
      ⟨by simp only [locs2, locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl,
       by simp only [locs2, locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl,
       by simp only [locs2, locs1]; rw [getElem?_set!_ne (by omega)]; simp [squeezePos, hinitSz],
       memEqOutside_to_2_left hfr0_2,
       by simpa [squeezeStep] using hlanes2,
       by simp [squeezeStep, readBytes]⟩
  rcases hinv3 with ⟨_, _, _, hfr3, _, hrb3⟩
  have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := m }
      fnShake256StreamFinal.body .normal { stack := [], locals := locs3, mem := m3 }
      (shake256StreamFinalTrace pos0 outPtr outLen) := by
    unfold fnShake256StreamFinal shake256StreamFinalTrace
    dsimp only
    simpa [List.append_assoc] using steps_append hstepsPre hstepsSq
  have hsqEq : (squeezeStep aFinal outLen).2.2 = Spec.shake256 acc outLen := by
    have h := squeezeStep_eq_squeeze aFinal outLen 0
    rcases hst : squeezeStep aFinal outLen with ⟨st, p, outAcc⟩
    rw [hst] at h
    simpa [Spec.shake256, aFinal, s0, Keccak.squeeze] using h
  refine ⟨m3, ?_, ?_, ?_, hfr3.size_eq.symm, hfr3⟩
  · intro stk locs
    exact steps_call_void (args := initArgs) shake256StreamFinal_fn_lookup rfl rfl rfl (Or.inl rfl) hbody
  · rw [hrb3, hsqEq]
  · exact hconst.preserve2 hfr3 (Nat.le_refl _) (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_POS] at houtBase ⊢; omega)

end Wasm.ProofStreamShake
