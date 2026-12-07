import Spec.SlhDsa
import CoreTS.Semantics

/-!
# 16-Bit Limb BitVec Library (2x16 for BitVec 32, 4x16 for BitVec 64)

Pure kernel bridge lemmas between `BitVec 32` / `BitVec 64` and 16-bit `Nat` limbs
in `[0, 65535]`, used by `PrimSha256`, `PrimSha512`, and `PrimShake256`.
-/

namespace Proofs.Limb16

open CoreTS

/-! ## Generic Nat bit-test helpers for 16-bit limbs -/

theorem nat_and_mask_testBit (a m i : Nat) :
    (a &&& (2 ^ m - 1)).testBit i = (decide (i < m) && a.testBit i) := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  cases decide (i < m) <;> simp

theorem nat_and_ffff_eq (a : Nat) : a &&& 65535 = a % 65536 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod a 16

theorem nat_and_ffff_lt (a : Nat) : a &&& 65535 < 65536 := by
  rw [nat_and_ffff_eq]; omega

theorem nat_and_ff_eq (a : Nat) : a &&& 255 = a % 256 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod a 8

theorem nat_ushr16_eq (a : Nat) : a >>> 16 = a / 65536 := by
  rw [Nat.shiftRight_eq_div_pow]

theorem nat_testBit_of_lt16 {a i : Nat} (ha : a < 65536) (hi : 16 ≤ i) :
    a.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (n := 2) (by decide) hi))

theorem nat_testBit_of_lt8 {a i : Nat} (ha : a < 256) (hi : 8 ≤ i) :
    a.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (n := 2) (by decide) hi))

theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (n := 2) (by decide) hi))

theorem nat_xor_ffff_lt {a : Nat} (ha : a < 65536) : a ^^^ 65535 < 65536 :=
  Nat.xor_lt_two_pow (n := 16) ha (by omega)

theorem nat_xor_lt16 {a b : Nat} (ha : a < 65536) (hb : b < 65536) : a ^^^ b < 65536 :=
  Nat.xor_lt_two_pow (n := 16) ha hb

theorem nat_or_lt16 {a b : Nat} (ha : a < 65536) (hb : b < 65536) : a ||| b < 65536 :=
  Nat.or_lt_two_pow (n := 16) ha hb

theorem nat_and_lt16 {a b : Nat} (ha : a < 65536) : a &&& b < 65536 :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

theorem nat_shr_lt16 {a s : Nat} (ha : a < 65536) : a >>> s < 65536 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha

theorem nat_masked_shl_lt16 {a k : Nat} (hk : k ≤ 16) :
    (a &&& (2 ^ (16 - k) - 1)) <<< k < 65536 := by
  rw [Nat.shiftLeft_eq]
  have h1 : a &&& (2 ^ (16 - k) - 1) < 2 ^ (16 - k) := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  calc (a &&& (2 ^ (16 - k) - 1)) * 2 ^ k
      < 2 ^ (16 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    _ = 2 ^ ((16 - k) + k) := (Nat.pow_add 2 _ _).symm
    _ = 65536 := by rw [Nat.sub_add_cancel hk]

theorem nat_xor_ffff_testBit {a : Nat} (ha : a < 65536) (i : Nat) :
    (a ^^^ 65535).testBit i = (decide (i < 16) && !(a.testBit i)) := by
  rw [Nat.testBit_xor]
  have h1 : (65535 : Nat).testBit i = decide (i < 16) := by
    simpa using Nat.testBit_two_pow_sub_one (n := 16) (i := i)
  rw [h1]
  by_cases hi : i < 16
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and, Bool.xor_false]
    exact nat_testBit_of_lt16 ha (by omega)

theorem nat_bytes2_lt (b0 b1 : BitVec 8) : (b0.toNat <<< 8) ||| b1.toNat < 65536 := by
  have h0 := b0.isLt; have h1 := b1.isLt
  have hsh : b0.toNat <<< 8 < 65536 := by rw [Nat.shiftLeft_eq]; omega
  exact nat_or_lt16 hsh (by omega)

theorem nat_bytes2_testBit (b0 b1 : BitVec 8) (i : Nat) :
    ((b0.toNat <<< 8) ||| b1.toNat).testBit i =
      if i < 8 then b1.getLsbD i
      else if i < 16 then b0.getLsbD (i - 8)
      else false := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h8 : i < 8
  · simp [h8, show ¬(8 ≤ i) by omega, BitVec.getLsbD]
  · have hb1 : b1.toNat.testBit i = false := nat_testBit_of_lt8 b1.isLt (by omega)
    by_cases h16 : i < 16
    · simp [h8, h16, show 8 ≤ i by omega, hb1, BitVec.getLsbD]
    · have hb0 : b0.toNat.testBit (i - 8) = false := nat_testBit_of_lt8 b0.isLt (by omega)
      simp [h8, h16, show 8 ≤ i by omega, hb1, hb0]

/-! ## 32-bit words as 2 x 16-bit limbs (SHA-256) -/

def w32Hi (x : BitVec 32) : Nat := x.toNat / 65536
def w32Lo (x : BitVec 32) : Nat := x.toNat % 65536

theorem w32Hi_lt (x : BitVec 32) : w32Hi x < 65536 := by
  have := x.isLt; unfold w32Hi; omega

theorem w32Lo_lt (x : BitVec 32) : w32Lo x < 65536 := by
  unfold w32Lo; omega

theorem w32_decomp (x : BitVec 32) : x.toNat = w32Hi x * 65536 + w32Lo x := by
  unfold w32Hi w32Lo; omega

theorem w32Hi_testBit (x : BitVec 32) (i : Nat) :
    (w32Hi x).testBit i = (decide (i < 16) && x.getLsbD (16 + i)) := by
  unfold w32Hi
  have h16 : (65536 : Nat) = 2 ^ 16 := rfl
  rw [h16, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases hi : i < 16
  · simp [hi, BitVec.getLsbD]
  · simp only [hi, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))

theorem w32Lo_testBit (x : BitVec 32) (i : Nat) :
    (w32Lo x).testBit i = (decide (i < 16) && x.getLsbD i) := by
  unfold w32Lo
  have h16 : (65536 : Nat) = 2 ^ 16 := rfl
  rw [h16, Nat.testBit_mod_two_pow]
  simp [BitVec.getLsbD]

theorem w32_bytes_hi (b0 b1 b2 b3 : BitVec 8) :
    (b0.toNat <<< 8) ||| b1.toNat = w32Hi (b0 ++ b1 ++ b2 ++ b3) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [nat_bytes2_testBit, w32Hi_testBit]
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
      show 16 + i - 8 - 8 = i by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
        show ¬(16 + i - 8 - 8 < 8) by omega, show 16 + i - 8 - 8 - 8 = i - 8 by omega]
    · simp [h8, h16]

theorem w32_bytes_lo (b0 b1 b2 b3 : BitVec 8) :
    (b2.toNat <<< 8) ||| b3.toNat = w32Lo (b0 ++ b1 ++ b2 ++ b3) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [nat_bytes2_testBit, w32Lo_testBit]
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega]
    · simp [h8, h16]

theorem w32_unpack_bytes (x : BitVec 32) :
    [BitVec.ofNat 8 (((w32Hi x) >>> 8) &&& 255),
     BitVec.ofNat 8 ((w32Hi x) &&& 255),
     BitVec.ofNat 8 (((w32Lo x) >>> 8) &&& 255),
     BitVec.ofNat 8 ((w32Lo x) &&& 255)] = Spec.toByte x.toNat 4 := by
  unfold Spec.toByte w32Hi w32Lo
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, nat_and_ff_eq, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have h1 : BitVec.ofNat 8 (x.toNat / 65536 / 2 ^ 8 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (4 - 1 - 0))) := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have h2 : BitVec.ofNat 8 (x.toNat / 65536 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (4 - 1 - 1))) := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have h3 : BitVec.ofNat 8 (x.toNat % 65536 / 2 ^ 8 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (4 - 1 - 2))) := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have h4 : BitVec.ofNat 8 (x.toNat % 65536 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (4 - 1 - 3))) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [h1, h2, h3, h4]

theorem w32_add2_lo (a b : BitVec 32) :
    (w32Lo a + w32Lo b) &&& 65535 = w32Lo (a + b) := by
  rw [nat_and_ffff_eq]; unfold w32Lo; rw [BitVec.toNat_add]; omega

theorem w32_add2_hi (a b : BitVec 32) :
    (w32Hi a + w32Hi b + ((w32Lo a + w32Lo b) >>> 16)) &&& 65535 = w32Hi (a + b) := by
  rw [nat_and_ffff_eq, nat_ushr16_eq]; unfold w32Hi w32Lo; rw [BitVec.toNat_add]; omega

theorem w32_add4_lo (a b c d : BitVec 32) :
    (w32Lo a + w32Lo b + w32Lo c + w32Lo d) &&& 65535 = w32Lo (a + b + c + d) := by
  rw [nat_and_ffff_eq]; unfold w32Lo; simp only [BitVec.toNat_add]; omega

theorem w32_add4_hi (a b c d : BitVec 32) :
    (w32Hi a + w32Hi b + w32Hi c + w32Hi d +
      ((w32Lo a + w32Lo b + w32Lo c + w32Lo d) >>> 16)) &&& 65535 = w32Hi (a + b + c + d) := by
  rw [nat_and_ffff_eq, nat_ushr16_eq]; unfold w32Hi w32Lo
  simp only [BitVec.toNat_add]; omega

theorem w32_add5_lo (a b c d e : BitVec 32) :
    (w32Lo a + w32Lo b + w32Lo c + w32Lo d + w32Lo e) &&& 65535 = w32Lo (a + b + c + d + e) := by
  rw [nat_and_ffff_eq]; unfold w32Lo; simp only [BitVec.toNat_add]; omega

theorem w32_add5_hi (a b c d e : BitVec 32) :
    (w32Hi a + w32Hi b + w32Hi c + w32Hi d + w32Hi e +
      ((w32Lo a + w32Lo b + w32Lo c + w32Lo d + w32Lo e) >>> 16)) &&& 65535 = w32Hi (a + b + c + d + e) := by
  rw [nat_and_ffff_eq, nat_ushr16_eq]; unfold w32Hi w32Lo
  simp only [BitVec.toNat_add]; omega

theorem w32_ch_hi (e f g : BitVec 32) :
    (w32Hi e &&& w32Hi f) ^^^ ((w32Hi e ^^^ 65535) &&& w32Hi g) = w32Hi (Spec.SHA256.ch e f g) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, nat_xor_ffff_testBit (w32Hi_lt e)]
  simp only [w32Hi_testBit, Spec.SHA256.ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi : i < 16
  · simp [hi, show 16 + i < 32 by omega]
  · simp [hi]

theorem w32_ch_lo (e f g : BitVec 32) :
    (w32Lo e &&& w32Lo f) ^^^ ((w32Lo e ^^^ 65535) &&& w32Lo g) = w32Lo (Spec.SHA256.ch e f g) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, nat_xor_ffff_testBit (w32Lo_lt e)]
  simp only [w32Lo_testBit, Spec.SHA256.ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi : i < 16
  · simp [hi, show i < 32 by omega]
  · simp [hi]

theorem w32_maj_hi (a b c : BitVec 32) :
    (w32Hi a &&& w32Hi b) ^^^ (w32Hi a &&& w32Hi c) ^^^ (w32Hi b &&& w32Hi c) = w32Hi (Spec.SHA256.maj a b c) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_and, w32Hi_testBit, Spec.SHA256.maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases hi : i < 16 <;> simp [hi]

theorem w32_maj_lo (a b c : BitVec 32) :
    (w32Lo a &&& w32Lo b) ^^^ (w32Lo a &&& w32Lo c) ^^^ (w32Lo b &&& w32Lo c) = w32Lo (Spec.SHA256.maj a b c) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_and, w32Lo_testBit, Spec.SHA256.maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases hi : i < 16 <;> simp [hi]

theorem w32_rotr_lt16_hi (x : BitVec 32) (r : Nat) (hr0 : 0 < r) (hr : r < 16) :
    (w32Hi x >>> r) ||| ((w32Lo x &&& (2 ^ r - 1)) <<< (16 - r)) = w32Hi (x.rotateRight r) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, nat_and_mask_testBit,
      w32Hi_testBit, w32Lo_testBit, w32Hi_testBit, BitVec.getLsbD_rotateRight]
  by_cases hi : i < 16
  · by_cases h1 : i < 16 - r
    · simp only [hi, show r + i < 16 by omega, show ¬(16 - r ≤ i) by omega,
        show 16 + i < 32 - r % 32 by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false, ↓reduceIte]
      congr 1; omega
    · simp only [hi, show ¬(r + i < 16) by omega, show 16 - r ≤ i by omega,
        show i - (16 - r) < r by omega, show i - (16 - r) < 16 by omega,
        show 16 + i < 32 by omega, show ¬(16 + i < 32 - r % 32) by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or, ↓reduceIte]
      congr 1; omega
  · simp [hi, show ¬(r + i < 16) by omega, show ¬(i - (16 - r) < r) by omega]

theorem w32_rotr_lt16_lo (x : BitVec 32) (r : Nat) (hr0 : 0 < r) (hr : r < 16) :
    (w32Lo x >>> r) ||| ((w32Hi x &&& (2 ^ r - 1)) <<< (16 - r)) = w32Lo (x.rotateRight r) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, nat_and_mask_testBit,
      w32Lo_testBit, w32Hi_testBit, w32Lo_testBit, BitVec.getLsbD_rotateRight]
  by_cases hi : i < 16
  · by_cases h1 : i < 16 - r
    · simp only [hi, show r + i < 16 by omega, show ¬(16 - r ≤ i) by omega,
        show i < 32 - r % 32 by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false, ↓reduceIte]
      congr 1; omega
    · simp only [hi, show ¬(r + i < 16) by omega, show 16 - r ≤ i by omega,
        show i - (16 - r) < r by omega, show i - (16 - r) < 16 by omega,
        show i < 32 - r % 32 by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or, ↓reduceIte]
      congr 1; omega
  · simp [hi, show ¬(r + i < 16) by omega, show ¬(i - (16 - r) < r) by omega]

theorem w32_rotr_ge16_hi (x : BitVec 32) (s : Nat) (hs0 : 0 < s) (hs : s < 16) :
    (w32Lo x >>> s) ||| ((w32Hi x &&& (2 ^ s - 1)) <<< (16 - s)) = w32Hi (x.rotateRight (16 + s)) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, nat_and_mask_testBit,
      w32Lo_testBit, w32Hi_testBit, w32Hi_testBit, BitVec.getLsbD_rotateRight]
  by_cases hi : i < 16
  · by_cases h1 : i < 16 - s
    · simp only [hi, show s + i < 16 by omega, show ¬(16 - s ≤ i) by omega,
        show 16 + i < 32 by omega, show ¬(16 + i < 32 - (16 + s) % 32) by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false, ↓reduceIte]
      congr 1; omega
    · simp only [hi, show ¬(s + i < 16) by omega, show 16 - s ≤ i by omega,
        show i - (16 - s) < s by omega, show i - (16 - s) < 16 by omega,
        show 16 + i < 32 by omega, show ¬(16 + i < 32 - (16 + s) % 32) by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or, ↓reduceIte]
      congr 1; omega
  · simp [hi, show ¬(s + i < 16) by omega, show ¬(i - (16 - s) < s) by omega]

theorem w32_rotr_ge16_lo (x : BitVec 32) (s : Nat) (hs0 : 0 < s) (hs : s < 16) :
    (w32Hi x >>> s) ||| ((w32Lo x &&& (2 ^ s - 1)) <<< (16 - s)) = w32Lo (x.rotateRight (16 + s)) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, nat_and_mask_testBit,
      w32Hi_testBit, w32Lo_testBit, w32Lo_testBit, BitVec.getLsbD_rotateRight]
  by_cases hi : i < 16
  · by_cases h1 : i < 16 - s
    · simp only [hi, show s + i < 16 by omega, show ¬(16 - s ≤ i) by omega,
        show i < 32 - (16 + s) % 32 by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false, ↓reduceIte]
      congr 1; omega
    · simp only [hi, show ¬(s + i < 16) by omega, show 16 - s ≤ i by omega,
        show i - (16 - s) < s by omega, show i - (16 - s) < 16 by omega,
        show i < 32 by omega, show ¬(i < 32 - (16 + s) % 32) by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or, ↓reduceIte]
      congr 1; omega
  · simp [hi, show ¬(s + i < 16) by omega, show ¬(i - (16 - s) < s) by omega]

theorem w32_shr_lt16_hi (x : BitVec 32) (r : Nat) (hr : r < 16) :
    w32Hi x >>> r = w32Hi (x >>> r) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, w32Hi_testBit, w32Hi_testBit, BitVec.getLsbD_ushiftRight]
  by_cases hi : i < 16
  · by_cases h1 : r + i < 16
    · simp only [hi, h1, decide_true, Bool.true_and]; congr 1; omega
    · simp only [hi, h1, decide_false, decide_true, Bool.false_and, Bool.true_and]
      exact (bv_getLsbD_ge x (by omega)).symm
  · simp [hi, show ¬(r + i < 16) by omega]

theorem w32_shr_lt16_lo (x : BitVec 32) (r : Nat) (hr0 : 0 < r) (hr : r < 16) :
    (w32Lo x >>> r) ||| ((w32Hi x &&& (2 ^ r - 1)) <<< (16 - r)) = w32Lo (x >>> r) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, nat_and_mask_testBit,
      w32Lo_testBit, w32Hi_testBit, w32Lo_testBit, BitVec.getLsbD_ushiftRight]
  by_cases hi : i < 16
  · by_cases h1 : i < 16 - r
    · simp [hi, show r + i < 16 by omega, show ¬(16 - r ≤ i) by omega]
    · simp only [hi, show ¬(r + i < 16) by omega, show 16 - r ≤ i by omega,
        show i - (16 - r) < r by omega, show i - (16 - r) < 16 by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or]
      congr 1; omega
  · simp [hi, show ¬(r + i < 16) by omega, show ¬(i - (16 - r) < r) by omega]

theorem w32_xor_hi (a b : BitVec 32) : w32Hi a ^^^ w32Hi b = w32Hi (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor, w32Hi_testBit, Bool.and_xor_distrib_left]

theorem w32_xor_lo (a b : BitVec 32) : w32Lo a ^^^ w32Lo b = w32Lo (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor, w32Lo_testBit, Bool.and_xor_distrib_left]

/-! ## 64-bit words as 4 x 16-bit limbs (SHA-512 & Keccak/SHAKE256) -/

def w64L (x : BitVec 64) (k : Nat) : Nat := (x.toNat / 2 ^ (16 * k)) % 65536

abbrev w64L3 (x : BitVec 64) : Nat := w64L x 3
abbrev w64L2 (x : BitVec 64) : Nat := w64L x 2
abbrev w64L1 (x : BitVec 64) : Nat := w64L x 1
abbrev w64L0 (x : BitVec 64) : Nat := w64L x 0

theorem w64L_lt (x : BitVec 64) (k : Nat) : w64L x k < 65536 := by
  unfold w64L; omega

theorem w64L_testBit (x : BitVec 64) (k i : Nat) :
    (w64L x k).testBit i = (decide (i < 16) && x.getLsbD (16 * k + i)) := by
  unfold w64L
  have h16 : (65536 : Nat) = 2 ^ 16 := rfl
  rw [h16, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  simp [BitVec.getLsbD]

theorem w64_decomp (x : BitVec 64) :
    x.toNat = w64L3 x * 2 ^ 48 + w64L2 x * 2 ^ 32 + w64L1 x * 2 ^ 16 + w64L0 x := by
  unfold w64L3 w64L2 w64L1 w64L0 w64L
  have hx := x.isLt
  omega

theorem w64_xor_limb (a b : BitVec 64) (k : Nat) :
    w64L a k ^^^ w64L b k = w64L (a ^^^ b) k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_xor, w64L_testBit, Bool.and_xor_distrib_left]

theorem w64_ch_limb (e f g : BitVec 64) (k : Nat) (hk : k < 4) :
    (w64L e k &&& w64L f k) ^^^ ((w64L e k ^^^ 65535) &&& w64L g k) = w64L (Spec.SHA512.ch e f g) k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, nat_xor_ffff_testBit (w64L_lt e k)]
  simp only [w64L_testBit, Spec.SHA512.ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi : i < 16
  · simp [hi, show 16 * k + i < 64 by omega]
  · simp [hi]

theorem w64_chi_limb (a b c : BitVec 64) (k : Nat) (hk : k < 4) :
    w64L a k ^^^ ((w64L b k ^^^ 65535) &&& w64L c k) = w64L (a ^^^ (~~~b &&& c)) k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_and, nat_xor_ffff_testBit (w64L_lt b k)]
  simp only [w64L_testBit, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi : i < 16
  · simp [hi, show 16 * k + i < 64 by omega]
  · simp [hi]

theorem w64_maj_limb (a b c : BitVec 64) (k : Nat) :
    (w64L a k &&& w64L b k) ^^^ (w64L a k &&& w64L c k) ^^^ (w64L b k &&& w64L c k) =
      w64L (Spec.SHA512.maj a b c) k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_and, w64L_testBit, Spec.SHA512.maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases hi : i < 16 <;> simp [hi]

theorem w64_rotr_limb (x : BitVec 64) (q s k : Nat) (_hq : q < 4) (hs0 : 0 < s) (hs : s < 16) (hk : k < 4) :
    (w64L x ((k + q) % 4) >>> s) ||| ((w64L x ((k + q + 1) % 4) &&& (2 ^ s - 1)) <<< (16 - s)) =
      w64L (x.rotateRight (16 * q + s)) k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, nat_and_mask_testBit,
      w64L_testBit, w64L_testBit, w64L_testBit, BitVec.getLsbD_rotateRight]
  by_cases hi : i < 16
  · by_cases h1 : i < 16 - s
    · simp only [hi, show s + i < 16 by omega, show ¬(16 - s ≤ i) by omega,
        show 16 * k + i < 64 by omega, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
      split <;> (congr 1; omega)
    · simp only [hi, show ¬(s + i < 16) by omega, show 16 - s ≤ i by omega,
        show i - (16 - s) < s by omega, show i - (16 - s) < 16 by omega,
        show 16 * k + i < 64 by omega, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or]
      split <;> (congr 1; omega)
  · simp [hi, show ¬(s + i < 16) by omega, show ¬(i - (16 - s) < s) by omega]

theorem w64_shr_limb3 (x : BitVec 64) (s : Nat) (hs : s < 16) :
    w64L3 x >>> s = w64L3 (x >>> s) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, w64L_testBit, w64L_testBit, BitVec.getLsbD_ushiftRight]
  by_cases hi : i < 16
  · by_cases h1 : s + i < 16
    · simp only [hi, h1, decide_true, Bool.true_and]; congr 1; omega
    · simp only [hi, h1, decide_false, decide_true, Bool.false_and, Bool.true_and]
      exact (bv_getLsbD_ge x (by omega)).symm
  · simp [hi, show ¬(s + i < 16) by omega]

theorem w64_shr_limb_lo (x : BitVec 64) (s k : Nat) (hs0 : 0 < s) (hs : s < 16) (_hk : k < 3) :
    (w64L x k >>> s) ||| ((w64L x (k + 1) &&& (2 ^ s - 1)) <<< (16 - s)) = w64L (x >>> s) k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, nat_and_mask_testBit,
      w64L_testBit, w64L_testBit, w64L_testBit, BitVec.getLsbD_ushiftRight]
  by_cases hi : i < 16
  · by_cases h1 : i < 16 - s
    · simp only [hi, show s + i < 16 by omega, show ¬(16 - s ≤ i) by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
      congr 1; omega
    · simp only [hi, show ¬(s + i < 16) by omega, show 16 - s ≤ i by omega,
        show i - (16 - s) < s by omega, show i - (16 - s) < 16 by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or]
      congr 1; omega
  · simp [hi, show ¬(s + i < 16) by omega, show ¬(i - (16 - s) < s) by omega]

theorem w64_rotl_limb (x : BitVec 64) (q s k : Nat) (_hq : q < 4) (hs : s < 16) (hk : k < 4) :
    ((w64L x ((k + 4 - q) % 4) &&& (2 ^ (16 - s) - 1)) <<< s) |||
      (w64L x ((k + 3 - q) % 4) >>> (16 - s)) =
      w64L (x.rotateLeft (16 * q + s)) k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, nat_and_mask_testBit,
      w64L_testBit, w64L_testBit, w64L_testBit, BitVec.getLsbD_rotateLeft]
  by_cases hi : i < 16
  · by_cases h1 : i < s
    · simp only [hi, show ¬(s ≤ i) by omega, show 16 - s + i < 16 by omega,
        show 16 * k + i < 64 by omega, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or]
      split <;> (congr 1; omega)
    · simp only [hi, show s ≤ i by omega, show i - s < 16 - s by omega, show i - s < 16 by omega,
        show ¬(16 - s + i < 16) by omega, show 16 * k + i < 64 by omega,
        decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
      split <;> (congr 1; omega)
  · simp [hi, show ¬(i - s < 16 - s) by omega, show ¬(16 - s + i < 16) by omega]

theorem w64_add_chain (x : BitVec 64) (s0 s1 s2 s3 : Nat)
    (hsum : x.toNat = (s0 + s1 * 2 ^ 16 + s2 * 2 ^ 32 + s3 * 2 ^ 48) % 2 ^ 64) :
    let u0 := s0
    let u1 := s1 + (u0 >>> 16)
    let u2 := s2 + (u1 >>> 16)
    let u3 := s3 + (u2 >>> 16)
    (u0 &&& 65535 = w64L0 x) ∧ (u1 &&& 65535 = w64L1 x) ∧
    (u2 &&& 65535 = w64L2 x) ∧ (u3 &&& 65535 = w64L3 x) := by
  dsimp only
  simp only [nat_and_ffff_eq, nat_ushr16_eq]
  generalize hq0 : s0 / 65536 = q0
  generalize hr0 : s0 % 65536 = r0
  have hs0 : s0 = 65536 * q0 + r0 := by rw [← hq0, ← hr0]; exact (Nat.div_add_mod s0 65536).symm
  have hr0_lt : r0 < 65536 := by rw [← hr0]; exact Nat.mod_lt _ (by omega)
  generalize hq1 : (s1 + q0) / 65536 = q1
  generalize hr1 : (s1 + q0) % 65536 = r1
  have hs1 : s1 + q0 = 65536 * q1 + r1 := by rw [← hq1, ← hr1]; exact (Nat.div_add_mod _ 65536).symm
  have hr1_lt : r1 < 65536 := by rw [← hr1]; exact Nat.mod_lt _ (by omega)
  generalize hq2 : (s2 + q1) / 65536 = q2
  generalize hr2 : (s2 + q1) % 65536 = r2
  have hs2 : s2 + q1 = 65536 * q2 + r2 := by rw [← hq2, ← hr2]; exact (Nat.div_add_mod _ 65536).symm
  have hr2_lt : r2 < 65536 := by rw [← hr2]; exact Nat.mod_lt _ (by omega)
  generalize hq3 : (s3 + q2) / 65536 = q3
  generalize hr3 : (s3 + q2) % 65536 = r3
  have hs3 : s3 + q2 = 65536 * q3 + r3 := by rw [← hq3, ← hr3]; exact (Nat.div_add_mod _ 65536).symm
  have hr3_lt : r3 < 65536 := by rw [← hr3]; exact Nat.mod_lt _ (by omega)
  have htot : s0 + s1 * 2 ^ 16 + s2 * 2 ^ 32 + s3 * 2 ^ 48 =
      (r0 + r1 * 2 ^ 16 + r2 * 2 ^ 32 + r3 * 2 ^ 48) + 2 ^ 64 * q3 := by omega
  have hlt : r0 + r1 * 2 ^ 16 + r2 * 2 ^ 32 + r3 * 2 ^ 48 < 2 ^ 64 := by omega
  have hx : x.toNat = r0 + r1 * 2 ^ 16 + r2 * 2 ^ 32 + r3 * 2 ^ 48 := by
    rw [hsum, htot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  unfold w64L0 w64L1 w64L2 w64L3 w64L
  rw [hx]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem w64_add2_sum (a b : BitVec 64) :
    (a + b).toNat = ((w64L0 a + w64L0 b) + (w64L1 a + w64L1 b) * 2 ^ 16 +
      (w64L2 a + w64L2 b) * 2 ^ 32 + (w64L3 a + w64L3 b) * 2 ^ 48) % 2 ^ 64 := by
  rw [BitVec.toNat_add, w64_decomp a, w64_decomp b]; congr 1; omega

theorem w64_add4_sum (a b c d : BitVec 64) :
    (a + b + c + d).toNat =
      ((w64L0 a + w64L0 b + w64L0 c + w64L0 d) +
       (w64L1 a + w64L1 b + w64L1 c + w64L1 d) * 2 ^ 16 +
       (w64L2 a + w64L2 b + w64L2 c + w64L2 d) * 2 ^ 32 +
       (w64L3 a + w64L3 b + w64L3 c + w64L3 d) * 2 ^ 48) % 2 ^ 64 := by
  have h : (a + b + c + d).toNat = (a.toNat + b.toNat + c.toNat + d.toNat) % 2 ^ 64 := by
    simp only [BitVec.toNat_add]; omega
  rw [h, w64_decomp a, w64_decomp b, w64_decomp c, w64_decomp d]
  congr 1; omega

theorem w64_add5_sum (a b c d e : BitVec 64) :
    (a + b + c + d + e).toNat =
      ((w64L0 a + w64L0 b + w64L0 c + w64L0 d + w64L0 e) +
       (w64L1 a + w64L1 b + w64L1 c + w64L1 d + w64L1 e) * 2 ^ 16 +
       (w64L2 a + w64L2 b + w64L2 c + w64L2 d + w64L2 e) * 2 ^ 32 +
       (w64L3 a + w64L3 b + w64L3 c + w64L3 d + w64L3 e) * 2 ^ 48) % 2 ^ 64 := by
  have h : (a + b + c + d + e).toNat = (a.toNat + b.toNat + c.toNat + d.toNat + e.toNat) % 2 ^ 64 := by
    simp only [BitVec.toNat_add]; omega
  rw [h, w64_decomp a, w64_decomp b, w64_decomp c, w64_decomp d, w64_decomp e]
  congr 1; omega

theorem w64_bytes_be (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    let w : BitVec 64 := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7
    ((b0.toNat <<< 8) ||| b1.toNat = w64L3 w) ∧
    ((b2.toNat <<< 8) ||| b3.toNat = w64L2 w) ∧
    ((b4.toNat <<< 8) ||| b5.toNat = w64L1 w) ∧
    ((b6.toNat <<< 8) ||| b7.toNat = w64L0 w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    rw [nat_bytes2_testBit, w64L_testBit]; simp only [BitVec.getLsbD_append]
    by_cases h8 : i < 8
    · simp [h8, show i < 16 by omega, show ¬(48 + i < 8) by omega, show ¬(48 + i - 8 < 8) by omega,
        show ¬(48 + i - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 < 8) by omega,
        show ¬(48 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
        show 48 + i - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]
    · by_cases h16 : i < 16
      · simp [h8, h16, show ¬(48 + i < 8) by omega, show ¬(48 + i - 8 < 8) by omega,
          show ¬(48 + i - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 < 8) by omega,
          show ¬(48 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
          show ¬(48 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
          show 48 + i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i - 8 by omega]
      · simp [h8, h16]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [nat_bytes2_testBit, w64L_testBit]; simp only [BitVec.getLsbD_append]
    by_cases h8 : i < 8
    · simp [h8, show i < 16 by omega, show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
        show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
        show 32 + i - 8 - 8 - 8 - 8 = i by omega]
    · by_cases h16 : i < 16
      · simp [h8, h16, show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
          show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
          show ¬(32 + i - 8 - 8 - 8 - 8 < 8) by omega, show 32 + i - 8 - 8 - 8 - 8 - 8 = i - 8 by omega,
          show i - 8 < 8 by omega]
      · simp [h8, h16]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [nat_bytes2_testBit, w64L_testBit]; simp only [BitVec.getLsbD_append]
    by_cases h8 : i < 8
    · simp [h8, show i < 16 by omega, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
        show 16 + i - 8 - 8 = i by omega]
    · by_cases h16 : i < 16
      · simp [h8, h16, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
          show ¬(16 + i - 8 - 8 < 8) by omega, show 16 + i - 8 - 8 - 8 = i - 8 by omega,
          show i - 8 < 8 by omega]
      · simp [h8, h16]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [nat_bytes2_testBit, w64L_testBit]; simp only [BitVec.getLsbD_append]
    by_cases h8 : i < 8
    · simp [h8, show i < 16 by omega]
    · by_cases h16 : i < 16
      · simp [h8, h16, show i - 8 < 8 by omega]
      · simp [h8, h16]

theorem w64_bytes_le (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    let w : BitVec 64 := b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
    (b0.toNat ||| (b1.toNat <<< 8) = w64L0 w) ∧
    (b2.toNat ||| (b3.toNat <<< 8) = w64L1 w) ∧
    (b4.toNat ||| (b5.toNat <<< 8) = w64L2 w) ∧
    (b6.toNat ||| (b7.toNat <<< 8) = w64L3 w) := by
  have h := w64_bytes_be b7 b6 b5 b4 b3 b2 b1 b0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.or_comm]; exact h.2.2.2
  · rw [Nat.or_comm]; exact h.2.2.1
  · rw [Nat.or_comm]; exact h.2.1
  · rw [Nat.or_comm]; exact h.1

theorem w64_unpack_be (x : BitVec 64) :
    [BitVec.ofNat 8 (((w64L3 x) >>> 8) &&& 255), BitVec.ofNat 8 ((w64L3 x) &&& 255),
     BitVec.ofNat 8 (((w64L2 x) >>> 8) &&& 255), BitVec.ofNat 8 ((w64L2 x) &&& 255),
     BitVec.ofNat 8 (((w64L1 x) >>> 8) &&& 255), BitVec.ofNat 8 ((w64L1 x) &&& 255),
     BitVec.ofNat 8 (((w64L0 x) >>> 8) &&& 255), BitVec.ofNat 8 ((w64L0 x) &&& 255)] =
      Spec.toByte x.toNat 8 := by
  unfold Spec.toByte w64L3 w64L2 w64L1 w64L0 w64L
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, nat_and_ff_eq, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have h0 : BitVec.ofNat 8 (x.toNat / 2 ^ (16 * 3) % 65536 / 2 ^ 8 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (8 - 1 - 0))) := by apply BitVec.eq_of_toNat_eq; simp; try omega
  have h1 : BitVec.ofNat 8 (x.toNat / 2 ^ (16 * 3) % 65536 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (8 - 1 - 1))) := by apply BitVec.eq_of_toNat_eq; simp; try omega
  have h2 : BitVec.ofNat 8 (x.toNat / 2 ^ (16 * 2) % 65536 / 2 ^ 8 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (8 - 1 - 2))) := by apply BitVec.eq_of_toNat_eq; simp; try omega
  have h3 : BitVec.ofNat 8 (x.toNat / 2 ^ (16 * 2) % 65536 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (8 - 1 - 3))) := by apply BitVec.eq_of_toNat_eq; simp; try omega
  have h4 : BitVec.ofNat 8 (x.toNat / 2 ^ (16 * 1) % 65536 / 2 ^ 8 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (8 - 1 - 4))) := by apply BitVec.eq_of_toNat_eq; simp; try omega
  have h5 : BitVec.ofNat 8 (x.toNat / 2 ^ (16 * 1) % 65536 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (8 - 1 - 5))) := by apply BitVec.eq_of_toNat_eq; simp; try omega
  have h6 : BitVec.ofNat 8 (x.toNat / 2 ^ (16 * 0) % 65536 / 2 ^ 8 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (8 - 1 - 6))) := by apply BitVec.eq_of_toNat_eq; simp; try omega
  have h7 : BitVec.ofNat 8 (x.toNat / 2 ^ (16 * 0) % 65536 % 256) = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (8 - 1 - 7))) := by apply BitVec.eq_of_toNat_eq; simp
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem w64_extractByte_limb (a : BitVec 64) (bi : Nat) (hbi : bi < 8) :
    let limb := if bi < 4 then (if bi < 2 then w64L0 a else w64L1 a)
                else (if bi < 6 then w64L2 a else w64L3 a)
    BitVec.ofNat 8 ((limb >>> ((bi % 2) * 8)) &&& 255) = (a >>> (8 * bi)).truncate 8 := by
  dsimp only
  rw [nat_and_ff_eq, Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold w64L0 w64L1 w64L2 w64L3 w64L
  have ha := a.isLt
  have : bi = 0 ∨ bi = 1 ∨ bi = 2 ∨ bi = 3 ∨ bi = 4 ∨ bi = 5 ∨ bi = 6 ∨ bi = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

end Proofs.Limb16

