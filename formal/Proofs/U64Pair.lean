import Spec.SlhDsa
import CoreTS.Semantics
import Proofs.PrimSha256

/-!
# 64-Bit Word (hi, lo) 32-Bit Pair BitVec Library

Shared bridge lemmas between BitVec 64 and pairs of unsigned 32-bit
Nat / BitVec 32 words, used by Proofs.PrimSha512 and Proofs.PrimShake256.
-/

namespace Proofs.U64Pair

open CoreTS Proofs.PrimSha256

def hi32 (x : BitVec 64) : BitVec 32 := (x >>> 32).truncate 32
def lo32 (x : BitVec 64) : BitVec 32 := x.truncate 32

theorem hi32_getLsbD (x : BitVec 64) (i : Nat) :
    (hi32 x).getLsbD i = (decide (i < 32) && x.getLsbD (32 + i)) := by
  simp [hi32, BitVec.getLsbD_ushiftRight]

theorem lo32_getLsbD (x : BitVec 64) (i : Nat) :
    (lo32 x).getLsbD i = (decide (i < 32) && x.getLsbD i) := by
  simp [lo32]

theorem hi32_toNat (x : BitVec 64) : (hi32 x).toNat = x.toNat / 2 ^ 32 := by
  have hx := x.isLt
  simp only [hi32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by omega)

theorem lo32_toNat (x : BitVec 64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
  simp [lo32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]

theorem bv64_toNat_decomp (x : BitVec 64) : x.toNat = (hi32 x).toNat * 2 ^ 32 + (lo32 x).toNat := by
  rw [hi32_toNat, lo32_toNat]; omega

theorem hi32_xor (x y : BitVec 64) : hi32 (x ^^^ y) = hi32 x ^^^ hi32 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i; simp [hi32_getLsbD, Bool.and_xor_distrib_left]

theorem lo32_xor (x y : BitVec 64) : lo32 (x ^^^ y) = lo32 x ^^^ lo32 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i; simp [lo32_getLsbD, Bool.and_xor_distrib_left]

theorem hi32_and (x y : BitVec 64) : hi32 (x &&& y) = hi32 x &&& hi32 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i; simp [hi32_getLsbD]; cases decide (i < 32) <;> simp

theorem lo32_and (x y : BitVec 64) : lo32 (x &&& y) = lo32 x &&& lo32 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i; simp [lo32_getLsbD]; cases decide (i < 32) <;> simp

theorem hi32_not (x : BitVec 64) : hi32 (~~~x) = ~~~(hi32 x) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [hi32_getLsbD, BitVec.getLsbD_not]
  by_cases h : i < 32
  · simp [h, show 32 + i < 64 by omega]
  · simp [h]

theorem lo32_not (x : BitVec 64) : lo32 (~~~x) = ~~~(lo32 x) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [lo32_getLsbD, BitVec.getLsbD_not]
  by_cases h : i < 32
  · simp [h, show i < 64 by omega]
  · simp [h]

private theorem bv64_add4_toNat (a b c d : BitVec 64) :
    (a + b + c + d).toNat = (a.toNat + b.toNat + c.toNat + d.toNat) % 2 ^ 64 := by
  simp [BitVec.toNat_add, Nat.add_mod]

private theorem bv64_add5_toNat (a b c d e : BitVec 64) :
    (a + b + c + d + e).toNat = (a.toNat + b.toNat + c.toNat + d.toNat + e.toNat) % 2 ^ 64 := by
  simp [BitVec.toNat_add, Nat.add_mod]

theorem u64_add2_lo (a b : BitVec 64) :
    ((lo32 a).toNat + (lo32 b).toNat) % U32_LIMIT = (lo32 (a + b)).toNat := by
  rw [lo32_toNat, lo32_toNat, lo32_toNat, BitVec.toNat_add]; unfold U32_LIMIT; omega

theorem u64_add2_hi (a b : BitVec 64) :
    ((hi32 a).toNat + (hi32 b).toNat + ((lo32 a).toNat + (lo32 b).toNat) / 4294967296) % U32_LIMIT =
      (hi32 (a + b)).toNat := by
  rw [hi32_toNat, hi32_toNat, hi32_toNat, lo32_toNat, lo32_toNat, BitVec.toNat_add]; unfold U32_LIMIT; omega

theorem u64_add4_lo (a b c d : BitVec 64) :
    ((lo32 a).toNat + (lo32 b).toNat + (lo32 c).toNat + (lo32 d).toNat) % U32_LIMIT =
      (lo32 (a + b + c + d)).toNat := by
  rw [lo32_toNat, lo32_toNat, lo32_toNat, lo32_toNat, lo32_toNat, bv64_add4_toNat]; unfold U32_LIMIT; omega

theorem u64_add4_hi (a b c d : BitVec 64) :
    ((hi32 a).toNat + (hi32 b).toNat + (hi32 c).toNat + (hi32 d).toNat +
      ((lo32 a).toNat + (lo32 b).toNat + (lo32 c).toNat + (lo32 d).toNat) / 4294967296) % U32_LIMIT =
      (hi32 (a + b + c + d)).toNat := by
  rw [hi32_toNat, hi32_toNat, hi32_toNat, hi32_toNat, hi32_toNat,
      lo32_toNat, lo32_toNat, lo32_toNat, lo32_toNat, bv64_add4_toNat]; unfold U32_LIMIT; omega

theorem u64_add5_lo (a b c d e : BitVec 64) :
    ((lo32 a).toNat + (lo32 b).toNat + (lo32 c).toNat + (lo32 d).toNat + (lo32 e).toNat) % U32_LIMIT =
      (lo32 (a + b + c + d + e)).toNat := by
  rw [lo32_toNat, lo32_toNat, lo32_toNat, lo32_toNat, lo32_toNat, lo32_toNat, bv64_add5_toNat]; unfold U32_LIMIT; omega

theorem u64_add5_hi (a b c d e : BitVec 64) :
    ((hi32 a).toNat + (hi32 b).toNat + (hi32 c).toNat + (hi32 d).toNat + (hi32 e).toNat +
      ((lo32 a).toNat + (lo32 b).toNat + (lo32 c).toNat + (lo32 d).toNat + (lo32 e).toNat) / 4294967296) % U32_LIMIT =
      (hi32 (a + b + c + d + e)).toNat := by
  rw [hi32_toNat, hi32_toNat, hi32_toNat, hi32_toNat, hi32_toNat, hi32_toNat,
      lo32_toNat, lo32_toNat, lo32_toNat, lo32_toNat, lo32_toNat, bv64_add5_toNat]; unfold U32_LIMIT; omega

theorem u64_rotr_lt32_hi (x : BitVec 64) (r : Nat) (hr0 : 0 < r) (hr1 : r < 32) :
    ((hi32 x) >>> r) ||| ((lo32 x) <<< (32 - r)) = hi32 (x.rotateRight r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             hi32_getLsbD, lo32_getLsbD, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt (show r < 64 by omega)]
  by_cases h32 : i < 32
  · by_cases hlt : i < 32 - r
    · simp [h32, hlt, show r + i < 32 by omega, show 32 + i < 64 - r by omega, show 32 + (r + i) = r + (32 + i) by omega]
    · simp [h32, hlt, show ¬(r + i < 32) by omega, show 32 + i < 64 by omega, show ¬(32 + i < 64 - r) by omega,
            show i - (32 - r) < 32 by omega, show 32 + i - (64 - r) = i - (32 - r) by omega]
  · simp [h32, show ¬(r + i < 32) by omega]

theorem u64_rotr_lt32_lo (x : BitVec 64) (r : Nat) (hr0 : 0 < r) (hr1 : r < 32) :
    ((lo32 x) >>> r) ||| ((hi32 x) <<< (32 - r)) = lo32 (x.rotateRight r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             hi32_getLsbD, lo32_getLsbD, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt (show r < 64 by omega)]
  by_cases h32 : i < 32
  · by_cases hlt : i < 32 - r
    · simp [h32, hlt, show r + i < 32 by omega, show i < 64 - r by omega]
    · simp [h32, hlt, show ¬(r + i < 32) by omega, show i < 64 - r by omega,
            show i - (32 - r) < 32 by omega, show 32 + (i - (32 - r)) = r + i by omega]
  · simp [h32, show ¬(r + i < 32) by omega]

theorem u64_rotr_gt32_hi (x : BitVec 64) (r : Nat) (hr0 : 32 < r) (hr1 : r < 64) :
    ((lo32 x) >>> (r - 32)) ||| ((hi32 x) <<< (64 - r)) = hi32 (x.rotateRight r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             hi32_getLsbD, lo32_getLsbD, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hr1]
  by_cases h32 : i < 32
  · by_cases hlt : i < 64 - r
    · simp [h32, hlt, show r - 32 + i < 32 by omega, show 32 + i < 64 by omega, show ¬(32 + i < 64 - r) by omega,
            show 32 + i - (64 - r) = r - 32 + i by omega]
    · simp [h32, hlt, show ¬(r - 32 + i < 32) by omega, show 32 + i < 64 by omega, show ¬(32 + i < 64 - r) by omega,
            show i - (64 - r) < 32 by omega, show 32 + (i - (64 - r)) = 32 + i - (64 - r) by omega]
  · simp [h32, show ¬(r - 32 + i < 32) by omega]

theorem u64_rotr_gt32_lo (x : BitVec 64) (r : Nat) (hr0 : 32 < r) (hr1 : r < 64) :
    ((hi32 x) >>> (r - 32)) ||| ((lo32 x) <<< (64 - r)) = lo32 (x.rotateRight r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             hi32_getLsbD, lo32_getLsbD, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hr1]
  by_cases h32 : i < 32
  · by_cases hlt : i < 64 - r
    · simp [h32, hlt, show r - 32 + i < 32 by omega, show 32 + (r - 32 + i) = r + i by omega]
    · simp [h32, hlt, show ¬(r - 32 + i < 32) by omega, show i < 64 by omega, show i - (64 - r) < 32 by omega]
  · simp [h32, show ¬(r - 32 + i < 32) by omega]

theorem u64_ushr_lt32_hi (x : BitVec 64) (r : Nat) (hr1 : r < 32) :
    (hi32 x) >>> r = hi32 (x >>> r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_ushiftRight, hi32_getLsbD]
  by_cases h32 : i < 32
  · by_cases hlt : r + i < 32
    · simp [h32, hlt, show 32 + (r + i) = r + (32 + i) by omega]
    · have hge : 64 ≤ r + (32 + i) := by omega
      have hf : x.getLsbD (r + (32 + i)) = false := by
        simp only [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hge))
      simp [h32, hlt, hf]
  · simp [h32, show ¬(r + i < 32) by omega]

theorem u64_ushr_lt32_lo (x : BitVec 64) (r : Nat) (hr0 : 0 < r) (hr1 : r < 32) :
    ((lo32 x) >>> r) ||| ((hi32 x) <<< (32 - r)) = lo32 (x >>> r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi32_getLsbD, lo32_getLsbD]
  by_cases h32 : i < 32
  · by_cases hlt : i < 32 - r
    · simp [h32, hlt, show r + i < 32 by omega]
    · simp [h32, hlt, show ¬(r + i < 32) by omega, show i - (32 - r) < 32 by omega,
            show 32 + (i - (32 - r)) = r + i by omega]
  · simp [h32, show ¬(r + i < 32) by omega]

theorem u64_rotl_lt32_hi (x : BitVec 64) (r : Nat) (hr0 : 0 < r) (hr1 : r < 32) :
    ((hi32 x) <<< r) ||| ((lo32 x) >>> (32 - r)) = hi32 (x.rotateLeft r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             hi32_getLsbD, lo32_getLsbD, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt (show r < 64 by omega)]
  by_cases h32 : i < 32
  · by_cases hlt : i < r
    · simp [h32, hlt, show 32 - r + i < 32 by omega, show 32 + i < 64 by omega,
            show ¬(32 + i < r) by omega, show 32 + i - r = 32 - r + i by omega]
    · simp [h32, hlt, show ¬(32 - r + i < 32) by omega, show 32 + i < 64 by omega,
            show ¬(32 + i < r) by omega, show i - r < 32 by omega, show 32 + (i - r) = 32 + i - r by omega]
  · simp [h32, show ¬(32 - r + i < 32) by omega]

theorem u64_rotl_lt32_lo (x : BitVec 64) (r : Nat) (hr0 : 0 < r) (hr1 : r < 32) :
    ((lo32 x) <<< r) ||| ((hi32 x) >>> (32 - r)) = lo32 (x.rotateLeft r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             hi32_getLsbD, lo32_getLsbD, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt (show r < 64 by omega)]
  by_cases h32 : i < 32
  · by_cases hlt : i < r
    · simp [h32, hlt, show 32 - r + i < 32 by omega, show 32 + (32 - r + i) = 64 - r + i by omega]
    · simp [h32, hlt, show ¬(32 - r + i < 32) by omega, show i < 64 by omega, show i - r < 32 by omega]
  · simp [h32, show ¬(32 - r + i < 32) by omega]

theorem u64_rotl_gt32_hi (x : BitVec 64) (r : Nat) (hr0 : 32 < r) (hr1 : r < 64) :
    ((lo32 x) <<< (r - 32)) ||| ((hi32 x) >>> (64 - r)) = hi32 (x.rotateLeft r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             hi32_getLsbD, lo32_getLsbD, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hr1]
  by_cases h32 : i < 32
  · by_cases hlt : i < r - 32
    · simp [h32, hlt, show 64 - r + i < 32 by omega, show 32 + i < r by omega, show 32 + (64 - r + i) = 64 - r + (32 + i) by omega]
    · simp [h32, hlt, show ¬(64 - r + i < 32) by omega, show 32 + i < 64 by omega,
            show ¬(32 + i < r) by omega, show i - (r - 32) < 32 by omega, show 32 + i - r = i - (r - 32) by omega]
  · simp [h32, show ¬(64 - r + i < 32) by omega]

theorem u64_rotl_gt32_lo (x : BitVec 64) (r : Nat) (hr0 : 32 < r) (hr1 : r < 64) :
    ((hi32 x) <<< (r - 32)) ||| ((lo32 x) >>> (64 - r)) = lo32 (x.rotateLeft r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             hi32_getLsbD, lo32_getLsbD, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hr1]
  by_cases h32 : i < 32
  · by_cases hlt : i < r - 32
    · simp [h32, hlt, show 64 - r + i < 32 by omega, show i < r by omega]
    · simp [h32, hlt, show ¬(64 - r + i < 32) by omega, show i < r by omega,
            show i - (r - 32) < 32 by omega, show 32 + (i - (r - 32)) = 64 - r + i by omega]
  · simp [h32, show ¬(64 - r + i < 32) by omega]

theorem hi32_concat8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    hi32 (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7) = b0 ++ b1 ++ b2 ++ b3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [hi32_getLsbD, BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    by_cases c1 : i < 8
    · simp [c1, show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
            show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
            show 32 + i - 8 - 8 - 8 - 8 = i by omega]
    · by_cases c2 : i < 16
      · simp [c1, show i - 8 < 8 by omega, show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
              show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
              show ¬(32 + i - 8 - 8 - 8 - 8 < 8) by omega, show 32 + i - 8 - 8 - 8 - 8 - 8 = i - 8 by omega]
      · by_cases c3 : i < 24
        · simp [c1, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
                show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
                show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
                show ¬(32 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                show 32 + i - 8 - 8 - 8 - 8 - 8 - 8 = i - 8 - 8 by omega]
        · simp [c1, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
                show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
                show ¬(32 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                show ¬(32 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show 32 + i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i - 8 - 8 - 8 by omega]
  · have hge : 8 ≤ i - 8 - 8 - 8 := by omega
    have hf : b0.getLsbD (i - 8 - 8 - 8) = false := by
      simp only [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b0.isLt (Nat.pow_le_pow_right (by decide) hge))
    simp [h32, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, hf]

theorem lo32_concat8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    lo32 (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7) = b4 ++ b5 ++ b6 ++ b7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [lo32_getLsbD, BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    by_cases c1 : i < 8
    · simp [c1]
    · by_cases c2 : i < 16
      · simp [c1, show i - 8 < 8 by omega]
      · by_cases c3 : i < 24
        · simp [c1, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega]
        · simp [c1, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 < 8 by omega]
  · have hge : 8 ≤ i - 8 - 8 - 8 := by omega
    have hf : b4.getLsbD (i - 8 - 8 - 8) = false := by
      simp only [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b4.isLt (Nat.pow_le_pow_right (by decide) hge))
    simp [h32, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, hf]

theorem word64_to_bytes (x : BitVec 64) :
    [BitVec.ofNat 8 (((hi32 x).toNat >>> 24) &&& 255),
     BitVec.ofNat 8 (((hi32 x).toNat >>> 16) &&& 255),
     BitVec.ofNat 8 (((hi32 x).toNat >>> 8) &&& 255),
     BitVec.ofNat 8 ((hi32 x).toNat &&& 255),
     BitVec.ofNat 8 (((lo32 x).toNat >>> 24) &&& 255),
     BitVec.ofNat 8 (((lo32 x).toNat >>> 16) &&& 255),
     BitVec.ofNat 8 (((lo32 x).toNat >>> 8) &&& 255),
     BitVec.ofNat 8 ((lo32 x).toNat &&& 255)] = Spec.toByte x.toNat 8 := by
  simp only [Spec.toByte, List.range_succ, List.range_zero, List.nil_append,
             List.map_cons, List.map_nil, List.cons_append]
  have b_eq : ∀ a b : Nat, a % 256 = b % 256 → BitVec.ofNat 8 a = BitVec.ofNat 8 b := fun a b h => by
    apply BitVec.eq_of_toNat_eq; simpa [BitVec.toNat_ofNat] using h
  have h0 : BitVec.ofNat 8 (((hi32 x).toNat >>> 24) &&& 255) = BitVec.ofNat 8 (x.toNat >>> 56) := b_eq _ _ (by
    rw [hi32_toNat, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega)
  have h1 : BitVec.ofNat 8 (((hi32 x).toNat >>> 16) &&& 255) = BitVec.ofNat 8 (x.toNat >>> 48) := b_eq _ _ (by
    rw [hi32_toNat, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega)
  have h2 : BitVec.ofNat 8 (((hi32 x).toNat >>> 8) &&& 255) = BitVec.ofNat 8 (x.toNat >>> 40) := b_eq _ _ (by
    rw [hi32_toNat, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega)
  have h3 : BitVec.ofNat 8 ((hi32 x).toNat &&& 255) = BitVec.ofNat 8 (x.toNat >>> 32) := b_eq _ _ (by
    rw [hi32_toNat, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow]; omega)
  have h4 : BitVec.ofNat 8 (((lo32 x).toNat >>> 24) &&& 255) = BitVec.ofNat 8 (x.toNat >>> 24) := b_eq _ _ (by
    rw [lo32_toNat, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega)
  have h5 : BitVec.ofNat 8 (((lo32 x).toNat >>> 16) &&& 255) = BitVec.ofNat 8 (x.toNat >>> 16) := b_eq _ _ (by
    rw [lo32_toNat, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega)
  have h6 : BitVec.ofNat 8 (((lo32 x).toNat >>> 8) &&& 255) = BitVec.ofNat 8 (x.toNat >>> 8) := b_eq _ _ (by
    rw [lo32_toNat, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega)
  have h7 : BitVec.ofNat 8 ((lo32 x).toNat &&& 255) = BitVec.ofNat 8 (x.toNat >>> 0) := b_eq _ _ (by
    rw [lo32_toNat, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow]; omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem bv32_pack4_le (b0 b1 b2 b3 : BitVec 8) :
    (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
     (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)) =
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32) := by
  rw [← bv32_concat4 b3 b2 b1 b0]
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp [BitVec.getLsbD_or, Bool.or_assoc, Bool.or_comm]

theorem bv64_pack8_le (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    let x : BitVec 64 := b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| (b2.zeroExtend 64 <<< 16) |||
      (b3.zeroExtend 64 <<< 24) ||| (b4.zeroExtend 64 <<< 32) ||| (b5.zeroExtend 64 <<< 40) |||
      (b6.zeroExtend 64 <<< 48) ||| (b7.zeroExtend 64 <<< 56)
    hi32 x = (b7 ++ b6 ++ b5 ++ b4 : BitVec 32) ∧ lo32 x = (b3 ++ b2 ++ b1 ++ b0 : BitVec 32) := by
  have h8 : ∀ (b : BitVec 8) (k : Nat), 8 ≤ k → b.getLsbD k = false := fun b k hk => by
    simp only [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hk))
  have hl : ∀ {w : Nat} (b : BitVec 8) (s i : Nat), i < w →
      ((b.zeroExtend w <<< s).getLsbD i) = (decide (s ≤ i ∧ i < s + 8) && b.getLsbD (i - s)) := by
    intro w b s i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases hs : i < s
    · simp [hs, show ¬(s ≤ i ∧ i < s + 8) by omega]
    · by_cases h8' : i < s + 8
      · simp [hs, show s ≤ i ∧ i < s + 8 by omega, show i - s < w by omega]
      · simp [hs, show ¬(s ≤ i ∧ i < s + 8) by omega, h8 b (i - s) (by omega)]
  have h0 : ∀ {w : Nat} (b : BitVec 8) (i : Nat), i < w →
      (b.zeroExtend w).getLsbD i = (decide (i < 8) && b.getLsbD i) := by
    intro w b i hi; simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h : i < 8
    · simp [h]
    · simp [h, h8 b i (by omega)]
  constructor
  · rw [← bv32_pack4_le b4 b5 b6 b7]
    apply BitVec.eq_of_getLsbD_eq; intro i
    by_cases h32 : i < 32
    · have hi64 : 32 + i < 64 := by omega
      simp only [hi32_getLsbD, h32, decide_true, Bool.true_and, BitVec.getLsbD_or,
                 hl _ _ (32 + i) hi64, h0 _ (32 + i) hi64, hl _ _ i h32, h0 _ i h32]
      simp only [show ¬(32 + i < 8) by omega, show ¬(8 ≤ 32 + i ∧ 32 + i < 16) by omega,
                 show ¬(16 ≤ 32 + i ∧ 32 + i < 24) by omega, show ¬(24 ≤ 32 + i ∧ 32 + i < 32) by omega,
                 decide_false, Bool.false_and, Bool.false_or]
      have h32_40 : (32 ≤ 32 + i ∧ 32 + i < 40) ↔ i < 8 := by omega
      have h40_48 : (40 ≤ 32 + i ∧ 32 + i < 48) ↔ (8 ≤ i ∧ i < 16) := by omega
      have h48_56 : (48 ≤ 32 + i ∧ 32 + i < 56) ↔ (16 ≤ i ∧ i < 24) := by omega
      have h56_64 : (56 ≤ 32 + i ∧ 32 + i < 64) ↔ (24 ≤ i ∧ i < 32) := by omega
      simp only [h32_40, h40_48, h48_56, h56_64, show 32 + i - 32 = i by omega,
                 show 32 + i - 40 = i - 8 by omega, show 32 + i - 48 = i - 16 by omega,
                 show 32 + i - 56 = i - 24 by omega]; simp [h32]
    · simp [hi32_getLsbD, h32]
  · rw [← bv32_pack4_le b0 b1 b2 b3]
    apply BitVec.eq_of_getLsbD_eq; intro i
    by_cases h32 : i < 32
    · have hi64 : i < 64 := by omega
      simp only [lo32_getLsbD, h32, decide_true, Bool.true_and, BitVec.getLsbD_or,
                 hl _ _ i hi64, h0 _ i hi64, hl _ _ i h32, h0 _ i h32]
      simp [show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
            show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [lo32_getLsbD, h32]

end Proofs.U64Pair
