import Spec.Sha256
import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Primitives
import Proofs.Hashes

/-!
# Verification of Pure-TS SHA-256, HMAC-SHA-256, and bytesEqualCore

Proves Generated.Primitives.{sha256Core, hmacSha256Core, bytesEqualCore}
equal Spec.{sha256, hmacSha256} and byte-list equality with zero sorry
and only standard Lean axioms.
-/

namespace Proofs.PrimSha256

open CoreTS Spec Generated.Primitives

/-! ## Clean CoreTS evaluation helpers (reused by SHA-512 & SHAKE256 proofs) -/

theorem pure_eq_ok {α} (x : α) : (pure x : TSM α) = .ok x := rfl

theorem tsAdd_ok {a b : Nat} (h : a + b ≤ MAX_SAFE_INT) : tsAdd a b = .ok (a + b) := by
  unfold tsAdd; simp [show a ≤ MAX_SAFE_INT ∧ b ≤ MAX_SAFE_INT ∧ a + b ≤ MAX_SAFE_INT by omega]

theorem tsSub_ok {a b : Nat} (ha : a ≤ MAX_SAFE_INT) (h : b ≤ a) : tsSub a b = .ok (a - b) := by
  unfold tsSub; simp [show a ≤ MAX_SAFE_INT ∧ b ≤ MAX_SAFE_INT ∧ b ≤ a by omega]

theorem tsMul_ok {a b : Nat} (ha : a ≤ MAX_SAFE_INT) (hb : b ≤ MAX_SAFE_INT) (hab : a * b ≤ MAX_SAFE_INT) :
    tsMul a b = .ok (a * b) := by
  unfold tsMul; simp only [ha, hb, hab, and_self, ↓reduceIte]

theorem tsDivFloor_ok {a b : Nat} (ha : a ≤ MAX_SAFE_INT) (hb : b ≤ MAX_SAFE_INT) (hpos : 0 < b) :
    tsDivFloor a b = .ok (a / b) := by
  unfold tsDivFloor; simp only [ha, hb, hpos, and_self, ↓reduceIte]

theorem tsMod_ok {a b : Nat} (ha : a ≤ MAX_SAFE_INT) (hb : b ≤ MAX_SAFE_INT) (hpos : 0 < b) :
    tsMod a b = .ok (a % b) := by
  unfold tsMod; simp only [ha, hb, hpos, and_self, ↓reduceIte]

theorem tsU32_ok {a : Nat} (ha : a ≤ MAX_SAFE_INT) : tsU32 a = .ok (a % U32_LIMIT) := by
  unfold tsU32; simp only [ha, ↓reduceIte]

theorem tsU32_bv {x : BitVec 32} : tsU32 x.toNat = .ok x.toNat := by
  have hx := x.isLt
  rw [tsU32_ok (by unfold MAX_SAFE_INT; omega), Nat.mod_eq_of_lt (by unfold U32_LIMIT; omega)]

theorem tsUshr32_ok {a s : Nat} (ha : a < U32_LIMIT) (hs : s < 32) : tsUshr32 a s = .ok (a >>> s) := by
  unfold tsUshr32; simp only [ha, hs, and_self, ↓reduceIte]

theorem tsU32Shl_ok {a s : Nat} (ha : a < U32_LIMIT) (hs : s < 32) :
    tsU32Shl a s = .ok ((a <<< s) % U32_LIMIT) := by
  unfold tsU32Shl; simp only [ha, hs, and_self, ↓reduceIte]

theorem tsBitAnd32_ok {a b : Nat} (ha : a < U32_LIMIT) (hb : b < U32_LIMIT) :
    tsBitAnd32 a b = .ok (a &&& b) := by
  unfold tsBitAnd32; simp only [ha, hb, and_self, ↓reduceIte]

theorem tsBitXor32_ok {a b : Nat} (ha : a < U32_LIMIT) (hb : b < U32_LIMIT) :
    tsBitXor32 a b = .ok (a ^^^ b) := by
  unfold tsBitXor32; simp only [ha, hb, and_self, ↓reduceIte]

theorem tsU32BitOr_ok {a b : Nat} (ha : a < U32_LIMIT) (hb : b < U32_LIMIT) :
    tsU32BitOr a b = .ok (a ||| b) := by
  unfold tsU32BitOr; simp only [ha, hb, and_self, ↓reduceIte]

theorem tsU32BitNot_ok {a : Nat} (ha : a < U32_LIMIT) :
    tsU32BitNot a = .ok ((U32_LIMIT - 1) - a) := by
  unfold tsU32BitNot; simp only [ha, ↓reduceIte]

theorem tsBytesLen_ok {b : Spec.Bytes} (h : b.length ≤ MAX_SAFE_INT) : tsBytesLen b = .ok b.length := by
  unfold tsBytesLen; simp only [h, ↓reduceIte]

theorem tsBytesGet_ok {b : Spec.Bytes} {i : Nat} (h : i < b.length) : tsBytesGet b i = .ok (b[i]'h).toNat := by
  unfold tsBytesGet; simp only [h, ↓reduceDIte]

theorem tsArrGet_ok {xs : List Nat} {i : Nat} (h : i < xs.length) : tsArrGet xs i = .ok (xs[i]'h) := by
  unfold tsArrGet; simp only [h, ↓reduceDIte]

theorem tsArrGet_map_bv32 (w : List (BitVec 32)) (i : Nat) (hi : i < w.length) :
    tsArrGet (w.map BitVec.toNat) i = .ok (w[i]!).toNat := by
  rw [tsArrGet_ok (by simp [hi]), List.getElem_map, getElem!_pos w i hi]

theorem tsBigOfNum_ok {a : Nat} (h : a ≤ MAX_SAFE_INT) : tsBigOfNum a = .ok a := by
  unfold tsBigOfNum; simp only [h, ↓reduceIte]

theorem tsNumOfBig_ok {a : Nat} (h : a ≤ MAX_SAFE_INT) : tsNumOfBig a = .ok a := by
  unfold tsNumOfBig; simp only [h, ↓reduceIte]

theorem u32_lt (w : BitVec 32) : w.toNat < U32_LIMIT := by
  have := w.isLt; unfold U32_LIMIT; omega

theorem u32_safe (w : BitVec 32) : w.toNat ≤ MAX_SAFE_INT := by
  have := w.isLt; unfold MAX_SAFE_INT; omega

theorem u32_bv_xor (a b : BitVec 32) : a.toNat ^^^ b.toNat = (a ^^^ b).toNat := by simp [BitVec.toNat_xor]
theorem u32_bv_and (a b : BitVec 32) : a.toNat &&& b.toNat = (a &&& b).toNat := by simp [BitVec.toNat_and]
theorem u32_bv_or (a b : BitVec 32) : a.toNat ||| b.toNat = (a ||| b).toNat := by simp [BitVec.toNat_or]
theorem u32_bv_not (a : BitVec 32) : (U32_LIMIT - 1) - a.toNat = (~~~a).toNat := by rw [BitVec.toNat_not]; rfl
theorem u32_bv_add (a b : BitVec 32) : (a.toNat + b.toNat) % U32_LIMIT = (a + b).toNat := by simp [BitVec.toNat_add, U32_LIMIT]
theorem u32_bv_add4 (a b c d : BitVec 32) : (a.toNat + b.toNat + c.toNat + d.toNat) % U32_LIMIT = (a + b + c + d).toNat := by
  simp [BitVec.toNat_add, U32_LIMIT, Nat.add_mod]
theorem u32_bv_add5 (a b c d e : BitVec 32) : (a.toNat + b.toNat + c.toNat + d.toNat + e.toNat) % U32_LIMIT = (a + b + c + d + e).toNat := by
  simp [BitVec.toNat_add, U32_LIMIT, Nat.add_mod]

theorem bv32_rotr_eq (x : BitVec 32) (r : Nat) (hr0 : 0 < r) (hr1 : r < 32) :
    (x >>> r) ||| (x <<< (32 - r)) = x.rotateRight r := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
             BitVec.getElem_rotateRight, Nat.mod_eq_of_lt hr1]
  by_cases hlt : i < 32 - r
  · have hlt2 : r + i < 32 := by omega
    simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, ↓reduceDIte]
    exact BitVec.getLsbD_eq_getElem hlt2
  · have hge : 32 ≤ r + i := by omega
    have hfalse : x.getLsbD (r + i) = false := by simp only [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hge))
    simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hfalse, Bool.false_or, ↓reduceDIte]

theorem rotr32_correct (x : BitVec 32) (r : Nat) (hr0 : 0 < r) (hr1 : r < 32) :
    rotr32 x.toNat r = .ok (x.rotateRight r).toNat := by
  unfold rotr32
  rw [tsUshr32_ok (u32_lt x) hr1, bind_ok,
      tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
      tsU32Shl_ok (u32_lt x) (by omega), bind_ok,
      show x.toNat >>> r = (x >>> r).toNat from by simp [BitVec.toNat_ushiftRight],
      show (x.toNat <<< (32 - r)) % U32_LIMIT = (x <<< (32 - r)).toNat from by simp [BitVec.toNat_shiftLeft, U32_LIMIT],
      tsU32BitOr_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_or, bv32_rotr_eq x r hr0 hr1, tsU32_bv]

theorem primToByteBig_correct (value len : Nat) (hlen : len * 8 ≤ MAX_SAFE_INT) :
    primToByteBig value len = .ok (Spec.toByte value len) := by
  unfold primToByteBig
  rw [tsMapRange_eq_map _ (fun i => (value >>> ((len - 1 - i) * 8)) &&& 255) len (by unfold MAX_SAFE_INT at *; omega)]
  · rw [bind_ok]
    have hall : ((List.range len).map (fun i => (value >>> ((len - 1 - i) * 8)) &&& 255)).all (· < 256) = true := by
      rw [List.all_eq_true]; intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩
      have hlt : (value >>> ((len - 1 - i) * 8)) &&& 255 < 256 := by
        rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; exact Nat.mod_lt _ (by decide)
      exact decide_eq_true hlt
    simp only [tsBytesFromNums, hall, ↓reduceIte, List.map_map]
    congr 1; unfold Spec.toByte; apply List.map_congr_left; intro i _
    simp only [Function.comp]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod, Nat.mul_comm 8 (len - 1 - i)]
  · intro j hj
    have hmul_le : (len - 1 - j) * 8 ≤ MAX_SAFE_INT := by
      have : (len - 1 - j) * 8 ≤ len * 8 := Nat.mul_le_mul_right 8 (by omega); omega
    have hand_le : (value >>> ((len - 1 - j) * 8)) &&& 255 ≤ MAX_SAFE_INT := by
      rw [Nat.and_two_pow_sub_one_eq_mod _ 8]
      have := Nat.mod_lt (value >>> ((len - 1 - j) * 8)) (show 0 < 2 ^ 8 by decide)
      unfold MAX_SAFE_INT; omega
    rw [tsSub_ok (by unfold MAX_SAFE_INT at *; omega) (by omega), bind_ok,
        tsSub_ok (by unfold MAX_SAFE_INT at *; omega) (by omega), bind_ok,
        tsMul_ok (by unfold MAX_SAFE_INT at *; omega) (by unfold MAX_SAFE_INT; omega) hmul_le, bind_ok,
        tsBigOfNum_ok hmul_le, bind_ok]
    dsimp only
    rw [show tsBigShr value ((len - 1 - j) * 8) = .ok (value >>> ((len - 1 - j) * 8)) from rfl, bind_ok,
        show tsBigBitAnd (value >>> ((len - 1 - j) * 8)) 255 = .ok ((value >>> ((len - 1 - j) * 8)) &&& 255) from rfl, bind_ok,
        tsNumOfBig_ok hand_le]

theorem sha256Pad_correct (msg : Spec.Bytes) (hmsg : msg.length ≤ 2 ^ 49) :
    sha256Pad msg = .ok (SHA256.pad msg) := by
  unfold sha256Pad SHA256.pad
  have hl : msg.length ≤ MAX_SAFE_INT := by unfold MAX_SAFE_INT; omega
  have hm : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [tsBytesLen_ok hl, bind_ok,
      tsMod_ok hl (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
      tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
      tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok]
  dsimp only
  rw [bind_ok, tsBigOfNum_ok hl, bind_ok,
      show tsBigShl msg.length 3 = .ok (msg.length <<< 3) from rfl, bind_ok]
  have h128 : tsBytesFromNums [128] = .ok [0x80#8] := rfl
  rw [h128, bind_ok]
  have hzero : tsZeroBytes ((119 - msg.length % 64) % 64) = .ok (List.replicate ((119 - msg.length % 64) % 64) 0#8) := by
    unfold tsZeroBytes
    simp only [show (119 - msg.length % 64) % 64 ≤ MAX_SAFE_INT by
      have := Nat.mod_lt (119 - msg.length % 64) (show 0 < 64 by decide); unfold MAX_SAFE_INT; omega, ↓reduceIte]
  rw [hzero, bind_ok, primToByteBig_correct _ 8 (by unfold MAX_SAFE_INT; omega), bind_ok]
  simp only [tsBytesConcat, List.flatten, List.append_eq, List.append_nil, List.append_assoc]
  have hsh : msg.length <<< 3 = 8 * msg.length := by rw [Nat.shiftLeft_eq]; omega
  have hmod2 : (119 - msg.length % 64) % 64 = (64 - (msg.length + 9) % 64) % 64 := by omega
  rw [hsh, hmod2]

private theorem K256_eq : K256 = SHA256.K.map BitVec.toNat := by rfl
private theorem H256_eq : H256 = SHA256.H0.map BitVec.toNat := by rfl

theorem bv32_pack4 (b0 b1 b2 b3 : BitVec 8) :
    ((BitVec.ofNat 32 b0.toNat <<< 24) ||| (BitVec.ofNat 32 b1.toNat <<< 16) |||
     (BitVec.ofNat 32 b2.toNat <<< 8) ||| BitVec.ofNat 32 b3.toNat) =
    (b0.zeroExtend 32 <<< 24) ||| (b1.zeroExtend 32 <<< 16) |||
    (b2.zeroExtend 32 <<< 8) ||| b3.zeroExtend 32 := by
  have hz : ∀ b : BitVec 8, BitVec.ofNat 32 b.toNat = b.zeroExtend 32 := by
    intro b; apply BitVec.eq_of_toNat_eq
    have hlt : b.toNat < 2 ^ 32 := by have := b.isLt; omega
    simp [Nat.mod_eq_of_lt hlt]
  rw [hz b0, hz b1, hz b2, hz b3]

theorem bv32_concat4 (b0 b1 b2 b3 : BitVec 8) :
    ((b0.zeroExtend 32 <<< 24) ||| (b1.zeroExtend 32 <<< 16) |||
     (b2.zeroExtend 32 <<< 8) ||| b3.zeroExtend 32) =
    (b0 ++ b1 ++ b2 ++ b3 : BitVec 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  have h8 : ∀ (b : BitVec 8) (k : Nat), 8 ≤ k → b.getLsbD k = false := fun b k hk => by
    simp only [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hk))
  by_cases c1 : i < 8
  · simp [c1, show i < 32 by omega, show i < 16 by omega, show i < 24 by omega]
  · by_cases c2 : i < 16
    · simp [c1, c2, h8 b3 i (by omega), show i < 32 by omega, show i < 24 by omega, show i - 8 < 8 by omega, show i - 8 < 32 by omega]
    · by_cases c3 : i < 24
      · simp [c1, c2, c3, h8 b3 i (by omega), h8 b2 (i - 8) (by omega), show i < 32 by omega, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega, show i - 16 < 32 by omega, show i - 8 - 8 = i - 16 by omega]
      · by_cases c4 : i < 32
        · simp [c1, c2, c3, c4, h8 b3 i (by omega), h8 b2 (i - 8) (by omega), h8 b1 (i - 16) (by omega), show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show i - 24 < 32 by omega, show i - 8 - 8 - 8 = i - 24 by omega]
        · simp [c1, c2, c3, c4]

theorem pack4_bytes_be (b0 b1 b2 b3 : BitVec 8) :
    (do
      let t3 ← tsU32Shl b0.toNat 24
      let t6 ← tsU32Shl b1.toNat 16
      let t7 ← tsU32BitOr t3 t6
      let t10 ← tsU32Shl b2.toNat 8
      let t11 ← tsU32BitOr t7 t10
      let t14 ← tsU32BitOr t11 b3.toNat
      tsU32 t14) =
    .ok ((b0 ++ b1 ++ b2 ++ b3 : BitVec 32).toNat) := by
  have hb0 : b0.toNat < U32_LIMIT := by have := b0.isLt; unfold U32_LIMIT; omega
  have hb1 : b1.toNat < U32_LIMIT := by have := b1.isLt; unfold U32_LIMIT; omega
  have hb2 : b2.toNat < U32_LIMIT := by have := b2.isLt; unfold U32_LIMIT; omega
  have hb3 : b3.toNat < U32_LIMIT := by have := b3.isLt; unfold U32_LIMIT; omega
  have mod_eq : ∀ x : Nat, x < U32_LIMIT → x % 4294967296 = x := fun x hx => Nat.mod_eq_of_lt hx
  rw [tsU32Shl_ok hb0 (by decide), bind_ok, tsU32Shl_ok hb1 (by decide), bind_ok]
  have s0 : (b0.toNat <<< 24) % U32_LIMIT = (BitVec.ofNat 32 b0.toNat <<< 24).toNat := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, U32_LIMIT, mod_eq _ hb0]
  have s1 : (b1.toNat <<< 16) % U32_LIMIT = (BitVec.ofNat 32 b1.toNat <<< 16).toNat := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, U32_LIMIT, mod_eq _ hb1]
  have s2 : (b2.toNat <<< 8) % U32_LIMIT = (BitVec.ofNat 32 b2.toNat <<< 8).toNat := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, U32_LIMIT, mod_eq _ hb2]
  have s3 : b3.toNat = (BitVec.ofNat 32 b3.toNat).toNat := by simp only [BitVec.toNat_ofNat, mod_eq _ hb3]
  rw [s0, s1, tsU32BitOr_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_or]
  rw [tsU32Shl_ok hb2 (by decide), bind_ok, s2, tsU32BitOr_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_or]
  rw [s3, tsU32BitOr_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_or, tsU32_bv, bv32_pack4, bv32_concat4]

theorem nat_repeat_eq_foldl {α} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f n x = (List.range n).foldl (fun a _ => f a) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.repeat, ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem scheduleStep256_len (w : List SHA256.Word) : (SHA256.scheduleStep w).length = w.length + 1 := by
  simp [SHA256.scheduleStep]

private theorem schedule256_prefix_len (init : List SHA256.Word) (hinit : init.length = 16) (k : Nat) :
    ((List.range k).foldl (fun w _ => SHA256.scheduleStep w) init).length = 16 + k := by
  induction k with
  | zero => simp [hinit]
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, scheduleStep256_len, ih]; omega

private theorem sha256_sched_step_ok (wk : List SHA256.Word) (t : Nat) (ht : t < 48) (hlen : wk.length = 16 + t) :
    (do
      let __t16 ← tsAdd t 16
      let idx : Nat := __t16
      let __t17 ← tsSub idx 15
      let __el18 ← tsArrGet (wk.map BitVec.toNat) __t17
      let x : Nat := __el18
      let __t19 ← tsSub idx 2
      let __el20 ← tsArrGet (wk.map BitVec.toNat) __t19
      let y : Nat := __el20
      let __r21 ← rotr32 x 7
      let __r22 ← rotr32 x 18
      let __t23 ← tsBitXor32 __r21 __r22
      let __t24 ← tsUshr32 x 3
      let __t25 ← tsBitXor32 __t23 __t24
      let __u3226 ← tsU32 __t25
      let s0 : Nat := __u3226
      let __r27 ← rotr32 y 17
      let __r28 ← rotr32 y 19
      let __t29 ← tsBitXor32 __r27 __r28
      let __t30 ← tsUshr32 y 10
      let __t31 ← tsBitXor32 __t29 __t30
      let __u3232 ← tsU32 __t31
      let s1 : Nat := __u3232
      let __t33 ← tsSub idx 7
      let __el34 ← tsArrGet (wk.map BitVec.toNat) __t33
      let __t35 ← tsAdd s1 __el34
      let __t36 ← tsAdd __t35 s0
      let __t37 ← tsSub idx 16
      let __el38 ← tsArrGet (wk.map BitVec.toNat) __t37
      let __t39 ← tsAdd __t36 __el38
      let __u3240 ← tsU32 __t39
      pure (wk.map BitVec.toNat ++ [__u3240])) =
    .ok ((SHA256.scheduleStep wk).map BitVec.toNat) := by
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok]; dsimp only
  rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
      show t + 16 - 15 = t + 1 by omega, tsArrGet_map_bv32 wk (t + 1) (by omega), bind_ok]
  rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
      show t + 16 - 2 = t + 14 by omega, tsArrGet_map_bv32 wk (t + 14) (by omega), bind_ok]
  let x := wk[t + 1]!; let y := wk[t + 14]!
  rw [rotr32_correct x 7 (by decide) (by decide), bind_ok,
      rotr32_correct x 18 (by decide) (by decide), bind_ok,
      tsBitXor32_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_xor,
      tsUshr32_ok (u32_lt x) (by decide), bind_ok,
      show x.toNat >>> 3 = (x >>> 3).toNat from by simp [BitVec.toNat_ushiftRight],
      tsBitXor32_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_xor, tsU32_bv, bind_ok]
  rw [rotr32_correct y 17 (by decide) (by decide), bind_ok,
      rotr32_correct y 19 (by decide) (by decide), bind_ok,
      tsBitXor32_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_xor,
      tsUshr32_ok (u32_lt y) (by decide), bind_ok,
      show y.toNat >>> 10 = (y >>> 10).toNat from by simp [BitVec.toNat_ushiftRight],
      tsBitXor32_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_xor, tsU32_bv, bind_ok]
  rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
      show t + 16 - 7 = t + 9 by omega, tsArrGet_map_bv32 wk (t + 9) (by omega), bind_ok]
  let w7 := wk[t + 9]!; let w16 := wk[t]!
  have hs0_lt := (SHA256.ssig0 x).isLt; have hs1_lt := (SHA256.ssig1 y).isLt
  have hw7_lt := w7.isLt; have hw16_lt := w16.isLt
  rw [show (y.rotateRight 17 ^^^ y.rotateRight 19 ^^^ y >>> 10) = SHA256.ssig1 y from rfl,
      show (x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3) = SHA256.ssig0 x from rfl]
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
      show t + 16 - 16 = t by omega, tsArrGet_map_bv32 wk t (by omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u32_bv_add4, pure_eq_ok]
  simp only [SHA256.scheduleStep, List.map_append, List.map_singleton, hlen]
  rw [show 16 + t - 2 = t + 14 by omega, show 16 + t - 7 = t + 9 by omega,
      show 16 + t - 15 = t + 1 by omega, show 16 + t - 16 = t by omega]

private theorem sha256_round_step_ok (w : List SHA256.Word) (hw_len : w.length = 64)
    (a b c d e f g h : SHA256.Word) (t : Nat) (ht : t < 64) :
    (do
      let __r49 ← rotr32 e.toNat 6; let __r50 ← rotr32 e.toNat 11
      let __t51 ← tsBitXor32 __r49 __r50; let __r52 ← rotr32 e.toNat 25
      let __t53 ← tsBitXor32 __t51 __r52; let __u3254 ← tsU32 __t53
      let S1 : Nat := __u3254
      let __t55 ← tsBitAnd32 e.toNat f.toNat; let __not56 ← tsU32BitNot e.toNat
      let __u3257 ← tsU32 __not56; let __t58 ← tsBitAnd32 __u3257 g.toNat
      let __t59 ← tsBitXor32 __t55 __t58; let __u3260 ← tsU32 __t59
      let ch : Nat := __u3260
      let __t61 ← tsAdd h.toNat S1; let __t62 ← tsAdd __t61 ch
      let __el63 ← tsArrGet K256 t; let __t64 ← tsAdd __t62 __el63
      let __el65 ← tsArrGet (w.map BitVec.toNat) t; let __t66 ← tsAdd __t64 __el65
      let __u3267 ← tsU32 __t66; let t1 : Nat := __u3267
      let __r68 ← rotr32 a.toNat 2; let __r69 ← rotr32 a.toNat 13
      let __t70 ← tsBitXor32 __r68 __r69; let __r71 ← rotr32 a.toNat 22
      let __t72 ← tsBitXor32 __t70 __r71; let __u3273 ← tsU32 __t72
      let S0 : Nat := __u3273
      let __t74 ← tsBitAnd32 a.toNat b.toNat; let __t75 ← tsBitAnd32 a.toNat c.toNat
      let __t76 ← tsBitXor32 __t74 __t75; let __t77 ← tsBitAnd32 b.toNat c.toNat
      let __t78 ← tsBitXor32 __t76 __t77; let __u3279 ← tsU32 __t78
      let maj : Nat := __u3279
      let __t80 ← tsAdd S0 maj; let __u3281 ← tsU32 __t80; let t2 : Nat := __u3281
      let __t82 ← tsAdd d.toNat t1; let __u3283 ← tsU32 __t82
      let __t84 ← tsAdd t1 t2; let __u3285 ← tsU32 __t84
      pure (g.toNat, f.toNat, e.toNat, __u3283, c.toNat, b.toNat, a.toNat, __u3285)) =
    .ok (let r := SHA256.round w (a, b, c, d, e, f, g, h) t
         (r.2.2.2.2.2.2.2.toNat, r.2.2.2.2.2.2.1.toNat, r.2.2.2.2.2.1.toNat, r.2.2.2.2.1.toNat,
          r.2.2.2.1.toNat, r.2.2.1.toNat, r.2.1.toNat, r.1.toNat)) := by
  rw [rotr32_correct e 6 (by decide) (by decide), bind_ok,
      rotr32_correct e 11 (by decide) (by decide), bind_ok,
      tsBitXor32_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_xor,
      rotr32_correct e 25 (by decide) (by decide), bind_ok,
      tsBitXor32_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_xor, tsU32_bv, bind_ok]; dsimp only
  rw [tsBitAnd32_ok (u32_lt e) (u32_lt f), bind_ok, u32_bv_and,
      tsU32BitNot_ok (u32_lt e), bind_ok, u32_bv_not, tsU32_bv, bind_ok,
      tsBitAnd32_ok (u32_lt _) (u32_lt g), bind_ok, u32_bv_and,
      tsBitXor32_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_xor, tsU32_bv, bind_ok]
  have hkt : tsArrGet K256 t = .ok (SHA256.K[t]!).toNat := by
    rw [K256_eq]; exact tsArrGet_map_bv32 SHA256.K t (by simp [SHA256.K]; omega)
  have hwt : tsArrGet (w.map BitVec.toNat) t = .ok (w[t]!).toNat := tsArrGet_map_bv32 w t (by omega)
  rw [show (e.rotateRight 6 ^^^ e.rotateRight 11 ^^^ e.rotateRight 25) = SHA256.bsig1 e from rfl,
      show ((e &&& f) ^^^ (~~~e &&& g)) = SHA256.ch e f g from rfl]
  have h1 := h.isLt; have h2 := (SHA256.bsig1 e).isLt; have h3 := (SHA256.ch e f g).isLt
  have h4 := (SHA256.K[t]!).isLt; have h5 := (w[t]!).isLt
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      hkt, bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      hwt, bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u32_bv_add5]
  let t1 := h + SHA256.bsig1 e + SHA256.ch e f g + SHA256.K[t]! + w[t]!
  rw [rotr32_correct a 2 (by decide) (by decide), bind_ok,
      rotr32_correct a 13 (by decide) (by decide), bind_ok,
      tsBitXor32_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_xor,
      rotr32_correct a 22 (by decide) (by decide), bind_ok,
      tsBitXor32_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_xor, tsU32_bv, bind_ok]
  rw [tsBitAnd32_ok (u32_lt a) (u32_lt b), bind_ok, u32_bv_and,
      tsBitAnd32_ok (u32_lt a) (u32_lt c), bind_ok, u32_bv_and,
      tsBitXor32_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_xor,
      tsBitAnd32_ok (u32_lt b) (u32_lt c), bind_ok, u32_bv_and,
      tsBitXor32_ok (u32_lt _) (u32_lt _), bind_ok, u32_bv_xor, tsU32_bv, bind_ok]
  rw [show (a.rotateRight 2 ^^^ a.rotateRight 13 ^^^ a.rotateRight 22) = SHA256.bsig0 a from rfl,
      show ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)) = SHA256.maj a b c from rfl]
  have h6 := (SHA256.bsig0 a).isLt; have h7 := (SHA256.maj a b c).isLt
  have h8 := d.isLt; have h9 := t1.isLt
  let t2 := SHA256.bsig0 a + SHA256.maj a b c
  have h10 := t2.isLt
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u32_bv_add]
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u32_bv_add]
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u32_bv_add, pure_eq_ok]; rfl

theorem sha256Compress_correct (st : List SHA256.Word) (block : Spec.Bytes)
    (hst : st.length = 8) (hbl : block.length = 64) :
    sha256Compress (st.map BitVec.toNat) block = .ok ((SHA256.compress st block).map BitVec.toNat) := by
  unfold sha256Compress
  have hw0 : tsMapRange 16 (fun i => do
      let __t1 ← tsMul 4 i; let j : Nat := __t1
      let __el2 ← tsBytesGet block j; let __t3 ← tsU32Shl __el2 24
      let __t4 ← tsAdd j 1; let __el5 ← tsBytesGet block __t4; let __t6 ← tsU32Shl __el5 16
      let __t7 ← tsU32BitOr __t3 __t6
      let __t8 ← tsAdd j 2; let __el9 ← tsBytesGet block __t8; let __t10 ← tsU32Shl __el9 8
      let __t11 ← tsU32BitOr __t7 __t10
      let __t12 ← tsAdd j 3; let __el13 ← tsBytesGet block __t12
      let __t14 ← tsU32BitOr __t11 __el13; let __u3215 ← tsU32 __t14; pure __u3215) =
      .ok ((SHA256.blockWords block).map BitVec.toNat) := by
    rw [tsMapRange_eq_map _ (fun i => (SHA256.word block (4 * i)).toNat) 16 (by unfold MAX_SAFE_INT; omega)]
    · simp [SHA256.blockWords, List.map_map, Function.comp]
    · intro i hi
      rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]; dsimp only
      have hj0 : 4 * i < block.length := by omega
      have hj1 : 4 * i + 1 < block.length := by omega
      have hj2 : 4 * i + 2 < block.length := by omega
      have hj3 : 4 * i + 3 < block.length := by omega
      have hb0 : (block[4 * i]'hj0).toNat < U32_LIMIT := by have := (block[4 * i]'hj0).isLt; unfold U32_LIMIT; omega
      have hb1 : (block[4 * i + 1]'hj1).toNat < U32_LIMIT := by have := (block[4 * i + 1]'hj1).isLt; unfold U32_LIMIT; omega
      have hb2 : (block[4 * i + 2]'hj2).toNat < U32_LIMIT := by have := (block[4 * i + 2]'hj2).isLt; unfold U32_LIMIT; omega
      have hb3 : (block[4 * i + 3]'hj3).toNat < U32_LIMIT := by have := (block[4 * i + 3]'hj3).isLt; unfold U32_LIMIT; omega
      have hp := pack4_bytes_be (block[4 * i]'hj0) (block[4 * i + 1]'hj1) (block[4 * i + 2]'hj2) (block[4 * i + 3]'hj3)
      rw [tsU32Shl_ok hb0 (by decide), bind_ok, tsU32Shl_ok hb1 (by decide), bind_ok] at hp
      have hlt0 : ((block[4 * i]'hj0).toNat <<< 24) % U32_LIMIT < U32_LIMIT := Nat.mod_lt _ (by decide)
      have hlt1 : ((block[4 * i + 1]'hj1).toNat <<< 16) % U32_LIMIT < U32_LIMIT := Nat.mod_lt _ (by decide)
      have hlt2 : ((block[4 * i + 2]'hj2).toNat <<< 8) % U32_LIMIT < U32_LIMIT := Nat.mod_lt _ (by decide)
      rw [tsU32BitOr_ok hlt0 hlt1, bind_ok, tsU32Shl_ok hb2 (by decide), bind_ok] at hp
      have hor1 : (((block[4 * i]'hj0).toNat <<< 24) % U32_LIMIT ||| ((block[4 * i + 1]'hj1).toNat <<< 16) % U32_LIMIT) < U32_LIMIT := by
        have := (BitVec.ofNat 32 (((block[4 * i]'hj0).toNat <<< 24) % U32_LIMIT) ||| BitVec.ofNat 32 (((block[4 * i + 1]'hj1).toNat <<< 16) % U32_LIMIT)).isLt
        simp only [BitVec.toNat_or, BitVec.toNat_ofNat] at this; unfold U32_LIMIT at hlt0 hlt1 this ⊢; rw [Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt1] at this; exact this
      rw [tsU32BitOr_ok hor1 hlt2, bind_ok] at hp
      have hor2 : ((((block[4 * i]'hj0).toNat <<< 24) % U32_LIMIT ||| ((block[4 * i + 1]'hj1).toNat <<< 16) % U32_LIMIT) ||| ((block[4 * i + 2]'hj2).toNat <<< 8) % U32_LIMIT) < U32_LIMIT := by
        have := (BitVec.ofNat 32 (((block[4 * i]'hj0).toNat <<< 24) % U32_LIMIT ||| ((block[4 * i + 1]'hj1).toNat <<< 16) % U32_LIMIT) ||| BitVec.ofNat 32 (((block[4 * i + 2]'hj2).toNat <<< 8) % U32_LIMIT)).isLt
        simp only [BitVec.toNat_or, BitVec.toNat_ofNat] at this; unfold U32_LIMIT at hor1 hlt2 this ⊢; rw [Nat.mod_eq_of_lt hor1, Nat.mod_eq_of_lt hlt2] at this; exact this
      rw [tsU32BitOr_ok hor2 hb3, bind_ok] at hp
      rw [tsBytesGet_ok hj0, bind_ok, tsU32Shl_ok hb0 (by decide), bind_ok,
          tsAdd_ok (a := 4 * i) (b := 1) (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok hj1, bind_ok,
          tsU32Shl_ok hb1 (by decide), bind_ok, tsU32BitOr_ok hlt0 hlt1, bind_ok,
          tsAdd_ok (a := 4 * i) (b := 2) (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok hj2, bind_ok,
          tsU32Shl_ok hb2 (by decide), bind_ok, tsU32BitOr_ok hor1 hlt2, bind_ok,
          tsAdd_ok (a := 4 * i) (b := 3) (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok hj3, bind_ok,
          tsU32BitOr_ok hor2 hb3, bind_ok, hp]
      unfold SHA256.word
      rw [getElem!_pos block (4 * i) hj0, getElem!_pos block (4 * i + 1) hj1,
          getElem!_pos block (4 * i + 2) hj2, getElem!_pos block (4 * i + 3) hj3]
  rw [hw0, bind_ok]; dsimp only
  have hw_sched : tsForRange 48 ((SHA256.blockWords block).map BitVec.toNat) (fun w t => do
      let __t16 ← tsAdd t 16; let idx : Nat := __t16
      let __t17 ← tsSub idx 15; let __el18 ← tsArrGet w __t17; let x : Nat := __el18
      let __t19 ← tsSub idx 2; let __el20 ← tsArrGet w __t19; let y : Nat := __el20
      let __r21 ← rotr32 x 7; let __r22 ← rotr32 x 18; let __t23 ← tsBitXor32 __r21 __r22
      let __t24 ← tsUshr32 x 3; let __t25 ← tsBitXor32 __t23 __t24; let __u3226 ← tsU32 __t25; let s0 : Nat := __u3226
      let __r27 ← rotr32 y 17; let __r28 ← rotr32 y 19; let __t29 ← tsBitXor32 __r27 __r28
      let __t30 ← tsUshr32 y 10; let __t31 ← tsBitXor32 __t29 __t30; let __u3232 ← tsU32 __t31; let s1 : Nat := __u3232
      let __t33 ← tsSub idx 7; let __el34 ← tsArrGet w __t33
      let __t35 ← tsAdd s1 __el34; let __t36 ← tsAdd __t35 s0
      let __t37 ← tsSub idx 16; let __el38 ← tsArrGet w __t37
      let __t39 ← tsAdd __t36 __el38; let __u3240 ← tsU32 __t39
      let w := w ++ [__u3240]; pure w) = .ok ((SHA256.schedule block).map BitVec.toNat) := by
    let pureSched (wNat : List Nat) (_ : Nat) : List Nat :=
      (SHA256.scheduleStep (wNat.map (BitVec.ofNat 32))).map BitVec.toNat
    have hcomp : (BitVec.ofNat 32 ∘ BitVec.toNat) = id := by funext x; simp
    have hfold_map : ∀ k,
        (List.range k).foldl pureSched ((SHA256.blockWords block).map BitVec.toNat) =
        ((List.range k).foldl (fun w _ => SHA256.scheduleStep w) (SHA256.blockWords block)).map BitVec.toNat := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        simp only [pureSched, List.map_map, hcomp, List.map_id]
    have hsched_eq : SHA256.schedule block =
        (List.range 48).foldl (fun w _ => SHA256.scheduleStep w) (SHA256.blockWords block) :=
      nat_repeat_eq_foldl SHA256.scheduleStep 48 (SHA256.blockWords block)
    rw [hsched_eq, ← hfold_map 48]
    have h := tsForRange_eq_foldl (α := List Nat) (count := 48) (init := (SHA256.blockWords block).map BitVec.toNat) (pureStep := pureSched)
      (step := fun w t => do
        let __t16 ← tsAdd t 16; let idx : Nat := __t16
        let __t17 ← tsSub idx 15; let __el18 ← tsArrGet w __t17; let x : Nat := __el18
        let __t19 ← tsSub idx 2; let __el20 ← tsArrGet w __t19; let y : Nat := __el20
        let __r21 ← rotr32 x 7; let __r22 ← rotr32 x 18; let __t23 ← tsBitXor32 __r21 __r22
        let __t24 ← tsUshr32 x 3; let __t25 ← tsBitXor32 __t23 __t24; let __u3226 ← tsU32 __t25; let s0 : Nat := __u3226
        let __r27 ← rotr32 y 17; let __r28 ← rotr32 y 19; let __t29 ← tsBitXor32 __r27 __r28
        let __t30 ← tsUshr32 y 10; let __t31 ← tsBitXor32 __t29 __t30; let __u3232 ← tsU32 __t31; let s1 : Nat := __u3232
        let __t33 ← tsSub idx 7; let __el34 ← tsArrGet w __t33
        let __t35 ← tsAdd s1 __el34; let __t36 ← tsAdd __t35 s0
        let __t37 ← tsSub idx 16; let __el38 ← tsArrGet w __t37
        let __t39 ← tsAdd __t36 __el38; let __u3240 ← tsU32 __t39
        let w := w ++ [__u3240]; pure w)
      (by unfold MAX_SAFE_INT; omega)
      (by
        intro t s ht hs; rw [hfold_map t] at hs; subst hs
        generalize hwk : (List.range t).foldl (fun w _ => SHA256.scheduleStep w) (SHA256.blockWords block) = wk
        have hlen : wk.length = 16 + t := hwk ▸ schedule256_prefix_len _ (by simp [SHA256.blockWords]) t
        rw [sha256_sched_step_ok wk t ht hlen]
        simp only [pureSched, List.map_map, hcomp, List.map_id])
    exact h
  erw [hw_sched]; rw [bind_ok]
  rw [tsArrGet_map_bv32 st 0 (by omega), bind_ok, tsArrGet_map_bv32 st 1 (by omega), bind_ok,
      tsArrGet_map_bv32 st 2 (by omega), bind_ok, tsArrGet_map_bv32 st 3 (by omega), bind_ok,
      tsArrGet_map_bv32 st 4 (by omega), bind_ok, tsArrGet_map_bv32 st 5 (by omega), bind_ok,
      tsArrGet_map_bv32 st 6 (by omega), bind_ok, tsArrGet_map_bv32 st 7 (by omega), bind_ok]
  let w := SHA256.schedule block
  have hw_len : w.length = 64 := by rw [show w = (List.range 48).foldl (fun x _ => SHA256.scheduleStep x) (SHA256.blockWords block) from nat_repeat_eq_foldl _ 48 _]; exact schedule256_prefix_len _ (by simp [SHA256.blockWords]) 48
  let toTuple (r : SHA256.Word × SHA256.Word × SHA256.Word × SHA256.Word ×
                   SHA256.Word × SHA256.Word × SHA256.Word × SHA256.Word) :
      Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
    (r.2.2.2.2.2.2.2.toNat, r.2.2.2.2.2.2.1.toNat, r.2.2.2.2.2.1.toNat, r.2.2.2.2.1.toNat,
     r.2.2.2.1.toNat, r.2.2.1.toNat, r.2.1.toNat, r.1.toNat)
  let initR := (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)
  have hrounds : tsForRange 64 (toTuple initR)
      (fun (h, g, f, e, d, c, b, a) t => do
        let __r49 ← rotr32 e 6; let __r50 ← rotr32 e 11; let __t51 ← tsBitXor32 __r49 __r50
        let __r52 ← rotr32 e 25; let __t53 ← tsBitXor32 __t51 __r52; let __u3254 ← tsU32 __t53; let S1 : Nat := __u3254
        let __t55 ← tsBitAnd32 e f; let __not56 ← tsU32BitNot e; let __u3257 ← tsU32 __not56
        let __t58 ← tsBitAnd32 __u3257 g; let __t59 ← tsBitXor32 __t55 __t58; let __u3260 ← tsU32 __t59; let ch : Nat := __u3260
        let __t61 ← tsAdd h S1; let __t62 ← tsAdd __t61 ch; let __el63 ← tsArrGet K256 t
        let __t64 ← tsAdd __t62 __el63; let __el65 ← tsArrGet (w.map BitVec.toNat) t
        let __t66 ← tsAdd __t64 __el65; let __u3267 ← tsU32 __t66; let t1 : Nat := __u3267
        let __r68 ← rotr32 a 2; let __r69 ← rotr32 a 13; let __t70 ← tsBitXor32 __r68 __r69
        let __r71 ← rotr32 a 22; let __t72 ← tsBitXor32 __t70 __r71; let __u3273 ← tsU32 __t72; let S0 : Nat := __u3273
        let __t74 ← tsBitAnd32 a b; let __t75 ← tsBitAnd32 a c; let __t76 ← tsBitXor32 __t74 __t75
        let __t77 ← tsBitAnd32 b c; let __t78 ← tsBitXor32 __t76 __t77; let __u3279 ← tsU32 __t78; let maj : Nat := __u3279
        let __t80 ← tsAdd S0 maj; let __u3281 ← tsU32 __t80; let t2 : Nat := __u3281
        let h := g; let g := f; let f := e; let __t82 ← tsAdd d t1; let __u3283 ← tsU32 __t82; let e := __u3283
        let d := c; let c := b; let b := a; let __t84 ← tsAdd t1 t2; let __u3285 ← tsU32 __t84; let a := __u3285
        pure (h, g, f, e, d, c, b, a))
      = .ok (toTuple ((List.range 64).foldl (SHA256.round w) initR)) := by
    let pureStep : (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Nat → (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
      fun (h, g, f, e, d, c, b, a) t =>
        toTuple (SHA256.round w (BitVec.ofNat 32 a, BitVec.ofNat 32 b, BitVec.ofNat 32 c, BitVec.ofNat 32 d,
          BitVec.ofNat 32 e, BitVec.ofNat 32 f, BitVec.ofNat 32 g, BitVec.ofNat 32 h) t)
    have hfold_eq : ∀ k, (List.range k).foldl pureStep (toTuple initR) =
        toTuple ((List.range k).foldl (SHA256.round w) initR) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        generalize (List.range k).foldl (SHA256.round w) initR = prev
        rcases prev with ⟨a, b, c, d, e, f, g, h⟩; simp [pureStep, toTuple]
    rw [← hfold_eq 64]
    have h := tsForRange_eq_foldl (count := 64) (init := toTuple initR) (pureStep := pureStep)
      (step := fun (h, g, f, e, d, c, b, a) t => do
        let __r49 ← rotr32 e 6; let __r50 ← rotr32 e 11; let __t51 ← tsBitXor32 __r49 __r50
        let __r52 ← rotr32 e 25; let __t53 ← tsBitXor32 __t51 __r52; let __u3254 ← tsU32 __t53; let S1 : Nat := __u3254
        let __t55 ← tsBitAnd32 e f; let __not56 ← tsU32BitNot e; let __u3257 ← tsU32 __not56
        let __t58 ← tsBitAnd32 __u3257 g; let __t59 ← tsBitXor32 __t55 __t58; let __u3260 ← tsU32 __t59; let ch : Nat := __u3260
        let __t61 ← tsAdd h S1; let __t62 ← tsAdd __t61 ch; let __el63 ← tsArrGet K256 t
        let __t64 ← tsAdd __t62 __el63; let __el65 ← tsArrGet (w.map BitVec.toNat) t
        let __t66 ← tsAdd __t64 __el65; let __u3267 ← tsU32 __t66; let t1 : Nat := __u3267
        let __r68 ← rotr32 a 2; let __r69 ← rotr32 a 13; let __t70 ← tsBitXor32 __r68 __r69
        let __r71 ← rotr32 a 22; let __t72 ← tsBitXor32 __t70 __r71; let __u3273 ← tsU32 __t72; let S0 : Nat := __u3273
        let __t74 ← tsBitAnd32 a b; let __t75 ← tsBitAnd32 a c; let __t76 ← tsBitXor32 __t74 __t75
        let __t77 ← tsBitAnd32 b c; let __t78 ← tsBitXor32 __t76 __t77; let __u3279 ← tsU32 __t78; let maj : Nat := __u3279
        let __t80 ← tsAdd S0 maj; let __u3281 ← tsU32 __t80; let t2 : Nat := __u3281
        let h := g; let g := f; let f := e; let __t82 ← tsAdd d t1; let __u3283 ← tsU32 __t82; let e := __u3283
        let d := c; let c := b; let b := a; let __t84 ← tsAdd t1 t2; let __u3285 ← tsU32 __t84; let a := __u3285
        pure (h, g, f, e, d, c, b, a))
      (by unfold MAX_SAFE_INT; omega)
      (by
        intro t s ht hs; rw [hfold_eq t] at hs
        generalize (List.range t).foldl (SHA256.round w) initR = prev at hs
        rcases prev with ⟨a, b, c, d, e, f, g, h⟩; subst hs
        dsimp only [toTuple, pureStep]; simp only [BitVec.ofNat_toNat]
        exact sha256_round_step_ok w hw_len a b c d e f g h t ht)
    exact h
  erw [hrounds]; rw [bind_ok]
  unfold SHA256.compress
  generalize hfin : (List.range 64).foldl (SHA256.round w) initR = fin
  rcases fin with ⟨a, b, c, d, e, f, g, h⟩
  dsimp only [toTuple]
  have hfin' : List.foldl (SHA256.round (SHA256.schedule block)) (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!) (List.range 64) = (a, b, c, d, e, f, g, h) := hfin
  rw [hfin']
  have addU : ∀ (x y : SHA256.Word), tsAdd x.toNat y.toNat = .ok (x.toNat + y.toNat) ∧
      tsU32 (x.toNat + y.toNat) = .ok (x + y).toNat := by
    intro x y; have := x.isLt; have := y.isLt
    exact ⟨tsAdd_ok (by unfold MAX_SAFE_INT; omega), by rw [tsU32_ok (by unfold MAX_SAFE_INT; omega), u32_bv_add]⟩
  simp only [(addU _ _).1, (addU _ _).2, bind_ok, pure_eq_ok, List.map_cons, List.map_nil]

private theorem sha256_pad_len_mod (msg : Spec.Bytes) :
    (SHA256.pad msg).length % 64 = 0 ∧ (SHA256.pad msg).length ≤ msg.length + 72 := by
  unfold SHA256.pad
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, Spec.toByte, List.length_map, List.length_range]
  omega

private theorem sha256_compress_len (st : List SHA256.Word) (b : Spec.Bytes) : (SHA256.compress st b).length = 8 := by
  simp only [SHA256.compress]; generalize List.foldl (SHA256.round _) _ _ = r; rcases r with ⟨a, b, c, d, e, f, g, h⟩; rfl

theorem word32_to_bytes (v : BitVec 32) :
    [BitVec.ofNat 8 ((v.toNat >>> 24) &&& 255), BitVec.ofNat 8 ((v.toNat >>> 16) &&& 255),
     BitVec.ofNat 8 ((v.toNat >>> 8) &&& 255), BitVec.ofNat 8 (v.toNat &&& 255)] = Spec.toByte v.toNat 4 := by
  simp only [Spec.toByte, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
  have h : ∀ k, BitVec.ofNat 8 ((v.toNat >>> k) &&& 255) = BitVec.ofNat 8 (v.toNat >>> k) := by
    intro k; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod]
  have h0 : BitVec.ofNat 8 (v.toNat &&& 255) = BitVec.ofNat 8 (v.toNat >>> 0) := by simpa using h 0
  rw [h 24, h 16, h 8, h0]

theorem sha256Core_correct (msg : Spec.Bytes) (hmsg : msg.length ≤ 2 ^ 49) :
    sha256Core msg = .ok (Spec.sha256 msg) := by
  unfold sha256Core SHA256.sha256
  rw [sha256Pad_correct msg hmsg, bind_ok]; dsimp only
  generalize hp_eq : SHA256.pad msg = p
  have ⟨hp_mod, hp_le⟩ := hp_eq ▸ sha256_pad_len_mod msg
  have hp_safe : p.length ≤ MAX_SAFE_INT := by unfold MAX_SAFE_INT; omega
  rw [tsBytesLen_ok hp_safe, bind_ok, tsDivFloor_ok hp_safe (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok]
  let specFold (k : Nat) := (List.range k).foldl (fun st j => SHA256.compress st (SHA256.blockAt p j)) SHA256.H0
  have hfold_len : ∀ k, (specFold k).length = 8 := by
    intro k; induction k with
    | zero => rfl
    | succ k _ => simp only [specFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact sha256_compress_len _ _
  have hloop : tsForRange (p.length / 64) H256 (fun st k => do
      let __t3 ← tsMul 64 k; let __t4 ← tsMul 64 k; let __t5 ← tsAdd __t4 64
      let __r6 ← tsBytesSlice p __t3 __t5; let __r7 ← sha256Compress st __r6; let st := __r7; pure st) =
      .ok ((specFold (p.length / 64)).map BitVec.toNat) := by
    rw [H256_eq]
    have hcomp : (BitVec.ofNat 32 ∘ BitVec.toNat) = id := by funext x; simp
    have hmap : ∀ k, (List.range k).foldl
        (fun stNat j => (SHA256.compress (stNat.map (BitVec.ofNat 32)) (SHA256.blockAt p j)).map BitVec.toNat)
        (SHA256.H0.map BitVec.toNat) = (specFold k).map BitVec.toNat := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        simp only [specFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_map, hcomp, List.map_id]
    rw [← hmap (p.length / 64)]
    apply tsForRange_eq_foldl _ _ (p.length / 64) _ (by unfold MAX_SAFE_INT; omega)
    intro k s hk hs; rw [hmap k] at hs; subst hs
    have hmul : tsMul 64 k = .ok (64 * k) := tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega)
    have hadd : tsAdd (64 * k) 64 = .ok (64 * k + 64) := tsAdd_ok (by unfold MAX_SAFE_INT; omega)
    have hslice : tsBytesSlice p (64 * k) (64 * k + 64) = .ok (SHA256.blockAt p k) := by
      unfold tsBytesSlice SHA256.blockAt
      simp [show 64 * k ≤ 64 * k + 64 ∧ 64 * k + 64 ≤ p.length ∧ 64 * k + 64 ≤ MAX_SAFE_INT by unfold MAX_SAFE_INT; omega]
    have hbl_len : (SHA256.blockAt p k).length = 64 := by simp [SHA256.blockAt]; omega
    rw [hmul, bind_ok, bind_ok, hadd, bind_ok, hslice, bind_ok,
        sha256Compress_correct (specFold k) (SHA256.blockAt p k) (hfold_len k) hbl_len, bind_ok, pure_eq_ok]
    simp only [List.map_map, hcomp, List.map_id]
  rw [hloop, bind_ok]
  let finSt := specFold (p.length / 64)
  have hfin_len : finSt.length = 8 := hfold_len _
  rw [tsMapRange_eq_map _ (fun i => Spec.toByte (finSt[i]!).toNat 4) 8 (by unfold MAX_SAFE_INT; omega)]
  · rw [bind_ok]; simp only [tsBytesConcat]; congr 1
    have hrange8 : finSt = (List.range 8).map (fun i => finSt[i]!) := by
      apply List.ext_getElem
      · simp [hfin_len]
      · intro i hi1 _; simp only [List.getElem_map, List.getElem_range]; rw [getElem!_pos finSt i hi1]
    have hfm : ((List.range 8).map fun i => Spec.toByte finSt[i]!.toNat 4).flatten = finSt.flatMap (fun w => Spec.toByte w.toNat 4) := by
      have h1 : finSt.flatMap (fun w => Spec.toByte w.toNat 4) = ((List.range 8).map (fun i => finSt[i]!)).flatMap (fun w => Spec.toByte w.toNat 4) := congrArg (List.flatMap _) hrange8
      rw [h1]; simp [List.flatMap, List.map_map]; rfl
    exact hfm
  · intro i hi
    rw [tsArrGet_map_bv32 finSt i (by omega), bind_ok]
    let v := finSt[i]!
    have hv := v.isLt
    have hlt24 : v.toNat >>> 24 < U32_LIMIT := by rw [Nat.shiftRight_eq_div_pow]; unfold U32_LIMIT; omega
    have hlt16 : v.toNat >>> 16 < U32_LIMIT := by rw [Nat.shiftRight_eq_div_pow]; unfold U32_LIMIT; omega
    have hlt8  : v.toNat >>> 8 < U32_LIMIT := by rw [Nat.shiftRight_eq_div_pow]; unfold U32_LIMIT; omega
    rw [tsUshr32_ok (u32_lt v) (by decide), bind_ok, tsBitAnd32_ok hlt24 (by unfold U32_LIMIT; omega), bind_ok,
        tsUshr32_ok (u32_lt v) (by decide), bind_ok, tsBitAnd32_ok hlt16 (by unfold U32_LIMIT; omega), bind_ok,
        tsUshr32_ok (u32_lt v) (by decide), bind_ok, tsBitAnd32_ok hlt8 (by unfold U32_LIMIT; omega), bind_ok,
        tsBitAnd32_ok (u32_lt v) (by unfold U32_LIMIT; omega), bind_ok]
    have hbyte : ∀ x, x &&& 255 < 256 := fun x => by rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; exact Nat.mod_lt _ (by decide)
    simp only [tsBytesFromNums, List.all_cons, List.all_nil, Bool.and_true,
               decide_eq_true (hbyte _), ↓reduceIte, List.map_cons, List.map_nil]
    exact congrArg Except.ok (word32_to_bytes v)

theorem padXor_eq (k : Spec.Bytes) (B : Nat) (c : BitVec 8) (hk : k.length ≤ B) :
    ((List.range B).map fun i => BitVec.ofNat 8 ((if i < k.length then (k[i]!).toNat else 0) ^^^ c.toNat)) =
      (k ++ List.replicate (B - k.length) 0#8).map (· ^^^ c) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 _
    simp only [List.getElem_map, List.getElem_range]
    by_cases hlt : i < k.length
    · simp only [hlt, ite_true]; rw [List.getElem_append_left hlt, getElem!_pos k i hlt]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_xor]
      have hxor : (k[i]'hlt).toNat ^^^ c.toNat < 256 := by
        have := (k[i]'hlt ^^^ c).isLt; simp only [BitVec.toNat_xor] at this; exact this
      exact Nat.mod_eq_of_lt hxor
    · simp only [hlt, ite_false]; rw [List.getElem_append_right (by omega), List.getElem_replicate]
      apply BitVec.eq_of_toNat_eq; simp

theorem hmacSha256Core_correct (key msg : Spec.Bytes) (hk : key.length ≤ 2 ^ 48) (hm : msg.length ≤ 2 ^ 48) :
    hmacSha256Core key msg = .ok (Spec.hmacSha256 key msg) := by
  unfold hmacSha256Core Spec.hmacSha256
  rw [tsBytesLen_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
  have hbody : ∀ (k : Spec.Bytes), k.length ≤ 64 →
      (do
        let ipadNums ← tsMapRange 64 (fun i => do
          let __len4 ← tsBytesLen k
          let __ite6 ← if (i < __len4) then (do let __el5 ← tsBytesGet k i; pure __el5) else (pure 0)
          let b : Nat := __ite6; let __t7 ← tsBitXor32 b 54; pure __t7)
        let __r8 ← tsBytesFromNums ipadNums; let __r9 ← tsBytesConcat [__r8, msg]
        let __r10 ← sha256Core __r9; let inner : CoreTS.Bytes := __r10
        let opadNums ← tsMapRange 64 (fun i => do
          let __len11 ← tsBytesLen k
          let __ite13 ← if (i < __len11) then (do let __el12 ← tsBytesGet k i; pure __el12) else (pure 0)
          let b : Nat := __ite13; let __t14 ← tsBitXor32 b 92; pure __t14)
        let __r15 ← tsBytesFromNums opadNums; let __r16 ← tsBytesConcat [__r15, inner]
        let __r17 ← sha256Core __r16; pure __r17) =
      .ok (let k0 := k ++ List.replicate (64 - k.length) 0#8
           Spec.sha256 (k0.map (· ^^^ 0x5c#8) ++ Spec.sha256 (k0.map (· ^^^ 0x36#8) ++ msg))) := by
    intro k hk_le
    have hmk : ∀ (c : Nat), c < 256 →
        tsMapRange 64 (fun i => do
          let __len ← tsBytesLen k
          let __ite ← if (i < __len) then (do let __el ← tsBytesGet k i; pure __el) else (pure 0)
          let b : Nat := __ite; let __t ← tsBitXor32 b c; pure __t) =
        .ok ((List.range 64).map fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c) := by
      intro c hc; apply tsMapRange_eq_map _ _ 64 (by unfold MAX_SAFE_INT; omega); intro i _
      rw [tsBytesLen_ok (by unfold MAX_SAFE_INT; omega), bind_ok]; dsimp only
      by_cases hlt : i < k.length
      · simp only [hlt, ↓reduceIte, tsBytesGet_ok hlt, bind_ok]; rw [getElem!_pos k i hlt]
        exact tsBitXor32_ok (by have := (k[i]'hlt).isLt; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega)
      · simp only [hlt, ↓reduceIte, pure_eq_ok, bind_ok]
        exact tsBitXor32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega)
    have hfrom : ∀ (c : BitVec 8),
        tsBytesFromNums ((List.range 64).map fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c.toNat) =
        .ok ((k ++ List.replicate (64 - k.length) 0#8).map (· ^^^ c)) := by
      intro c
      have hall : ((List.range 64).map fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c.toNat).all (· < 256) = true := by
        rw [List.all_eq_true]; intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩
        apply decide_eq_true
        by_cases hlt : i < k.length
        · simp only [hlt, ite_true]; have := (k[i]! ^^^ c).isLt; simp only [BitVec.toNat_xor] at this; exact this
        · simp only [hlt, ite_false, Nat.zero_xor]; exact c.isLt
      simp only [tsBytesFromNums, hall, ↓reduceIte, List.map_map]
      exact congrArg Except.ok (padXor_eq k 64 c hk_le)
    rw [hmk 54 (by decide), bind_ok, show (54 : Nat) = (0x36#8).toNat from rfl, hfrom 0x36#8, bind_ok]
    simp only [tsBytesConcat, List.flatten, List.append_eq, List.append_nil, bind_ok]
    rw [sha256Core_correct _ (by simp; omega), bind_ok]
    rw [hmk 92 (by decide), bind_ok, show (92 : Nat) = (0x5c#8).toNat from rfl, hfrom 0x5c#8, bind_ok]
    rw [sha256Core_correct _ (by simp [Proofs.Hashes.sha256_length]; omega)]; rfl
  dsimp only
  by_cases hgt : key.length > 64
  · simp only [hgt, ↓reduceIte, sha256Core_correct key (by omega), bind_ok]
    exact hbody (Spec.sha256 key) (by rw [Proofs.Hashes.sha256_length]; omega)
  · simp only [hgt, ↓reduceIte, pure_eq_ok, bind_ok]
    exact hbody key (by omega)

theorem bytesEqualCore_correct (a b : Spec.Bytes) (ha : a.length ≤ MAX_SAFE_INT) (hb : b.length ≤ MAX_SAFE_INT) :
    bytesEqualCore a b = .ok (a == b) := by
  unfold bytesEqualCore
  rw [tsBytesLen_ok ha, bind_ok, tsBytesLen_ok hb, bind_ok]
  by_cases hlen : a.length = b.length
  · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hloop : tsForRange b.length 0 (fun diff i => do
        let __el ← tsBytesGet a i; let __el2 ← tsBytesGet b i
        let __t ← tsBitXor32 __el __el2; let __t2 ← tsU32BitOr diff __t; let __u32 ← tsU32 __t2; pure __u32) =
      .ok ((List.range b.length).foldl (fun diff i => diff ||| ((a[i]!).toNat ^^^ (b[i]!).toNat)) 0) := by
      have hlt_fold : ∀ k ≤ b.length,
          (List.range k).foldl (fun diff i => diff ||| ((a[i]!).toNat ^^^ (b[i]!).toNat)) 0 < 256 := by
        intro k hk; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hprev := ih (by omega)
          have hx : (a[k]!).toNat ^^^ (b[k]!).toNat < 256 := by
            have := (a[k]! ^^^ b[k]!).isLt; simp only [BitVec.toNat_xor] at this; exact this
          have := (BitVec.ofNat 8 ((List.range k).foldl (fun diff i => diff ||| ((a[i]!).toNat ^^^ (b[i]!).toNat)) 0) |||
                   BitVec.ofNat 8 ((a[k]!).toNat ^^^ (b[k]!).toNat)).isLt
          simp only [BitVec.toNat_or, BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt hprev, Nat.mod_eq_of_lt hx] at this; exact this
      apply tsForRange_eq_foldl _ _ b.length 0 hb
      intro i diff hi hdiff
      have hia : i < a.length := by omega
      have ha_lt := (a[i]'hia).isLt; have hb_lt := (b[i]'hi).isLt
      have hd_lt : diff < 256 := hdiff ▸ hlt_fold i (by omega)
      have hxor_lt : (a[i]'hia).toNat ^^^ (b[i]'hi).toNat < 256 := by
        have := (a[i]'hia ^^^ b[i]'hi).isLt; simp only [BitVec.toNat_xor] at this; exact this
      have hor_lt : diff ||| ((a[i]'hia).toNat ^^^ (b[i]'hi).toNat) < 256 := by
        have := (BitVec.ofNat 8 diff ||| BitVec.ofNat 8 ((a[i]'hia).toNat ^^^ (b[i]'hi).toNat)).isLt
        simp only [BitVec.toNat_or, BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt hxor_lt] at this; exact this
      rw [tsBytesGet_ok hia, bind_ok, tsBytesGet_ok hi, bind_ok,
          tsBitXor32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsU32BitOr_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsU32_ok (by unfold MAX_SAFE_INT; omega), Nat.mod_eq_of_lt (by unfold U32_LIMIT; omega),
          getElem!_pos a i hia, getElem!_pos b i hi]
    simp only [bind_pure] at hloop ⊢; rw [hloop, bind_ok, pure_eq_ok]; congr 1
    have hzero_iff : ∀ k ≤ b.length,
        (List.range k).foldl (fun diff i => diff ||| ((a[i]!).toNat ^^^ (b[i]!).toNat)) 0 = 0 ↔
        ∀ i < k, a[i]! = b[i]! := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hor0 : ∀ x y : Nat, (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
          intro x y; constructor
          · intro h; constructor
            · apply Nat.eq_of_testBit_eq; intro j
              have := congrArg (·.testBit j) h; simp [Nat.testBit_or] at this; simpa using this.1
            · apply Nat.eq_of_testBit_eq; intro j
              have := congrArg (·.testBit j) h; simp [Nat.testBit_or] at this; simpa using this.2
          · rintro ⟨rfl, rfl⟩; rfl
        have hxor0 : ∀ x y : BitVec 8, (x.toNat ^^^ y.toNat) = 0 ↔ x = y := by
          intro x y; constructor
          · intro h; apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro j
            have := congrArg (·.testBit j) h; simp [Nat.testBit_xor] at this; exact this
          · rintro rfl; exact Nat.xor_self _
        rw [hor0, ih (by omega), hxor0]
        constructor
        · rintro ⟨hp, hk'⟩ i hi
          by_cases he : i = k
          · subst he; exact hk'
          · exact hp i (by omega)
        · intro hall; exact ⟨fun i hi => hall i (by omega), hall k (by omega)⟩
    by_cases heq : a = b
    · subst heq
      have h0 : (List.range a.length).foldl (fun diff i => diff ||| ((a[i]!).toNat ^^^ (a[i]!).toNat)) 0 = 0 :=
        (hzero_iff a.length (Nat.le_refl _)).mpr (fun _ _ => rfl)
      rw [beq_iff_eq.mpr h0]; simp
    · have hne : (a == b) = false := beq_eq_false_iff_ne.mpr heq
      rw [hne]
      have hnz : (List.range b.length).foldl (fun diff i => diff ||| ((a[i]!).toNat ^^^ (b[i]!).toNat)) 0 ≠ 0 := by
        intro h0; have hall := (hzero_iff b.length (Nat.le_refl _)).mp h0
        apply heq; apply List.ext_getElem hlen; intro i hi1 hi2
        have := hall i hi2; rwa [getElem!_pos a i hi1, getElem!_pos b i hi2] at this
      exact beq_eq_false_iff_ne.mpr hnz
  · have hne : (a == b) = false := beq_eq_false_iff_ne.mpr (fun h => hlen (congrArg List.length h))
    simp [hlen, hne, pure_eq_ok]

end Proofs.PrimSha256
