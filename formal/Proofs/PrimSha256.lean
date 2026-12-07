import Spec.Sha256
import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Primitives
import Proofs.Hashes
import Proofs.Limb16

/-!
# Verification of 16-Bit Limb Pure-TS SHA-256, HMAC-SHA-256, and bytesEqualCore

Proves Generated.Primitives.{sha256Core, hmacSha256Core, bytesEqualCore}
equal Spec.{sha256, hmacSha256} and byte-list equality with zero sorry
and only standard Lean axioms.
-/

namespace Proofs.PrimSha256

open CoreTS Spec Generated.Primitives Proofs.Limb16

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

theorem tsUshr32_ok {a s : Nat} (ha : a < U32_LIMIT) (hs : s < 32) : tsUshr32 a s = .ok (a >>> s) := by
  unfold tsUshr32; simp only [ha, hs, and_self, ↓reduceIte]

theorem tsShl32_ok {a s : Nat} (ha : a < U32_LIMIT) (hs : s < 32) (hpos : a * 2 ^ s < I32_POS_LIMIT) :
    tsShl32 a s = .ok (a <<< s) := by
  unfold tsShl32; simp only [ha, hs, hpos, and_self, ↓reduceIte]

theorem tsBitAnd32_ok {a b : Nat} (ha : a < U32_LIMIT) (hb : b < U32_LIMIT) :
    tsBitAnd32 a b = .ok (a &&& b) := by
  unfold tsBitAnd32; simp only [ha, hb, and_self, ↓reduceIte]

theorem tsBitXor32_ok {a b : Nat} (ha : a < U32_LIMIT) (hb : b < U32_LIMIT) :
    tsBitXor32 a b = .ok (a ^^^ b) := by
  unfold tsBitXor32; simp only [ha, hb, and_self, ↓reduceIte]

theorem tsBitOr32_ok {a b : Nat} (ha : a < I32_POS_LIMIT) (hb : b < I32_POS_LIMIT) :
    tsBitOr32 a b = .ok (a ||| b) := by
  unfold tsBitOr32; simp only [ha, hb, and_self, ↓reduceIte]

theorem tsBytesLen_ok {b : Spec.Bytes} (h : b.length ≤ MAX_SAFE_INT) : tsBytesLen b = .ok b.length := by
  unfold tsBytesLen; simp only [h, ↓reduceIte]

theorem tsBytesGet_ok {b : Spec.Bytes} {i : Nat} (h : i < b.length) : tsBytesGet b i = .ok (b[i]'h).toNat := by
  unfold tsBytesGet; simp only [h, ↓reduceDIte]

theorem tsArrGet_ok {xs : List Nat} {i : Nat} (h : i < xs.length) : tsArrGet xs i = .ok (xs[i]'h) := by
  unfold tsArrGet; simp only [h, ↓reduceDIte]

theorem tsBigOfNum_ok {a : Nat} (h : a ≤ MAX_SAFE_INT) : tsBigOfNum a = .ok a := by
  unfold tsBigOfNum; simp only [h, ↓reduceIte]

theorem tsNumOfBig_ok {a : Nat} (h : a ≤ MAX_SAFE_INT) : tsNumOfBig a = .ok a := by
  unfold tsNumOfBig; simp only [h, ↓reduceIte]

theorem lt16_u32 {a : Nat} (h : a < 65536) : a < U32_LIMIT := by unfold U32_LIMIT; omega
theorem tsForRange_succ {α : Type} (step : α → Nat → TSM α) (init : α) (n : Nat)
    (hn : n + 1 ≤ MAX_SAFE_INT) :
    tsForRange (n + 1) init step = (tsForRange n init step >>= fun a => step a n) := by
  unfold tsForRange
  simp only [hn, show n ≤ MAX_SAFE_INT by omega, ↓reduceIte]
  have hgo : ∀ m i acc, tsForRangeGo step i (m + 1) acc = (tsForRangeGo step i m acc >>= fun a => step a (i + m)) := by
    intro m; induction m with
    | zero => intro i acc; unfold tsForRangeGo; cases h : step acc i <;> simp [tsForRangeGo, bind, Except.bind, h]
    | succ m ih =>
      intro i acc; unfold tsForRangeGo
      cases hstep : step acc i with
      | error e => simp [bind, Except.bind]
      | ok acc1 =>
        simp only [bind, Except.bind]
        rw [ih (i + 1) acc1, show i + 1 + m = i + (m + 1) by omega]; rfl
  simpa using hgo n 0 init

theorem lt16_i32 {a : Nat} (h : a < 65536) : a < I32_POS_LIMIT := by unfold I32_POS_LIMIT; omega

theorem tsBitAnd_mask_ok (a m : Nat) (ha : a < 65536) (hm : m ≤ 16) :
    tsBitAnd32 a (2 ^ m - 1) = .ok (a &&& (2 ^ m - 1)) :=
  tsBitAnd32_ok (lt16_u32 ha) (by have : 2 ^ m ≤ 65536 := Nat.pow_le_pow_right (n := 2) (by decide) hm; unfold U32_LIMIT; omega)

theorem tsShl_mask_ok (a m s : Nat) (hm : m + s = 16) :
    tsShl32 (a &&& (2 ^ m - 1)) s = .ok ((a &&& (2 ^ m - 1)) <<< s) := by
  have hlt : a &&& (2 ^ m - 1) < 2 ^ m := by rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hm_le : m ≤ 16 := by omega
  have hm16 : 2 ^ m ≤ 65536 := Nat.pow_le_pow_right (n := 2) (by decide) hm_le
  have hmul : (a &&& (2 ^ m - 1)) * 2 ^ s < 65536 := by
    calc (a &&& (2 ^ m - 1)) * 2 ^ s < 2 ^ m * 2 ^ s := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ (m + s) := (Nat.pow_add 2 _ _).symm
      _ = 65536 := by rw [hm]
  exact tsShl32_ok (Nat.lt_trans (Nat.lt_of_lt_of_le hlt hm16) (by unfold U32_LIMIT; decide)) (by omega) (Nat.lt_trans hmul (by unfold I32_POS_LIMIT; decide))

theorem nat_repeat_eq_foldl {α} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f n x = (List.range n).foldl (fun acc _ => f acc) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]; rfl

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
  rw [hsh]

/-! ## 16-bit limb SHA-256 constants & helpers -/

private theorem K256_HI_eq : K256_HI = SHA256.K.map w32Hi := rfl
private theorem K256_LO_eq : K256_LO = SHA256.K.map w32Lo := rfl
private theorem H256_HI_eq : H256_HI = SHA256.H0.map w32Hi := rfl
private theorem H256_LO_eq : H256_LO = SHA256.H0.map w32Lo := rfl

private theorem tsArrGet_w32Hi (w : List SHA256.Word) (i : Nat) (hi : i < w.length) :
    tsArrGet (w.map w32Hi) i = .ok (w32Hi (w[i]!)) := by
  rw [tsArrGet_ok (by simp [hi]), List.getElem_map, getElem!_pos w i hi]

private theorem tsArrGet_w32Lo (w : List SHA256.Word) (i : Nat) (hi : i < w.length) :
    tsArrGet (w.map w32Lo) i = .ok (w32Lo (w[i]!)) := by
  rw [tsArrGet_ok (by simp [hi]), List.getElem_map, getElem!_pos w i hi]

private theorem scheduleStep256_len (w : List SHA256.Word) : (SHA256.scheduleStep w).length = w.length + 1 := by
  unfold SHA256.scheduleStep; simp

private theorem schedule256_prefix_len (init : List SHA256.Word) (hinit : init.length = 16) (k : Nat) :
    ((List.range k).foldl (fun acc _ => SHA256.scheduleStep acc) init).length = 16 + k := by
  induction k with
  | zero => simp [hinit]
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, scheduleStep256_len, ih]; omega

private theorem sha256_s0_hi (x : BitVec 32) :
    ((w32Hi x >>> 7) ||| ((w32Lo x &&& 127) <<< 9)) ^^^
    ((w32Lo x >>> 2) ||| ((w32Hi x &&& 3) <<< 14)) ^^^
    (w32Hi x >>> 3) = w32Hi (SHA256.ssig0 x) := by
  unfold SHA256.ssig0
  rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, show (3 : Nat) = 2 ^ 2 - 1 from rfl,
      w32_rotr_lt16_hi x 7 (by decide) (by decide),
      w32_rotr_ge16_hi x 2 (by decide) (by decide),
      w32_shr_lt16_hi x 3 (by decide), w32_xor_hi, w32_xor_hi]

private theorem sha256_s0_lo (x : BitVec 32) :
    ((w32Lo x >>> 7) ||| ((w32Hi x &&& 127) <<< 9)) ^^^
    ((w32Hi x >>> 2) ||| ((w32Lo x &&& 3) <<< 14)) ^^^
    ((w32Lo x >>> 3) ||| ((w32Hi x &&& 7) <<< 13)) = w32Lo (SHA256.ssig0 x) := by
  unfold SHA256.ssig0
  rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, show (3 : Nat) = 2 ^ 2 - 1 from rfl, show (7 : Nat) = 2 ^ 3 - 1 from rfl,
      w32_rotr_lt16_lo x 7 (by decide) (by decide),
      w32_rotr_ge16_lo x 2 (by decide) (by decide),
      w32_shr_lt16_lo x 3 (by decide) (by decide), w32_xor_lo, w32_xor_lo]

private theorem sha256_s1_hi (y : BitVec 32) :
    ((w32Lo y >>> 1) ||| ((w32Hi y &&& 1) <<< 15)) ^^^
    ((w32Lo y >>> 3) ||| ((w32Hi y &&& 7) <<< 13)) ^^^
    (w32Hi y >>> 10) = w32Hi (SHA256.ssig1 y) := by
  unfold SHA256.ssig1
  rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, show (7 : Nat) = 2 ^ 3 - 1 from rfl,
      w32_rotr_ge16_hi y 1 (by decide) (by decide),
      w32_rotr_ge16_hi y 3 (by decide) (by decide),
      w32_shr_lt16_hi y 10 (by decide), w32_xor_hi, w32_xor_hi]

private theorem sha256_s1_lo (y : BitVec 32) :
    ((w32Hi y >>> 1) ||| ((w32Lo y &&& 1) <<< 15)) ^^^
    ((w32Hi y >>> 3) ||| ((w32Lo y &&& 7) <<< 13)) ^^^
    ((w32Lo y >>> 10) ||| ((w32Hi y &&& 1023) <<< 6)) = w32Lo (SHA256.ssig1 y) := by
  unfold SHA256.ssig1
  rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, show (7 : Nat) = 2 ^ 3 - 1 from rfl, show (1023 : Nat) = 2 ^ 10 - 1 from rfl,
      w32_rotr_ge16_lo y 1 (by decide) (by decide),
      w32_rotr_ge16_lo y 3 (by decide) (by decide),
      w32_shr_lt16_lo y 10 (by decide) (by decide), w32_xor_lo, w32_xor_lo]

private theorem sha256_S1_hi (e : BitVec 32) :
    ((w32Hi e >>> 6) ||| ((w32Lo e &&& 63) <<< 10)) ^^^
    ((w32Hi e >>> 11) ||| ((w32Lo e &&& 2047) <<< 5)) ^^^
    ((w32Lo e >>> 9) ||| ((w32Hi e &&& 511) <<< 7)) = w32Hi (SHA256.bsig1 e) := by
  unfold SHA256.bsig1
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, show (2047 : Nat) = 2 ^ 11 - 1 from rfl, show (511 : Nat) = 2 ^ 9 - 1 from rfl,
      w32_rotr_lt16_hi e 6 (by decide) (by decide),
      w32_rotr_lt16_hi e 11 (by decide) (by decide),
      w32_rotr_ge16_hi e 9 (by decide) (by decide), w32_xor_hi, w32_xor_hi]

private theorem sha256_S1_lo (e : BitVec 32) :
    ((w32Lo e >>> 6) ||| ((w32Hi e &&& 63) <<< 10)) ^^^
    ((w32Lo e >>> 11) ||| ((w32Hi e &&& 2047) <<< 5)) ^^^
    ((w32Hi e >>> 9) ||| ((w32Lo e &&& 511) <<< 7)) = w32Lo (SHA256.bsig1 e) := by
  unfold SHA256.bsig1
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, show (2047 : Nat) = 2 ^ 11 - 1 from rfl, show (511 : Nat) = 2 ^ 9 - 1 from rfl,
      w32_rotr_lt16_lo e 6 (by decide) (by decide),
      w32_rotr_lt16_lo e 11 (by decide) (by decide),
      w32_rotr_ge16_lo e 9 (by decide) (by decide), w32_xor_lo, w32_xor_lo]

private theorem sha256_S0_hi (a : BitVec 32) :
    ((w32Hi a >>> 2) ||| ((w32Lo a &&& 3) <<< 14)) ^^^
    ((w32Hi a >>> 13) ||| ((w32Lo a &&& 8191) <<< 3)) ^^^
    ((w32Lo a >>> 6) ||| ((w32Hi a &&& 63) <<< 10)) = w32Hi (SHA256.bsig0 a) := by
  unfold SHA256.bsig0
  rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, show (8191 : Nat) = 2 ^ 13 - 1 from rfl, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
      w32_rotr_lt16_hi a 2 (by decide) (by decide),
      w32_rotr_lt16_hi a 13 (by decide) (by decide),
      w32_rotr_ge16_hi a 6 (by decide) (by decide), w32_xor_hi, w32_xor_hi]

private theorem sha256_S0_lo (a : BitVec 32) :
    ((w32Lo a >>> 2) ||| ((w32Hi a &&& 3) <<< 14)) ^^^
    ((w32Lo a >>> 13) ||| ((w32Hi a &&& 8191) <<< 3)) ^^^
    ((w32Hi a >>> 6) ||| ((w32Lo a &&& 63) <<< 10)) = w32Lo (SHA256.bsig0 a) := by
  unfold SHA256.bsig0
  rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, show (8191 : Nat) = 2 ^ 13 - 1 from rfl, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
      w32_rotr_lt16_lo a 2 (by decide) (by decide),
      w32_rotr_lt16_lo a 13 (by decide) (by decide),
      w32_rotr_ge16_lo a 6 (by decide) (by decide), w32_xor_lo, w32_xor_lo]

theorem sha256Compress_correct (st : List SHA256.Word) (block : Spec.Bytes)
    (hst : st.length = 8) (hb : block.length = 64) :
    sha256Compress (st.map w32Hi) (st.map w32Lo) block =
      .ok { hi := (SHA256.compress st block).map w32Hi, lo := (SHA256.compress st block).map w32Lo } := by
  unfold sha256Compress SHA256.compress
  dsimp only
  have hbw : tsForRange 16 (([] : List Nat), ([] : List Nat)) (fun (wHi, wLo) i => do
      let __t1 ← tsMul 4 i
      let j : Nat := __t1
      let __el2 ← tsBytesGet block j
      let __t3 ← tsShl32 __el2 8
      let __t4 ← tsAdd j 1
      let __el5 ← tsBytesGet block __t4
      let __t6 ← tsBitOr32 __t3 __el5
      let wHi := wHi ++ [__t6]
      let __t7 ← tsAdd j 2
      let __el8 ← tsBytesGet block __t7
      let __t9 ← tsShl32 __el8 8
      let __t10 ← tsAdd j 3
      let __el11 ← tsBytesGet block __t10
      let __t12 ← tsBitOr32 __t9 __el11
      let wLo := wLo ++ [__t12]
      pure (wHi, wLo)) =
      .ok ((SHA256.blockWords block).map w32Hi, (SHA256.blockWords block).map w32Lo) := by
    have hstep := tsForRange_eq_foldl
      (fun (acc : List Nat × List Nat) i => do
        let __t1 ← tsMul 4 i; let j := __t1
        let __el2 ← tsBytesGet block j; let __t3 ← tsShl32 __el2 8
        let __t4 ← tsAdd j 1; let __el5 ← tsBytesGet block __t4
        let __t6 ← tsBitOr32 __t3 __el5; let wHi := acc.1 ++ [__t6]
        let __t7 ← tsAdd j 2; let __el8 ← tsBytesGet block __t7
        let __t9 ← tsShl32 __el8 8; let __t10 ← tsAdd j 3
        let __el11 ← tsBytesGet block __t10; let __t12 ← tsBitOr32 __t9 __el11
        let wLo := acc.2 ++ [__t12]; pure (wHi, wLo))
      (fun (acc : List Nat × List Nat) i =>
        (acc.1 ++ [w32Hi (SHA256.word block (4 * i))], acc.2 ++ [w32Lo (SHA256.word block (4 * i))]))
      16 ([], []) (by unfold MAX_SAFE_INT; omega)
      (by
        intro i acc hi _
        have h0 : 4 * i < block.length := by omega
        have h1 : 4 * i + 1 < block.length := by omega
        have h2 : 4 * i + 2 < block.length := by omega
        have h3 : 4 * i + 3 < block.length := by omega
        have hb0 := (block[4 * i]'h0).isLt; have hb1 := (block[4 * i + 1]'h1).isLt
        have hb2 := (block[4 * i + 2]'h2).isLt; have hb3 := (block[4 * i + 3]'h3).isLt
        rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
        dsimp only
        rw [tsBytesGet_ok h0, bind_ok,
            tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h1, bind_ok,
            tsBitOr32_ok (by rw [Nat.shiftLeft_eq]; unfold I32_POS_LIMIT; omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h2, bind_ok,
            tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h3, bind_ok,
            tsBitOr32_ok (by rw [Nat.shiftLeft_eq]; unfold I32_POS_LIMIT; omega) (by unfold I32_POS_LIMIT; omega), bind_ok]
        dsimp only [SHA256.word]
        rw [getElem!_pos block (4 * i) h0, getElem!_pos block (4 * i + 1) h1,
            getElem!_pos block (4 * i + 2) h2, getElem!_pos block (4 * i + 3) h3,
            w32_bytes_hi, w32_bytes_lo]; rfl)
    have hfold : ∀ k, (List.range k).foldl (fun (acc : List Nat × List Nat) i =>
        (acc.1 ++ [w32Hi (SHA256.word block (4 * i))], acc.2 ++ [w32Lo (SHA256.word block (4 * i))])) ([], []) =
        (((List.range k).map fun i => SHA256.word block (4 * i)).map w32Hi,
         ((List.range k).map fun i => SHA256.word block (4 * i)).map w32Lo) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; simp
    simpa [SHA256.blockWords, hfold 16] using hstep
  rw [hbw, bind_ok]
  let stepSched : List Nat × List Nat → Nat → TSM (List Nat × List Nat) := fun (wLo, wHi) t => do
        let __t13 ← tsAdd t 16
        let idx : Nat := __t13
        let __t14 ← tsSub idx 15
        let __el15 ← tsArrGet wHi __t14
        let xh : Nat := __el15
        let __t16 ← tsSub idx 15
        let __el17 ← tsArrGet wLo __t16
        let xl : Nat := __el17
        let __t18 ← tsUshr32 xh 7
        let __t19 ← tsBitAnd32 xl 127
        let __t20 ← tsShl32 __t19 9
        let __t21 ← tsBitOr32 __t18 __t20
        let __t22 ← tsUshr32 xl 2
        let __t23 ← tsBitAnd32 xh 3
        let __t24 ← tsShl32 __t23 14
        let __t25 ← tsBitOr32 __t22 __t24
        let __t26 ← tsBitXor32 __t21 __t25
        let __t27 ← tsUshr32 xh 3
        let __t28 ← tsBitXor32 __t26 __t27
        let s0h : Nat := __t28
        let __t29 ← tsUshr32 xl 7
        let __t30 ← tsBitAnd32 xh 127
        let __t31 ← tsShl32 __t30 9
        let __t32 ← tsBitOr32 __t29 __t31
        let __t33 ← tsUshr32 xh 2
        let __t34 ← tsBitAnd32 xl 3
        let __t35 ← tsShl32 __t34 14
        let __t36 ← tsBitOr32 __t33 __t35
        let __t37 ← tsBitXor32 __t32 __t36
        let __t38 ← tsUshr32 xl 3
        let __t39 ← tsBitAnd32 xh 7
        let __t40 ← tsShl32 __t39 13
        let __t41 ← tsBitOr32 __t38 __t40
        let __t42 ← tsBitXor32 __t37 __t41
        let s0l : Nat := __t42
        let __t43 ← tsSub idx 2
        let __el44 ← tsArrGet wHi __t43
        let yh : Nat := __el44
        let __t45 ← tsSub idx 2
        let __el46 ← tsArrGet wLo __t45
        let yl : Nat := __el46
        let __t47 ← tsUshr32 yl 1
        let __t48 ← tsBitAnd32 yh 1
        let __t49 ← tsShl32 __t48 15
        let __t50 ← tsBitOr32 __t47 __t49
        let __t51 ← tsUshr32 yl 3
        let __t52 ← tsBitAnd32 yh 7
        let __t53 ← tsShl32 __t52 13
        let __t54 ← tsBitOr32 __t51 __t53
        let __t55 ← tsBitXor32 __t50 __t54
        let __t56 ← tsUshr32 yh 10
        let __t57 ← tsBitXor32 __t55 __t56
        let s1h : Nat := __t57
        let __t58 ← tsUshr32 yh 1
        let __t59 ← tsBitAnd32 yl 1
        let __t60 ← tsShl32 __t59 15
        let __t61 ← tsBitOr32 __t58 __t60
        let __t62 ← tsUshr32 yh 3
        let __t63 ← tsBitAnd32 yl 7
        let __t64 ← tsShl32 __t63 13
        let __t65 ← tsBitOr32 __t62 __t64
        let __t66 ← tsBitXor32 __t61 __t65
        let __t67 ← tsUshr32 yl 10
        let __t68 ← tsBitAnd32 yh 1023
        let __t69 ← tsShl32 __t68 6
        let __t70 ← tsBitOr32 __t67 __t69
        let __t71 ← tsBitXor32 __t66 __t70
        let s1l : Nat := __t71
        let __t72 ← tsSub idx 7
        let __el73 ← tsArrGet wLo __t72
        let __t74 ← tsAdd s1l __el73
        let __t75 ← tsAdd __t74 s0l
        let __t76 ← tsSub idx 16
        let __el77 ← tsArrGet wLo __t76
        let __t78 ← tsAdd __t75 __el77
        let loSum : Nat := __t78
        let __t79 ← tsSub idx 7
        let __el80 ← tsArrGet wHi __t79
        let __t81 ← tsAdd s1h __el80
        let __t82 ← tsAdd __t81 s0h
        let __t83 ← tsSub idx 16
        let __el84 ← tsArrGet wHi __t83
        let __t85 ← tsAdd __t82 __el84
        let __t86 ← tsUshr32 loSum 16
        let __t87 ← tsAdd __t85 __t86
        let hiSum : Nat := __t87
        let __t88 ← tsBitAnd32 loSum 65535
        let wLo := wLo ++ [__t88]
        let __t89 ← tsBitAnd32 hiSum 65535
        let wHi := wHi ++ [__t89]
        pure (wLo, wHi)
  have hsched : tsForRange 48 ((SHA256.blockWords block).map w32Lo, (SHA256.blockWords block).map w32Hi) stepSched =
      .ok ((SHA256.schedule block).map w32Lo, (SHA256.schedule block).map w32Hi) := by
    have hinv : ∀ k ≤ 48,
        tsForRange k ((SHA256.blockWords block).map w32Lo, (SHA256.blockWords block).map w32Hi) stepSched =
        .ok (((List.range k).foldl (fun acc _ => SHA256.scheduleStep acc) (SHA256.blockWords block)).map w32Lo,
             ((List.range k).foldl (fun acc _ => SHA256.scheduleStep acc) (SHA256.blockWords block)).map w32Hi) := by
      intro k hk
      induction k with
      | zero => simp [tsForRange, tsForRangeGo]
      | succ k ih =>
        rw [tsForRange_succ _ _ k (by unfold MAX_SAFE_INT; omega), ih (by omega), bind_ok,
            List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        generalize hwk : (List.range k).foldl (fun acc _ => SHA256.scheduleStep acc) (SHA256.blockWords block) = wk
        have hlen : wk.length = 16 + k := by rw [← hwk]; exact schedule256_prefix_len _ (by simp [SHA256.blockWords]) k
        dsimp only [stepSched]
        rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
        rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok, tsArrGet_w32Hi wk _ (by omega), bind_ok,
            tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok, tsArrGet_w32Lo wk _ (by omega), bind_ok]
        have hxH := w32Hi_lt wk[k + 16 - 15]!; have hxL := w32Lo_lt wk[k + 16 - 15]!
        rw [tsUshr32_ok (lt16_u32 hxH) (by omega), bind_ok,
            tsBitAnd_mask_ok _ 7 hxL (by omega), bind_ok, tsShl_mask_ok _ 7 9 (by omega), bind_ok,
            tsBitOr32_ok (lt16_i32 (nat_shr_lt16 hxH)) (lt16_i32 (nat_masked_shl_lt16 (k := 9) (by omega))), bind_ok,
            tsUshr32_ok (lt16_u32 hxL) (by omega), bind_ok,
            tsBitAnd_mask_ok _ 2 hxH (by omega), bind_ok, tsShl_mask_ok _ 2 14 (by omega), bind_ok,
            tsBitOr32_ok (lt16_i32 (nat_shr_lt16 hxL)) (lt16_i32 (nat_masked_shl_lt16 (k := 14) (by omega))), bind_ok,
            tsBitXor32_ok (lt16_u32 (nat_or_lt16 (nat_shr_lt16 hxH) (nat_masked_shl_lt16 (k := 9) (by omega))))
                          (lt16_u32 (nat_or_lt16 (nat_shr_lt16 hxL) (nat_masked_shl_lt16 (k := 14) (by omega)))), bind_ok,
            tsUshr32_ok (lt16_u32 hxH) (by omega), bind_ok,
            tsBitXor32_ok (lt16_u32 (nat_xor_lt16 (nat_or_lt16 (nat_shr_lt16 hxH) (nat_masked_shl_lt16 (k := 9) (by omega)))
                                                  (nat_or_lt16 (nat_shr_lt16 hxL) (nat_masked_shl_lt16 (k := 14) (by omega)))))
                          (lt16_u32 (nat_shr_lt16 hxH)), bind_ok]
        rw [show ((w32Hi wk[k + 16 - 15]! >>> 7) ||| ((w32Lo wk[k + 16 - 15]! &&& (2 ^ 7 - 1)) <<< 9)) ^^^
                 ((w32Lo wk[k + 16 - 15]! >>> 2) ||| ((w32Hi wk[k + 16 - 15]! &&& (2 ^ 2 - 1)) <<< 14)) ^^^
                 (w32Hi wk[k + 16 - 15]! >>> 3) = w32Hi (SHA256.ssig0 wk[k + 16 - 15]!) from sha256_s0_hi _]
        rw [tsUshr32_ok (lt16_u32 hxL) (by omega), bind_ok,
            tsBitAnd_mask_ok _ 7 hxH (by omega), bind_ok, tsShl_mask_ok _ 7 9 (by omega), bind_ok,
            tsBitOr32_ok (lt16_i32 (nat_shr_lt16 hxL)) (lt16_i32 (nat_masked_shl_lt16 (k := 9) (by omega))), bind_ok,
            tsUshr32_ok (lt16_u32 hxH) (by omega), bind_ok,
            tsBitAnd_mask_ok _ 2 hxL (by omega), bind_ok, tsShl_mask_ok _ 2 14 (by omega), bind_ok,
            tsBitOr32_ok (lt16_i32 (nat_shr_lt16 hxH)) (lt16_i32 (nat_masked_shl_lt16 (k := 14) (by omega))), bind_ok,
            tsBitXor32_ok (lt16_u32 (nat_or_lt16 (nat_shr_lt16 hxL) (nat_masked_shl_lt16 (k := 9) (by omega))))
                          (lt16_u32 (nat_or_lt16 (nat_shr_lt16 hxH) (nat_masked_shl_lt16 (k := 14) (by omega)))), bind_ok,
            tsUshr32_ok (lt16_u32 hxL) (by omega), bind_ok,
            tsBitAnd_mask_ok _ 3 hxH (by omega), bind_ok, tsShl_mask_ok _ 3 13 (by omega), bind_ok,
            tsBitOr32_ok (lt16_i32 (nat_shr_lt16 hxL)) (lt16_i32 (nat_masked_shl_lt16 (k := 13) (by omega))), bind_ok,
            tsBitXor32_ok (lt16_u32 (nat_xor_lt16 (nat_or_lt16 (nat_shr_lt16 hxL) (nat_masked_shl_lt16 (k := 9) (by omega)))
                                                  (nat_or_lt16 (nat_shr_lt16 hxH) (nat_masked_shl_lt16 (k := 14) (by omega)))))
                          (lt16_u32 (nat_or_lt16 (nat_shr_lt16 hxL) (nat_masked_shl_lt16 (k := 13) (by omega)))), bind_ok]
        rw [show ((w32Lo wk[k + 16 - 15]! >>> 7) ||| ((w32Hi wk[k + 16 - 15]! &&& (2 ^ 7 - 1)) <<< 9)) ^^^
                 ((w32Hi wk[k + 16 - 15]! >>> 2) ||| ((w32Lo wk[k + 16 - 15]! &&& (2 ^ 2 - 1)) <<< 14)) ^^^
                 ((w32Lo wk[k + 16 - 15]! >>> 3) ||| ((w32Hi wk[k + 16 - 15]! &&& (2 ^ 3 - 1)) <<< 13)) =
                 w32Lo (SHA256.ssig0 wk[k + 16 - 15]!) from sha256_s0_lo _]
        rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok, tsArrGet_w32Hi wk _ (by omega), bind_ok,
            tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok, tsArrGet_w32Lo wk _ (by omega), bind_ok]
        have hyH := w32Hi_lt wk[k + 16 - 2]!; have hyL := w32Lo_lt wk[k + 16 - 2]!
        rw [tsUshr32_ok (lt16_u32 hyL) (by omega), bind_ok,
            tsBitAnd_mask_ok _ 1 hyH (by omega), bind_ok, tsShl_mask_ok _ 1 15 (by omega), bind_ok,
            tsBitOr32_ok (lt16_i32 (nat_shr_lt16 hyL)) (lt16_i32 (nat_masked_shl_lt16 (k := 15) (by omega))), bind_ok,
            tsUshr32_ok (lt16_u32 hyL) (by omega), bind_ok,
            tsBitAnd_mask_ok _ 3 hyH (by omega), bind_ok, tsShl_mask_ok _ 3 13 (by omega), bind_ok,
            tsBitOr32_ok (lt16_i32 (nat_shr_lt16 hyL)) (lt16_i32 (nat_masked_shl_lt16 (k := 13) (by omega))), bind_ok,
            tsBitXor32_ok (lt16_u32 (nat_or_lt16 (nat_shr_lt16 hyL) (nat_masked_shl_lt16 (k := 15) (by omega))))
                          (lt16_u32 (nat_or_lt16 (nat_shr_lt16 hyL) (nat_masked_shl_lt16 (k := 13) (by omega)))), bind_ok,
            tsUshr32_ok (lt16_u32 hyH) (by omega), bind_ok,
            tsBitXor32_ok (lt16_u32 (nat_xor_lt16 (nat_or_lt16 (nat_shr_lt16 hyL) (nat_masked_shl_lt16 (k := 15) (by omega)))
                                                  (nat_or_lt16 (nat_shr_lt16 hyL) (nat_masked_shl_lt16 (k := 13) (by omega)))))
                          (lt16_u32 (nat_shr_lt16 hyH)), bind_ok]
        rw [show ((w32Lo wk[k + 16 - 2]! >>> 1) ||| ((w32Hi wk[k + 16 - 2]! &&& (2 ^ 1 - 1)) <<< 15)) ^^^
                 ((w32Lo wk[k + 16 - 2]! >>> 3) ||| ((w32Hi wk[k + 16 - 2]! &&& (2 ^ 3 - 1)) <<< 13)) ^^^
                 (w32Hi wk[k + 16 - 2]! >>> 10) = w32Hi (SHA256.ssig1 wk[k + 16 - 2]!) from sha256_s1_hi _]
        rw [tsUshr32_ok (lt16_u32 hyH) (by omega), bind_ok,
            tsBitAnd_mask_ok _ 1 hyL (by omega), bind_ok, tsShl_mask_ok _ 1 15 (by omega), bind_ok,
            tsBitOr32_ok (lt16_i32 (nat_shr_lt16 hyH)) (lt16_i32 (nat_masked_shl_lt16 (k := 15) (by omega))), bind_ok,
            tsUshr32_ok (lt16_u32 hyH) (by omega), bind_ok,
            tsBitAnd_mask_ok _ 3 hyL (by omega), bind_ok, tsShl_mask_ok _ 3 13 (by omega), bind_ok,
            tsBitOr32_ok (lt16_i32 (nat_shr_lt16 hyH)) (lt16_i32 (nat_masked_shl_lt16 (k := 13) (by omega))), bind_ok,
            tsBitXor32_ok (lt16_u32 (nat_or_lt16 (nat_shr_lt16 hyH) (nat_masked_shl_lt16 (k := 15) (by omega))))
                          (lt16_u32 (nat_or_lt16 (nat_shr_lt16 hyH) (nat_masked_shl_lt16 (k := 13) (by omega)))), bind_ok,
            tsUshr32_ok (lt16_u32 hyL) (by omega), bind_ok,
            tsBitAnd_mask_ok _ 10 hyH (by omega), bind_ok, tsShl_mask_ok _ 10 6 (by omega), bind_ok,
            tsBitOr32_ok (lt16_i32 (nat_shr_lt16 hyL)) (lt16_i32 (nat_masked_shl_lt16 (k := 6) (by omega))), bind_ok,
            tsBitXor32_ok (lt16_u32 (nat_xor_lt16 (nat_or_lt16 (nat_shr_lt16 hyH) (nat_masked_shl_lt16 (k := 15) (by omega)))
                                                  (nat_or_lt16 (nat_shr_lt16 hyH) (nat_masked_shl_lt16 (k := 13) (by omega)))))
                          (lt16_u32 (nat_or_lt16 (nat_shr_lt16 hyL) (nat_masked_shl_lt16 (k := 6) (by omega)))), bind_ok]
        rw [show ((w32Hi wk[k + 16 - 2]! >>> 1) ||| ((w32Lo wk[k + 16 - 2]! &&& (2 ^ 1 - 1)) <<< 15)) ^^^
                 ((w32Hi wk[k + 16 - 2]! >>> 3) ||| ((w32Lo wk[k + 16 - 2]! &&& (2 ^ 3 - 1)) <<< 13)) ^^^
                 ((w32Lo wk[k + 16 - 2]! >>> 10) ||| ((w32Hi wk[k + 16 - 2]! &&& (2 ^ 10 - 1)) <<< 6)) =
                 w32Lo (SHA256.ssig1 wk[k + 16 - 2]!) from sha256_s1_lo _]
        have h1 := w32Lo_lt (SHA256.ssig1 wk[k + 16 - 2]!); have h2 := w32Lo_lt wk[k + 16 - 7]!
        have h3 := w32Lo_lt (SHA256.ssig0 wk[k + 16 - 15]!); have h4 := w32Lo_lt wk[k + 16 - 16]!
        have h5 := w32Hi_lt (SHA256.ssig1 wk[k + 16 - 2]!); have h6 := w32Hi_lt wk[k + 16 - 7]!
        have h7 := w32Hi_lt (SHA256.ssig0 wk[k + 16 - 15]!); have h8 := w32Hi_lt wk[k + 16 - 16]!
        rw [bind_ok, tsArrGet_w32Lo wk _ (by omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            bind_ok, tsArrGet_w32Lo wk _ (by omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            bind_ok, tsArrGet_w32Hi wk _ (by omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            bind_ok, tsArrGet_w32Hi wk _ (by omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
            tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
            tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
            tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok]
        rw [w32_add4_lo, w32_add4_hi]
        simp [SHA256.scheduleStep, hlen, Nat.add_comm]; rfl
    simpa [SHA256.schedule, nat_repeat_eq_foldl] using hinv 48 (Nat.le_refl 48)
  rw [hsched, bind_ok]
  let w := SHA256.schedule block
  have hw_len : w.length = 64 := by
    show (Nat.repeat SHA256.scheduleStep 48 (SHA256.blockWords block)).length = 64
    rw [nat_repeat_eq_foldl]; exact schedule256_prefix_len _ (by simp [SHA256.blockWords]) 48
  rw [tsArrGet_w32Hi st 0 (by omega), bind_ok, tsArrGet_w32Lo st 0 (by omega), bind_ok,
      tsArrGet_w32Hi st 1 (by omega), bind_ok, tsArrGet_w32Lo st 1 (by omega), bind_ok,
      tsArrGet_w32Hi st 2 (by omega), bind_ok, tsArrGet_w32Lo st 2 (by omega), bind_ok,
      tsArrGet_w32Hi st 3 (by omega), bind_ok, tsArrGet_w32Lo st 3 (by omega), bind_ok,
      tsArrGet_w32Hi st 4 (by omega), bind_ok, tsArrGet_w32Lo st 4 (by omega), bind_ok,
      tsArrGet_w32Hi st 5 (by omega), bind_ok, tsArrGet_w32Lo st 5 (by omega), bind_ok,
      tsArrGet_w32Hi st 6 (by omega), bind_ok, tsArrGet_w32Lo st 6 (by omega), bind_ok,
      tsArrGet_w32Hi st 7 (by omega), bind_ok, tsArrGet_w32Lo st 7 (by omega), bind_ok]
  dsimp only
  let encSt : SHA256.State → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
    fun (a, b, c, d, e, f, g, h) =>
      (w32Hi h, w32Lo h, w32Hi g, w32Lo g, w32Hi f, w32Lo f, w32Lo e, w32Hi e,
       w32Hi d, w32Lo d, w32Hi c, w32Lo c, w32Hi b, w32Lo b, w32Lo a, w32Hi a)
  let initS : SHA256.State := (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)
  have hrounds : ∀ k ≤ 64,
      tsForRange k (encSt initS) (fun (hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah) t => do
        let __t106 ← tsUshr32 eh 6; let __t107 ← tsBitAnd32 el 63; let __t108 ← tsShl32 __t107 10
        let __t109 ← tsBitOr32 __t106 __t108
        let __t110 ← tsUshr32 eh 11; let __t111 ← tsBitAnd32 el 2047; let __t112 ← tsShl32 __t111 5
        let __t113 ← tsBitOr32 __t110 __t112; let __t114 ← tsBitXor32 __t109 __t113
        let __t115 ← tsUshr32 el 9; let __t116 ← tsBitAnd32 eh 511; let __t117 ← tsShl32 __t116 7
        let __t118 ← tsBitOr32 __t115 __t117; let __t119 ← tsBitXor32 __t114 __t118; let S1h := __t119
        let __t120 ← tsUshr32 el 6; let __t121 ← tsBitAnd32 eh 63; let __t122 ← tsShl32 __t121 10
        let __t123 ← tsBitOr32 __t120 __t122
        let __t124 ← tsUshr32 el 11; let __t125 ← tsBitAnd32 eh 2047; let __t126 ← tsShl32 __t125 5
        let __t127 ← tsBitOr32 __t124 __t126; let __t128 ← tsBitXor32 __t123 __t127
        let __t129 ← tsUshr32 eh 9; let __t130 ← tsBitAnd32 el 511; let __t131 ← tsShl32 __t130 7
        let __t132 ← tsBitOr32 __t129 __t131; let __t133 ← tsBitXor32 __t128 __t132; let S1l := __t133
        let __t134 ← tsBitAnd32 eh fh; let __t135 ← tsBitXor32 eh 65535; let __t136 ← tsBitAnd32 __t135 gh
        let __t137 ← tsBitXor32 __t134 __t136; let chh := __t137
        let __t138 ← tsBitAnd32 el fl; let __t139 ← tsBitXor32 el 65535; let __t140 ← tsBitAnd32 __t139 gl
        let __t141 ← tsBitXor32 __t138 __t140; let chl := __t141
        let __t142 ← tsAdd hl S1l; let __t143 ← tsAdd __t142 chl
        let __el144 ← tsArrGet K256_LO t; let __t145 ← tsAdd __t143 __el144
        let __el146 ← tsArrGet (w.map w32Lo) t; let __t147 ← tsAdd __t145 __el146; let t1LoSum := __t147
        let __t148 ← tsBitAnd32 t1LoSum 65535; let t1l := __t148
        let __t149 ← tsAdd hh S1h; let __t150 ← tsAdd __t149 chh
        let __el151 ← tsArrGet K256_HI t; let __t152 ← tsAdd __t150 __el151
        let __el153 ← tsArrGet (w.map w32Hi) t; let __t154 ← tsAdd __t152 __el153
        let __t155 ← tsUshr32 t1LoSum 16; let __t156 ← tsAdd __t154 __t155
        let __t157 ← tsBitAnd32 __t156 65535; let t1h := __t157
        let __t158 ← tsUshr32 ah 2; let __t159 ← tsBitAnd32 al 3; let __t160 ← tsShl32 __t159 14
        let __t161 ← tsBitOr32 __t158 __t160
        let __t162 ← tsUshr32 ah 13; let __t163 ← tsBitAnd32 al 8191; let __t164 ← tsShl32 __t163 3
        let __t165 ← tsBitOr32 __t162 __t164; let __t166 ← tsBitXor32 __t161 __t165
        let __t167 ← tsUshr32 al 6; let __t168 ← tsBitAnd32 ah 63; let __t169 ← tsShl32 __t168 10
        let __t170 ← tsBitOr32 __t167 __t169; let __t171 ← tsBitXor32 __t166 __t170; let S0h := __t171
        let __t172 ← tsUshr32 al 2; let __t173 ← tsBitAnd32 ah 3; let __t174 ← tsShl32 __t173 14
        let __t175 ← tsBitOr32 __t172 __t174
        let __t176 ← tsUshr32 al 13; let __t177 ← tsBitAnd32 ah 8191; let __t178 ← tsShl32 __t177 3
        let __t179 ← tsBitOr32 __t176 __t178; let __t180 ← tsBitXor32 __t175 __t179
        let __t181 ← tsUshr32 ah 6; let __t182 ← tsBitAnd32 al 63; let __t183 ← tsShl32 __t182 10
        let __t184 ← tsBitOr32 __t181 __t183; let __t185 ← tsBitXor32 __t180 __t184; let S0l := __t185
        let __t186 ← tsBitAnd32 ah bh; let __t187 ← tsBitAnd32 ah ch; let __t188 ← tsBitXor32 __t186 __t187
        let __t189 ← tsBitAnd32 bh ch; let __t190 ← tsBitXor32 __t188 __t189; let majh := __t190
        let __t191 ← tsBitAnd32 al bl; let __t192 ← tsBitAnd32 al cl; let __t193 ← tsBitXor32 __t191 __t192
        let __t194 ← tsBitAnd32 bl cl; let __t195 ← tsBitXor32 __t193 __t194; let majl := __t195
        let __t196 ← tsAdd S0l majl; let t2LoSum := __t196
        let __t197 ← tsBitAnd32 t2LoSum 65535; let t2l := __t197
        let __t198 ← tsAdd S0h majh; let __t199 ← tsUshr32 t2LoSum 16
        let __t200 ← tsAdd __t198 __t199; let __t201 ← tsBitAnd32 __t200 65535; let t2h := __t201
        let __t202 ← tsAdd dl t1l; let newELoSum := __t202
        let __t203 ← tsAdd t1l t2l; let newALoSum := __t203
        let hh := gh; let hl := gl; let gh := fh; let gl := fl; let fh := eh; let fl := el
        let __t204 ← tsBitAnd32 newELoSum 65535; let el := __t204
        let __t205 ← tsAdd dh t1h; let __t206 ← tsUshr32 newELoSum 16
        let __t207 ← tsAdd __t205 __t206; let __t208 ← tsBitAnd32 __t207 65535; let eh := __t208
        let dh := ch; let dl := cl; let ch := bh; let cl := bl; let bh := ah; let bl := al
        let __t209 ← tsBitAnd32 newALoSum 65535; let al := __t209
        let __t210 ← tsAdd t1h t2h; let __t211 ← tsUshr32 newALoSum 16
        let __t212 ← tsAdd __t210 __t211; let __t213 ← tsBitAnd32 __t212 65535; let ah := __t213
        pure (hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah)) =
      .ok (encSt ((List.range k).foldl (SHA256.round w) initS)) := by
    intro k hk; induction k with
    | zero => simp [tsForRange, tsForRangeGo]
    | succ k ih =>
      rw [tsForRange_succ _ _ k (by unfold MAX_SAFE_INT; omega), ih (by omega), bind_ok,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases (List.range k).foldl (SHA256.round w) initS with ⟨a, b, c, d, e, f, g, h⟩
      dsimp only [encSt, SHA256.round]
      have haH := w32Hi_lt a; have haL := w32Lo_lt a; have hbH := w32Hi_lt b; have hbL := w32Lo_lt b
      have hcH := w32Hi_lt c; have hcL := w32Lo_lt c; have hdH := w32Hi_lt d; have hdL := w32Lo_lt d
      have heH := w32Hi_lt e; have heL := w32Lo_lt e; have hfH := w32Hi_lt f; have hfL := w32Lo_lt f
      have hgH := w32Hi_lt g; have hgL := w32Lo_lt g; have hhH := w32Hi_lt h; have hhL := w32Lo_lt h
      rw [tsUshr32_ok (lt16_u32 heH) (by omega), bind_ok, tsBitAnd_mask_ok _ 6 heL (by omega), bind_ok, tsShl_mask_ok _ 6 10 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 heH)) (lt16_i32 (nat_masked_shl_lt16 (k := 10) (by omega))), bind_ok,
          tsUshr32_ok (lt16_u32 heH) (by omega), bind_ok, tsBitAnd_mask_ok _ 11 heL (by omega), bind_ok, tsShl_mask_ok _ 11 5 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 heH)) (lt16_i32 (nat_masked_shl_lt16 (k := 5) (by omega))), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_or_lt16 (nat_shr_lt16 heH) (nat_masked_shl_lt16 (k := 10) (by omega))))
                        (lt16_u32 (nat_or_lt16 (nat_shr_lt16 heH) (nat_masked_shl_lt16 (k := 5) (by omega)))), bind_ok,
          tsUshr32_ok (lt16_u32 heL) (by omega), bind_ok, tsBitAnd_mask_ok _ 9 heH (by omega), bind_ok, tsShl_mask_ok _ 9 7 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 heL)) (lt16_i32 (nat_masked_shl_lt16 (k := 7) (by omega))), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_xor_lt16 (nat_or_lt16 (nat_shr_lt16 heH) (nat_masked_shl_lt16 (k := 10) (by omega)))
                                                (nat_or_lt16 (nat_shr_lt16 heH) (nat_masked_shl_lt16 (k := 5) (by omega)))))
                        (lt16_u32 (nat_or_lt16 (nat_shr_lt16 heL) (nat_masked_shl_lt16 (k := 7) (by omega)))), bind_ok]
      rw [show ((w32Hi e >>> 6) ||| ((w32Lo e &&& (2 ^ 6 - 1)) <<< 10)) ^^^
               ((w32Hi e >>> 11) ||| ((w32Lo e &&& (2 ^ 11 - 1)) <<< 5)) ^^^
               ((w32Lo e >>> 9) ||| ((w32Hi e &&& (2 ^ 9 - 1)) <<< 7)) = w32Hi (SHA256.bsig1 e) from sha256_S1_hi e]
      rw [tsUshr32_ok (lt16_u32 heL) (by omega), bind_ok, tsBitAnd_mask_ok _ 6 heH (by omega), bind_ok, tsShl_mask_ok _ 6 10 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 heL)) (lt16_i32 (nat_masked_shl_lt16 (k := 10) (by omega))), bind_ok,
          tsUshr32_ok (lt16_u32 heL) (by omega), bind_ok, tsBitAnd_mask_ok _ 11 heH (by omega), bind_ok, tsShl_mask_ok _ 11 5 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 heL)) (lt16_i32 (nat_masked_shl_lt16 (k := 5) (by omega))), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_or_lt16 (nat_shr_lt16 heL) (nat_masked_shl_lt16 (k := 10) (by omega))))
                        (lt16_u32 (nat_or_lt16 (nat_shr_lt16 heL) (nat_masked_shl_lt16 (k := 5) (by omega)))), bind_ok,
          tsUshr32_ok (lt16_u32 heH) (by omega), bind_ok, tsBitAnd_mask_ok _ 9 heL (by omega), bind_ok, tsShl_mask_ok _ 9 7 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 heH)) (lt16_i32 (nat_masked_shl_lt16 (k := 7) (by omega))), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_xor_lt16 (nat_or_lt16 (nat_shr_lt16 heL) (nat_masked_shl_lt16 (k := 10) (by omega)))
                                                (nat_or_lt16 (nat_shr_lt16 heL) (nat_masked_shl_lt16 (k := 5) (by omega)))))
                        (lt16_u32 (nat_or_lt16 (nat_shr_lt16 heH) (nat_masked_shl_lt16 (k := 7) (by omega)))), bind_ok]
      rw [show ((w32Lo e >>> 6) ||| ((w32Hi e &&& (2 ^ 6 - 1)) <<< 10)) ^^^
               ((w32Lo e >>> 11) ||| ((w32Hi e &&& (2 ^ 11 - 1)) <<< 5)) ^^^
               ((w32Hi e >>> 9) ||| ((w32Lo e &&& (2 ^ 9 - 1)) <<< 7)) = w32Lo (SHA256.bsig1 e) from sha256_S1_lo e]
      rw [tsBitAnd32_ok (lt16_u32 heH) (lt16_u32 hfH), bind_ok,
          tsBitXor32_ok (lt16_u32 heH) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 (nat_xor_ffff_lt heH)) (lt16_u32 hgH), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_and_lt16 heH)) (lt16_u32 (nat_and_lt16 (nat_xor_ffff_lt heH))), bind_ok,
          w32_ch_hi e f g]
      rw [tsBitAnd32_ok (lt16_u32 heL) (lt16_u32 hfL), bind_ok,
          tsBitXor32_ok (lt16_u32 heL) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 (nat_xor_ffff_lt heL)) (lt16_u32 hgL), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_and_lt16 heL)) (lt16_u32 (nat_and_lt16 (nat_xor_ffff_lt heL))), bind_ok,
          w32_ch_lo e f g]
      have hS1H := w32Hi_lt (SHA256.bsig1 e); have hS1L := w32Lo_lt (SHA256.bsig1 e)
      have hchH := w32Hi_lt (SHA256.ch e f g); have hchL := w32Lo_lt (SHA256.ch e f g)
      have hKH := w32Hi_lt SHA256.K[k]!; have hKL := w32Lo_lt SHA256.K[k]!
      have hWH := w32Hi_lt w[k]!; have hWL := w32Lo_lt w[k]!
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          K256_LO_eq, tsArrGet_w32Lo SHA256.K k (by show k < 64; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_w32Lo w k (by omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          K256_HI_eq, tsArrGet_w32Hi SHA256.K k (by show k < 64; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_w32Hi w k (by omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          w32_add5_lo, w32_add5_hi]
      let t1 := h + SHA256.bsig1 e + SHA256.ch e f g + SHA256.K[k]! + w[k]!
      rw [tsUshr32_ok (lt16_u32 haH) (by omega), bind_ok, tsBitAnd_mask_ok _ 2 haL (by omega), bind_ok, tsShl_mask_ok _ 2 14 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 haH)) (lt16_i32 (nat_masked_shl_lt16 (k := 14) (by omega))), bind_ok,
          tsUshr32_ok (lt16_u32 haH) (by omega), bind_ok, tsBitAnd_mask_ok _ 13 haL (by omega), bind_ok, tsShl_mask_ok _ 13 3 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 haH)) (lt16_i32 (nat_masked_shl_lt16 (k := 3) (by omega))), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_or_lt16 (nat_shr_lt16 haH) (nat_masked_shl_lt16 (k := 14) (by omega))))
                        (lt16_u32 (nat_or_lt16 (nat_shr_lt16 haH) (nat_masked_shl_lt16 (k := 3) (by omega)))), bind_ok,
          tsUshr32_ok (lt16_u32 haL) (by omega), bind_ok, tsBitAnd_mask_ok _ 6 haH (by omega), bind_ok, tsShl_mask_ok _ 6 10 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 haL)) (lt16_i32 (nat_masked_shl_lt16 (k := 10) (by omega))), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_xor_lt16 (nat_or_lt16 (nat_shr_lt16 haH) (nat_masked_shl_lt16 (k := 14) (by omega)))
                                                (nat_or_lt16 (nat_shr_lt16 haH) (nat_masked_shl_lt16 (k := 3) (by omega)))))
                        (lt16_u32 (nat_or_lt16 (nat_shr_lt16 haL) (nat_masked_shl_lt16 (k := 10) (by omega)))), bind_ok]
      rw [show ((w32Hi a >>> 2) ||| ((w32Lo a &&& (2 ^ 2 - 1)) <<< 14)) ^^^
               ((w32Hi a >>> 13) ||| ((w32Lo a &&& (2 ^ 13 - 1)) <<< 3)) ^^^
               ((w32Lo a >>> 6) ||| ((w32Hi a &&& (2 ^ 6 - 1)) <<< 10)) = w32Hi (SHA256.bsig0 a) from sha256_S0_hi a]
      rw [tsUshr32_ok (lt16_u32 haL) (by omega), bind_ok, tsBitAnd_mask_ok _ 2 haH (by omega), bind_ok, tsShl_mask_ok _ 2 14 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 haL)) (lt16_i32 (nat_masked_shl_lt16 (k := 14) (by omega))), bind_ok,
          tsUshr32_ok (lt16_u32 haL) (by omega), bind_ok, tsBitAnd_mask_ok _ 13 haH (by omega), bind_ok, tsShl_mask_ok _ 13 3 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 haL)) (lt16_i32 (nat_masked_shl_lt16 (k := 3) (by omega))), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_or_lt16 (nat_shr_lt16 haL) (nat_masked_shl_lt16 (k := 14) (by omega))))
                        (lt16_u32 (nat_or_lt16 (nat_shr_lt16 haL) (nat_masked_shl_lt16 (k := 3) (by omega)))), bind_ok,
          tsUshr32_ok (lt16_u32 haH) (by omega), bind_ok, tsBitAnd_mask_ok _ 6 haL (by omega), bind_ok, tsShl_mask_ok _ 6 10 (by omega), bind_ok,
          tsBitOr32_ok (lt16_i32 (nat_shr_lt16 haH)) (lt16_i32 (nat_masked_shl_lt16 (k := 10) (by omega))), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_xor_lt16 (nat_or_lt16 (nat_shr_lt16 haL) (nat_masked_shl_lt16 (k := 14) (by omega)))
                                                (nat_or_lt16 (nat_shr_lt16 haL) (nat_masked_shl_lt16 (k := 3) (by omega)))))
                        (lt16_u32 (nat_or_lt16 (nat_shr_lt16 haH) (nat_masked_shl_lt16 (k := 10) (by omega)))), bind_ok]
      rw [show ((w32Lo a >>> 2) ||| ((w32Hi a &&& (2 ^ 2 - 1)) <<< 14)) ^^^
               ((w32Lo a >>> 13) ||| ((w32Hi a &&& (2 ^ 13 - 1)) <<< 3)) ^^^
               ((w32Hi a >>> 6) ||| ((w32Lo a &&& (2 ^ 6 - 1)) <<< 10)) = w32Lo (SHA256.bsig0 a) from sha256_S0_lo a]
      rw [tsBitAnd32_ok (lt16_u32 haH) (lt16_u32 hbH), bind_ok,
          tsBitAnd32_ok (lt16_u32 haH) (lt16_u32 hcH), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_and_lt16 haH)) (lt16_u32 (nat_and_lt16 haH)), bind_ok,
          tsBitAnd32_ok (lt16_u32 hbH) (lt16_u32 hcH), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_xor_lt16 (nat_and_lt16 haH) (nat_and_lt16 haH))) (lt16_u32 (nat_and_lt16 hbH)), bind_ok,
          w32_maj_hi a b c]
      rw [tsBitAnd32_ok (lt16_u32 haL) (lt16_u32 hbL), bind_ok,
          tsBitAnd32_ok (lt16_u32 haL) (lt16_u32 hcL), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_and_lt16 haL)) (lt16_u32 (nat_and_lt16 haL)), bind_ok,
          tsBitAnd32_ok (lt16_u32 hbL) (lt16_u32 hcL), bind_ok,
          tsBitXor32_ok (lt16_u32 (nat_xor_lt16 (nat_and_lt16 haL) (nat_and_lt16 haL))) (lt16_u32 (nat_and_lt16 hbL)), bind_ok,
          w32_maj_lo a b c]
      have hS0H := w32Hi_lt (SHA256.bsig0 a); have hS0L := w32Lo_lt (SHA256.bsig0 a)
      have hmajH := w32Hi_lt (SHA256.maj a b c); have hmajL := w32Lo_lt (SHA256.maj a b c)
      have ht1H : w32Hi (h + SHA256.bsig1 e + SHA256.ch e f g + SHA256.K[k]! + w[k]!) < 65536 := w32Hi_lt _
      have ht1L : w32Lo (h + SHA256.bsig1 e + SHA256.ch e f g + SHA256.K[k]! + w[k]!) < 65536 := w32Lo_lt _
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          w32_add2_lo, w32_add2_hi]
      let t2 := SHA256.bsig0 a + SHA256.maj a b c
      have ht2H : w32Hi (SHA256.bsig0 a + SHA256.maj a b c) < 65536 := w32Hi_lt _
      have ht2L : w32Lo (SHA256.bsig0 a + SHA256.maj a b c) < 65536 := w32Lo_lt _
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          w32_add2_lo d t1, w32_add2_hi d t1, w32_add2_lo t1 t2, w32_add2_hi t1 t2]; rfl
  rw [hrounds 64 (Nat.le_refl 64), bind_ok]
  rcases (List.range 64).foldl (SHA256.round w) initS with ⟨a, b, c, d, e, f, g, h⟩
  dsimp only [encSt]
  let addW : List SHA256.Word := [a, b, c, d, e, f, g, h]
  have haddH : [w32Hi a, w32Hi b, w32Hi c, w32Hi d, w32Hi e, w32Hi f, w32Hi g, w32Hi h] = addW.map w32Hi := rfl
  have haddL : [w32Lo a, w32Lo b, w32Lo c, w32Lo d, w32Lo e, w32Lo f, w32Lo g, w32Lo h] = addW.map w32Lo := rfl
  rw [haddH, haddL]
  have hfin : tsForRange 8 (([] : List Nat), ([] : List Nat)) (fun (outLo, outHi) i => do
      let __el214 ← tsArrGet (st.map w32Lo) i; let __el215 ← tsArrGet (addW.map w32Lo) i
      let __t216 ← tsAdd __el214 __el215; let s := __t216
      let __t217 ← tsBitAnd32 s 65535; let outLo := outLo ++ [__t217]
      let __el218 ← tsArrGet (st.map w32Hi) i; let __el219 ← tsArrGet (addW.map w32Hi) i
      let __t220 ← tsAdd __el218 __el219; let __t221 ← tsUshr32 s 16
      let __t222 ← tsAdd __t220 __t221; let __t223 ← tsBitAnd32 __t222 65535
      let outHi := outHi ++ [__t223]; pure (outLo, outHi)) =
      .ok ([st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d, st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h].map w32Lo,
           [st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d, st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h].map w32Hi) := by
    have hstep := tsForRange_eq_foldl
      (fun (acc : List Nat × List Nat) i => do
        let __el214 ← tsArrGet (st.map w32Lo) i; let __el215 ← tsArrGet (addW.map w32Lo) i
        let __t216 ← tsAdd __el214 __el215; let s := __t216
        let __t217 ← tsBitAnd32 s 65535; let outLo := acc.1 ++ [__t217]
        let __el218 ← tsArrGet (st.map w32Hi) i; let __el219 ← tsArrGet (addW.map w32Hi) i
        let __t220 ← tsAdd __el218 __el219; let __t221 ← tsUshr32 s 16
        let __t222 ← tsAdd __t220 __t221; let __t223 ← tsBitAnd32 __t222 65535
        let outHi := acc.2 ++ [__t223]; pure (outLo, outHi))
      (fun (acc : List Nat × List Nat) i =>
        (acc.1 ++ [w32Lo (st[i]! + addW[i]!)], acc.2 ++ [w32Hi (st[i]! + addW[i]!)]))
      8 ([], []) (by unfold MAX_SAFE_INT; omega)
      (by
        intro i acc hi _
        have h1 := w32Lo_lt st[i]!; have h2 := w32Lo_lt addW[i]!
        have h3 := w32Hi_lt st[i]!; have h4 := w32Hi_lt addW[i]!
        rw [tsArrGet_w32Lo st i (by omega), bind_ok, tsArrGet_w32Lo addW i (by simp [addW]; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok]; dsimp only; rw [
            tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
            tsArrGet_w32Hi st i (by omega), bind_ok, tsArrGet_w32Hi addW i (by simp [addW]; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
            tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
            tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
            w32_add2_lo, w32_add2_hi]; rfl)
    rw [hstep]; simp [addW, List.range_succ]
  rw [hfin, bind_ok, pure_eq_ok]

private theorem sha256_pad_len_mod (msg : Spec.Bytes) :
    (SHA256.pad msg).length % 64 = 0 ∧ (SHA256.pad msg).length ≤ msg.length + 72 := by
  unfold SHA256.pad Spec.toByte
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, List.length_map, List.length_range]
  have hm : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  omega

private theorem sha256_compress_len (st : List SHA256.Word) (b : Spec.Bytes) : (SHA256.compress st b).length = 8 := by
  unfold SHA256.compress; simp

theorem sha256Core_correct (msg : Spec.Bytes) (hmsg : msg.length ≤ 2 ^ 49) :
    sha256Core msg = .ok (Spec.sha256 msg) := by
  unfold sha256Core Spec.sha256
  rw [sha256Pad_correct msg hmsg, bind_ok]
  dsimp only
  generalize hp_eq : SHA256.pad msg = p
  have ⟨hp_mod, hp_le⟩ : p.length % 64 = 0 ∧ p.length ≤ msg.length + 72 := by rw [← hp_eq]; exact sha256_pad_len_mod msg
  have hp_safe : p.length ≤ MAX_SAFE_INT := by unfold MAX_SAFE_INT; omega
  rw [tsBytesLen_ok hp_safe, bind_ok,
      tsDivFloor_ok hp_safe (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok]
  have hblocks : p.length / 64 ≤ MAX_SAFE_INT := by omega
  have hfold_len : ∀ k, ((List.range k).foldl (fun st i => SHA256.compress st (SHA256.blockAt p i)) SHA256.H0).length = 8 := by
    intro k; induction k with
    | zero => rfl
    | succ k _ => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact sha256_compress_len _ _
  have hloop : ∀ k ≤ p.length / 64,
      tsForRange k (H256_HI, H256_LO) (fun (stHi, stLo) j => do
        let __t4 ← tsMul 64 j; let __t5 ← tsMul 64 j; let __t6 ← tsAdd __t5 64
        let __r7 ← tsBytesSlice p __t4 __t6
        let __r8 ← sha256Compress stHi stLo __r7
        let nxt : U64State := __r8
        pure (nxt.hi, nxt.lo)) =
      .ok (((List.range k).foldl (fun st i => SHA256.compress st (SHA256.blockAt p i)) SHA256.H0).map w32Hi,
           ((List.range k).foldl (fun st i => SHA256.compress st (SHA256.blockAt p i)) SHA256.H0).map w32Lo) := by
    intro k hk; induction k with
    | zero => simp [tsForRange, tsForRangeGo, H256_HI_eq, H256_LO_eq]
    | succ k ih =>
      rw [tsForRange_succ _ _ k (by omega), ih (by omega), bind_ok,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      have hm1 : 64 * k ≤ MAX_SAFE_INT := by omega
      have hslice_hi : 64 * k + 64 ≤ p.length := by omega
      rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by omega) hm1, bind_ok, bind_ok,
          tsAdd_ok (by omega), bind_ok]
      have hsl : tsBytesSlice p (64 * k) (64 * k + 64) = .ok (SHA256.blockAt p k) := by
        unfold tsBytesSlice SHA256.blockAt
        simp only [show 64 * k ≤ 64 * k + 64 ∧ 64 * k + 64 ≤ p.length ∧ 64 * k + 64 ≤ MAX_SAFE_INT by omega, and_self, ↓reduceIte,
          show 64 * k + 64 - 64 * k = 64 by omega]
      rw [hsl, bind_ok]
      have hblen : (SHA256.blockAt p k).length = 64 := by unfold SHA256.blockAt; simp; omega
      rw [sha256Compress_correct _ _ (hfold_len k) hblen, bind_ok]; rfl
  rw [hloop (p.length / 64) (Nat.le_refl _), bind_ok]
  let finalSt := (List.range (p.length / 64)).foldl (fun st k => SHA256.compress st (SHA256.blockAt p k)) SHA256.H0
  have hf_len : finalSt.length = 8 := hfold_len _
  have hchunks : tsMapRange 8 (fun i => do
      let __el9 ← tsArrGet (finalSt.map w32Hi) i; let h := __el9
      let __el10 ← tsArrGet (finalSt.map w32Lo) i; let l := __el10
      let __t11 ← tsUshr32 h 8; let __t12 ← tsBitAnd32 __t11 255
      let __t13 ← tsBitAnd32 h 255
      let __t14 ← tsUshr32 l 8; let __t15 ← tsBitAnd32 __t14 255
      let __t16 ← tsBitAnd32 l 255
      tsBytesFromNums [__t12, __t13, __t15, __t16]) =
      .ok (finalSt.map fun w => Spec.toByte w.toNat 4) := by
    rw [tsMapRange_eq_map _ (fun i => Spec.toByte (finalSt[i]!).toNat 4) 8 (by unfold MAX_SAFE_INT; omega)]
    · congr 1
      apply List.ext_getElem (by simp [hf_len])
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem!_pos finalSt i (by simp at hi1; omega)]
    · intro i hi
      have hh := w32Hi_lt finalSt[i]!; have hl := w32Lo_lt finalSt[i]!
      rw [tsArrGet_w32Hi finalSt i (by omega), bind_ok, tsArrGet_w32Lo finalSt i (by omega), bind_ok]
      dsimp only
      rw [tsUshr32_ok (lt16_u32 hh) (by omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 (nat_shr_lt16 hh)) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 hh) (by unfold U32_LIMIT; omega), bind_ok,
          tsUshr32_ok (lt16_u32 hl) (by omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 (nat_shr_lt16 hl)) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 hl) (by unfold U32_LIMIT; omega), bind_ok]
      have hall : ([((w32Hi finalSt[i]!) >>> 8) &&& 255, (w32Hi finalSt[i]!) &&& 255,
                    ((w32Lo finalSt[i]!) >>> 8) &&& 255, (w32Lo finalSt[i]!) &&& 255]).all (· < 256) = true := by
        simp [nat_and_ff_eq]; omega
      simp only [tsBytesFromNums, hall, ↓reduceIte, List.map_cons, List.map_nil]
      rw [w32_unpack_bytes]
  rw [hchunks, bind_ok]
  unfold tsBytesConcat; rfl

theorem padXor_eq (k : Spec.Bytes) (B : Nat) (c : BitVec 8) (hk : k.length ≤ B) :
    (List.range B).map (fun i => BitVec.ofNat 8 ((if i < k.length then (k[i]!).toNat else 0) ^^^ c.toNat)) =
    (k ++ List.replicate (B - k.length) 0#8).map (· ^^^ c) := by
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  by_cases hik : i < k.length
  · simp only [hik, ↓reduceIte, List.getElem_append_left hik, getElem!_pos k i hik]
    apply BitVec.eq_of_toNat_eq; simp
  · simp only [hik, ↓reduceIte, List.getElem_append_right (Nat.le_of_not_lt hik), List.getElem_replicate]
    apply BitVec.eq_of_toNat_eq; simp

private theorem spec_sha256_len (m : Spec.Bytes) : (Spec.sha256 m).length = 32 := by
  unfold Spec.sha256
  have hfl : ((List.range ((SHA256.pad m).length / 64)).foldl (fun st i => SHA256.compress st (SHA256.blockAt (SHA256.pad m) i)) SHA256.H0).length = 8 := by
    cases (SHA256.pad m).length / 64 with
    | zero => rfl
    | succ n => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact sha256_compress_len _ _
  rw [List.length_flatMap]; simp [Spec.toByte, List.map_const', hfl]

theorem hmacSha256Core_correct (key msg : Spec.Bytes) (hk : key.length ≤ 2 ^ 48) (hm : msg.length ≤ 2 ^ 48) :
    hmacSha256Core key msg = .ok (Spec.hmacSha256 key msg) := by
  unfold hmacSha256Core Spec.hmacSha256
  have hkl : key.length ≤ MAX_SAFE_INT := by unfold MAX_SAFE_INT; omega
  rw [tsBytesLen_ok hkl, bind_ok]
  have hbody : ∀ k : Spec.Bytes, k.length ≤ 64 →
      (do
        let ipadNums ← tsMapRange 64 (fun i => do
          let __len3 ← tsBytesLen k
          let __ite5 ← if (i < __len3) then (do let __el4 ← tsBytesGet k i; pure __el4) else (pure 0)
          let b : Nat := __ite5; let __t6 ← tsBitXor32 b 54; pure __t6)
        let __r7 ← tsBytesFromNums ipadNums; let __r8 ← tsBytesConcat [__r7, msg]
        let __r9 ← sha256Core __r8; let inner : Spec.Bytes := __r9
        let opadNums ← tsMapRange 64 (fun i => do
          let __len10 ← tsBytesLen k
          let __ite12 ← if (i < __len10) then (do let __el11 ← tsBytesGet k i; pure __el11) else (pure 0)
          let b : Nat := __ite12; let __t13 ← tsBitXor32 b 92; pure __t13)
        let __r14 ← tsBytesFromNums opadNums; let __r15 ← tsBytesConcat [__r14, inner]
        let __r16 ← sha256Core __r15; pure __r16) =
      .ok (Spec.sha256 ((k ++ List.replicate (64 - k.length) 0#8).map (· ^^^ 0x5c#8) ++
            Spec.sha256 ((k ++ List.replicate (64 - k.length) 0#8).map (· ^^^ 0x36#8) ++ msg))) := by
    intro k hk64
    have hmap : ∀ c : Nat, c < 256 →
        tsMapRange 64 (fun i => do
          let __len ← tsBytesLen k
          let __ite ← if (i < __len) then (do let __el ← tsBytesGet k i; pure __el) else (pure 0)
          let b : Nat := __ite; let __t ← tsBitXor32 b c; pure __t) =
        .ok ((List.range 64).map (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c)) := by
      intro c hc
      rw [tsMapRange_eq_map _ (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c) 64 (by unfold MAX_SAFE_INT; omega)]
      intro i hi
      rw [tsBytesLen_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
      by_cases hik : i < k.length
      · simp only [hik, ↓reduceIte, tsBytesGet_ok hik, bind_ok, getElem!_pos k i hik]
        exact tsBitXor32_ok (by have := (k[i]'hik).isLt; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega)
      · simp only [hik, ↓reduceIte, pure_eq_ok, bind_ok]
        exact tsBitXor32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega)
    have hfrom : ∀ (c : BitVec 8),
        tsBytesFromNums ((List.range 64).map (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c.toNat)) =
        .ok ((k ++ List.replicate (64 - k.length) 0#8).map (· ^^^ c)) := by
      intro c
      have hall : ((List.range 64).map (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c.toNat)).all (· < 256) = true := by
        rw [List.all_eq_true]; intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩
        have hlt : (if i < k.length then (k[i]!).toNat else 0) < 256 := by split; exact (k[i]!).isLt; omega
        exact decide_eq_true (Nat.xor_lt_two_pow (n := 8) hlt c.isLt)
      simp only [tsBytesFromNums, hall, ↓reduceIte, List.map_map]
      congr 1; exact padXor_eq k 64 c hk64
    have hf54 : tsBytesFromNums ((List.range 64).map (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ 54)) = .ok ((k ++ List.replicate (64 - k.length) 0#8).map (· ^^^ 0x36#8)) := hfrom 0x36#8
    have hf92 : tsBytesFromNums ((List.range 64).map (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ 92)) = .ok ((k ++ List.replicate (64 - k.length) 0#8).map (· ^^^ 0x5c#8)) := hfrom 0x5c#8
    rw [hmap 54 (by decide), bind_ok, hf54, bind_ok]
    simp only [tsBytesConcat, List.flatten, List.append_eq, List.append_nil, bind_ok]
    have hlen1 : ((k ++ List.replicate (64 - k.length) 0#8).map (· ^^^ 0x36#8) ++ msg).length ≤ 2 ^ 49 := by simp; omega
    rw [sha256Core_correct _ hlen1, bind_ok]
    rw [hmap 92 (by decide), bind_ok, hf92, bind_ok]
    have hinner_len := spec_sha256_len ((k ++ List.replicate (64 - k.length) 0#8).map (· ^^^ 0x36#8) ++ msg)
    have hlen2 : ((k ++ List.replicate (64 - k.length) 0#8).map (· ^^^ 0x5c#8) ++ Spec.sha256 ((k ++ List.replicate (64 - k.length) 0#8).map (· ^^^ 0x36#8) ++ msg)).length ≤ 2 ^ 49 := by
      rw [List.length_append, hinner_len]; simp; omega
    exact sha256Core_correct _ hlen2
  by_cases hgt : key.length > 64
  · simp only [hgt, ↓reduceIte, sha256Core_correct key (by omega), bind_ok]
    have hkl2 : (Spec.sha256 key).length ≤ 64 := by rw [spec_sha256_len]; omega
    exact hbody (Spec.sha256 key) hkl2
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
        let __t ← tsBitXor32 __el __el2; let __t2 ← tsBitOr32 diff __t; pure __t2) =
      .ok ((List.range b.length).foldl (fun diff i => diff ||| ((a[i]!).toNat ^^^ (b[i]!).toNat)) 0) := by
      have hlt_fold : ∀ k ≤ b.length,
          (List.range k).foldl (fun diff i => diff ||| ((a[i]!).toNat ^^^ (b[i]!).toNat)) 0 < 256 := by
        intro k hk; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hprev := ih (by omega)
          have hx : (a[k]!).toNat ^^^ (b[k]!).toNat < 256 := Nat.xor_lt_two_pow (n := 8) (a[k]!).isLt (b[k]!).isLt
          exact Nat.or_lt_two_pow (n := 8) hprev hx
      apply tsForRange_eq_foldl _ _ b.length 0 hb
      intro i diff hi hdiff
      have hia : i < a.length := by omega
      have ha_lt := (a[i]'hia).isLt; have hb_lt := (b[i]'hi).isLt
      have hd_lt : diff < 256 := hdiff ▸ hlt_fold i (by omega)
      have hxor_lt : (a[i]'hia).toNat ^^^ (b[i]'hi).toNat < 256 := Nat.xor_lt_two_pow (n := 8) ha_lt hb_lt
      rw [tsBytesGet_ok hia, bind_ok, tsBytesGet_ok hi, bind_ok,
          tsBitXor32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitOr32_ok (by unfold I32_POS_LIMIT; omega) (by unfold I32_POS_LIMIT; omega),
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

