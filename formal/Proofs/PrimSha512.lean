import Spec.Sha512
import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Primitives
import Proofs.PrimSha256
import Proofs.Limb16

/-!
# Verification of 16-Bit Limb Pure-TS SHA-512 and HMAC-SHA-512

Proves `Generated.Primitives.{sha512Core, hmacSha512Core}` equal
`Spec.{sha512, hmacSha512}` with zero `sorry` and only standard Lean axioms.
-/

set_option maxRecDepth 4096

namespace Proofs.PrimSha512

open CoreTS hiding tsAdd_ok tsSub_ok tsMul_ok tsDivFloor_ok tsMod_ok tsUshr32_ok tsShl32_ok tsBitAnd32_ok tsBitXor32_ok tsBytesLen_ok tsBytesGet_ok tsArrGet_ok tsBigOfNum_ok tsNumOfBig_ok
open Spec Generated.Primitives Proofs.PrimSha256 Proofs.Limb16

/-! ## Continuation-based monadic 16-bit limb combinators -/

private theorem ts_rotr3_bind {α} {a1 b1 a2 b2 a3 b3 r1 m1 s1 r2 m2 s2 r3 m3 s3 : Nat}
    {k : Nat → TSM α}
    (ha1 : a1 < 65536) (hb1 : b1 < 65536) (ha2 : a2 < 65536) (hb2 : b2 < 65536)
    (ha3 : a3 < 65536) (hb3 : b3 < 65536)
    (h1 : r1 < 16 ∧ r1 + s1 = 16 ∧ m1 = 2 ^ r1 - 1)
    (h2 : r2 < 16 ∧ r2 + s2 = 16 ∧ m2 = 2 ^ r2 - 1)
    (h3 : r3 < 16 ∧ r3 + s3 = 16 ∧ m3 = 2 ^ r3 - 1) :
    (do let t1 ← tsUshr32 a1 r1; let t2 ← tsBitAnd32 b1 m1; let t3 ← tsShl32 t2 s1; let t4 ← tsBitOr32 t1 t3
        let t5 ← tsUshr32 a2 r2; let t6 ← tsBitAnd32 b2 m2; let t7 ← tsShl32 t6 s2; let t8 ← tsBitOr32 t5 t7
        let t9 ← tsBitXor32 t4 t8
        let t10 ← tsUshr32 a3 r3; let t11 ← tsBitAnd32 b3 m3; let t12 ← tsShl32 t11 s3; let t13 ← tsBitOr32 t10 t12
        let t14 ← tsBitXor32 t9 t13
        k t14) =
      k ((((a1 >>> r1) ||| ((b1 &&& (2 ^ r1 - 1)) <<< s1)) ^^^
          ((a2 >>> r2) ||| ((b2 &&& (2 ^ r2 - 1)) <<< s2))) ^^^
          ((a3 >>> r3) ||| ((b3 &&& (2 ^ r3 - 1)) <<< s3))) := by
  rcases h1 with ⟨hr1, hs1, rfl⟩; rcases h2 with ⟨hr2, hs2, rfl⟩; rcases h3 with ⟨hr3, hs3, rfl⟩
  have hm1 : (b1 &&& (2 ^ r1 - 1)) <<< s1 < 65536 := by
    have : 16 - s1 = r1 := by omega
    rw [← this]; exact nat_masked_shl_lt16 (by omega)
  have hm2 : (b2 &&& (2 ^ r2 - 1)) <<< s2 < 65536 := by
    have : 16 - s2 = r2 := by omega
    rw [← this]; exact nat_masked_shl_lt16 (by omega)
  have hm3 : (b3 &&& (2 ^ r3 - 1)) <<< s3 < 65536 := by
    have : 16 - s3 = r3 := by omega
    rw [← this]; exact nat_masked_shl_lt16 (by omega)
  have ho1 : (a1 >>> r1) ||| ((b1 &&& (2 ^ r1 - 1)) <<< s1) < 65536 := nat_or_lt16 (nat_shr_lt16 ha1) hm1
  have ho2 : (a2 >>> r2) ||| ((b2 &&& (2 ^ r2 - 1)) <<< s2) < 65536 := nat_or_lt16 (nat_shr_lt16 ha2) hm2
  have ho3 : (a3 >>> r3) ||| ((b3 &&& (2 ^ r3 - 1)) <<< s3) < 65536 := nat_or_lt16 (nat_shr_lt16 ha3) hm3
  rw [tsUshr32_ok (lt16_u32 ha1) (by omega), bind_ok,
      tsBitAnd_mask_ok _ r1 hb1 (by omega), bind_ok, tsShl_mask_ok _ r1 s1 hs1, bind_ok,
      tsBitOr32_ok (lt16_i32 (nat_shr_lt16 ha1)) (lt16_i32 hm1), bind_ok,
      tsUshr32_ok (lt16_u32 ha2) (by omega), bind_ok,
      tsBitAnd_mask_ok _ r2 hb2 (by omega), bind_ok, tsShl_mask_ok _ r2 s2 hs2, bind_ok,
      tsBitOr32_ok (lt16_i32 (nat_shr_lt16 ha2)) (lt16_i32 hm2), bind_ok,
      tsBitXor32_ok (lt16_u32 ho1) (lt16_u32 ho2), bind_ok,
      tsUshr32_ok (lt16_u32 ha3) (by omega), bind_ok,
      tsBitAnd_mask_ok _ r3 hb3 (by omega), bind_ok, tsShl_mask_ok _ r3 s3 hs3, bind_ok,
      tsBitOr32_ok (lt16_i32 (nat_shr_lt16 ha3)) (lt16_i32 hm3), bind_ok,
      tsBitXor32_ok (lt16_u32 (nat_xor_lt16 ho1 ho2)) (lt16_u32 ho3), bind_ok]

private theorem ts_rotr2_shr_bind {α} {a1 b1 a2 b2 a3 r1 m1 s1 r2 m2 s2 r3 : Nat}
    {k : Nat → TSM α}
    (ha1 : a1 < 65536) (hb1 : b1 < 65536) (ha2 : a2 < 65536) (hb2 : b2 < 65536) (ha3 : a3 < 65536)
    (h1 : r1 < 16 ∧ r1 + s1 = 16 ∧ m1 = 2 ^ r1 - 1)
    (h2 : r2 < 16 ∧ r2 + s2 = 16 ∧ m2 = 2 ^ r2 - 1)
    (hr3 : r3 < 16) :
    (do let t1 ← tsUshr32 a1 r1; let t2 ← tsBitAnd32 b1 m1; let t3 ← tsShl32 t2 s1; let t4 ← tsBitOr32 t1 t3
        let t5 ← tsUshr32 a2 r2; let t6 ← tsBitAnd32 b2 m2; let t7 ← tsShl32 t6 s2; let t8 ← tsBitOr32 t5 t7
        let t9 ← tsBitXor32 t4 t8
        let t10 ← tsUshr32 a3 r3
        let t11 ← tsBitXor32 t9 t10
        k t11) =
      k ((((a1 >>> r1) ||| ((b1 &&& (2 ^ r1 - 1)) <<< s1)) ^^^
          ((a2 >>> r2) ||| ((b2 &&& (2 ^ r2 - 1)) <<< s2))) ^^^
          (a3 >>> r3)) := by
  rcases h1 with ⟨hr1, hs1, rfl⟩; rcases h2 with ⟨hr2, hs2, rfl⟩
  have hm1 : (b1 &&& (2 ^ r1 - 1)) <<< s1 < 65536 := by
    have : 16 - s1 = r1 := by omega
    rw [← this]; exact nat_masked_shl_lt16 (by omega)
  have hm2 : (b2 &&& (2 ^ r2 - 1)) <<< s2 < 65536 := by
    have : 16 - s2 = r2 := by omega
    rw [← this]; exact nat_masked_shl_lt16 (by omega)
  have ho1 : (a1 >>> r1) ||| ((b1 &&& (2 ^ r1 - 1)) <<< s1) < 65536 := nat_or_lt16 (nat_shr_lt16 ha1) hm1
  have ho2 : (a2 >>> r2) ||| ((b2 &&& (2 ^ r2 - 1)) <<< s2) < 65536 := nat_or_lt16 (nat_shr_lt16 ha2) hm2
  rw [tsUshr32_ok (lt16_u32 ha1) (by omega), bind_ok,
      tsBitAnd_mask_ok _ r1 hb1 (by omega), bind_ok, tsShl_mask_ok _ r1 s1 hs1, bind_ok,
      tsBitOr32_ok (lt16_i32 (nat_shr_lt16 ha1)) (lt16_i32 hm1), bind_ok,
      tsUshr32_ok (lt16_u32 ha2) (by omega), bind_ok,
      tsBitAnd_mask_ok _ r2 hb2 (by omega), bind_ok, tsShl_mask_ok _ r2 s2 hs2, bind_ok,
      tsBitOr32_ok (lt16_i32 (nat_shr_lt16 ha2)) (lt16_i32 hm2), bind_ok,
      tsBitXor32_ok (lt16_u32 ho1) (lt16_u32 ho2), bind_ok,
      tsUshr32_ok (lt16_u32 ha3) (by omega), bind_ok,
      tsBitXor32_ok (lt16_u32 (nat_xor_lt16 ho1 ho2)) (lt16_u32 (nat_shr_lt16 ha3)), bind_ok]

private theorem ts_ch_bind {α} {e f g : Nat} {k : Nat → TSM α}
    (he : e < 65536) (hf : f < 65536) (hg : g < 65536) :
    (do let t1 ← tsBitAnd32 e f; let t2 ← tsBitXor32 e 65535; let t3 ← tsBitAnd32 t2 g
        let t4 ← tsBitXor32 t1 t3; k t4) =
      k ((e &&& f) ^^^ ((e ^^^ 65535) &&& g)) := by
  rw [tsBitAnd32_ok (lt16_u32 he) (lt16_u32 hf), bind_ok,
      tsBitXor32_ok (lt16_u32 he) (by unfold U32_LIMIT; omega), bind_ok,
      tsBitAnd32_ok (lt16_u32 (nat_xor_ffff_lt he)) (lt16_u32 hg), bind_ok,
      tsBitXor32_ok (lt16_u32 (nat_and_lt16 he)) (lt16_u32 (nat_and_lt16 (nat_xor_ffff_lt he))), bind_ok]

private theorem ts_maj_bind {α} {a b c : Nat} {k : Nat → TSM α}
    (ha : a < 65536) (hb : b < 65536) (hc : c < 65536) :
    (do let t1 ← tsBitAnd32 a b; let t2 ← tsBitAnd32 a c; let t3 ← tsBitXor32 t1 t2
        let t4 ← tsBitAnd32 b c; let t5 ← tsBitXor32 t3 t4; k t5) =
      k (((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c)) := by
  rw [tsBitAnd32_ok (lt16_u32 ha) (lt16_u32 hb), bind_ok,
      tsBitAnd32_ok (lt16_u32 ha) (lt16_u32 hc), bind_ok,
      tsBitXor32_ok (lt16_u32 (nat_and_lt16 ha)) (lt16_u32 (nat_and_lt16 ha)), bind_ok,
      tsBitAnd32_ok (lt16_u32 hb) (lt16_u32 hc), bind_ok,
      tsBitXor32_ok (lt16_u32 (nat_xor_lt16 (nat_and_lt16 ha) (nat_and_lt16 ha))) (lt16_u32 (nat_and_lt16 hb)), bind_ok]

/-! ## SHA-512 sigma limb identities -/

private theorem sha512_s0_l3 (x : BitVec 64) :
    (((w64L3 x >>> 1) ||| ((w64L0 x &&& (2 ^ 1 - 1)) <<< 15)) ^^^
     ((w64L3 x >>> 8) ||| ((w64L0 x &&& (2 ^ 8 - 1)) <<< 8))) ^^^
     (w64L3 x >>> 7) = w64L3 (SHA512.ssig0 x) := by
  unfold SHA512.ssig0
  have h1 := w64_rotr_limb x 0 1 3 (by decide) (by decide) (by decide) (by decide)
  have h2 := w64_rotr_limb x 0 8 3 (by decide) (by decide) (by decide) (by decide)
  have h3 := w64_shr_limb3 x 7 (by decide)
  rw [h1, h2, h3, w64_xor_limb, w64_xor_limb]

private theorem sha512_s0_lo (x : BitVec 64) (k : Nat) (hk : k < 3) :
    (((w64L x k >>> 1) ||| ((w64L x (k + 1) &&& (2 ^ 1 - 1)) <<< 15)) ^^^
     ((w64L x k >>> 8) ||| ((w64L x (k + 1) &&& (2 ^ 8 - 1)) <<< 8))) ^^^
     ((w64L x k >>> 7) ||| ((w64L x (k + 1) &&& (2 ^ 7 - 1)) <<< 9)) = w64L (SHA512.ssig0 x) k := by
  unfold SHA512.ssig0
  have h1 := w64_rotr_limb x 0 1 k (by decide) (by decide) (by decide) (by omega)
  have h2 := w64_rotr_limb x 0 8 k (by decide) (by decide) (by decide) (by omega)
  have h3 := w64_shr_limb_lo x 7 k (by decide) (by decide) hk
  simp only [Nat.add_zero, show k % 4 = k by omega, show (k + 1) % 4 = k + 1 by omega] at h1 h2
  rw [h1, h2, h3, w64_xor_limb, w64_xor_limb]

private theorem sha512_s1_l3 (y : BitVec 64) :
    (((w64L0 y >>> 3) ||| ((w64L1 y &&& (2 ^ 3 - 1)) <<< 13)) ^^^
     ((w64L2 y >>> 13) ||| ((w64L3 y &&& (2 ^ 13 - 1)) <<< 3))) ^^^
     (w64L3 y >>> 6) = w64L3 (SHA512.ssig1 y) := by
  unfold SHA512.ssig1
  have h1 := w64_rotr_limb y 1 3 3 (by decide) (by decide) (by decide) (by decide)
  have h2 := w64_rotr_limb y 3 13 3 (by decide) (by decide) (by decide) (by decide)
  have h3 := w64_shr_limb3 y 6 (by decide)
  rw [h1, h2, h3, w64_xor_limb, w64_xor_limb]

private theorem sha512_s1_lo (y : BitVec 64) (k : Nat) (hk : k < 3) :
    (((w64L y ((k + 1) % 4) >>> 3) ||| ((w64L y ((k + 2) % 4) &&& (2 ^ 3 - 1)) <<< 13)) ^^^
     ((w64L y ((k + 3) % 4) >>> 13) ||| ((w64L y k &&& (2 ^ 13 - 1)) <<< 3))) ^^^
     ((w64L y k >>> 6) ||| ((w64L y (k + 1) &&& (2 ^ 6 - 1)) <<< 10)) = w64L (SHA512.ssig1 y) k := by
  unfold SHA512.ssig1
  have h1 := w64_rotr_limb y 1 3 k (by decide) (by decide) (by decide) (by omega)
  have h2 := w64_rotr_limb y 3 13 k (by decide) (by decide) (by decide) (by omega)
  have h3 := w64_shr_limb_lo y 6 k (by decide) (by decide) hk
  simp only [show (k + 3 + 1) % 4 = k by omega] at h2
  rw [h1, h2, h3, w64_xor_limb, w64_xor_limb]

private theorem sha512_S1_limb (e : BitVec 64) (k : Nat) (hk : k < 4) :
    (((w64L e k >>> 14) ||| ((w64L e ((k + 1) % 4) &&& (2 ^ 14 - 1)) <<< 2)) ^^^
     ((w64L e ((k + 1) % 4) >>> 2) ||| ((w64L e ((k + 2) % 4) &&& (2 ^ 2 - 1)) <<< 14))) ^^^
     ((w64L e ((k + 2) % 4) >>> 9) ||| ((w64L e ((k + 3) % 4) &&& (2 ^ 9 - 1)) <<< 7)) =
      w64L (SHA512.bsig1 e) k := by
  unfold SHA512.bsig1
  have h1 := w64_rotr_limb e 0 14 k (by decide) (by decide) (by decide) hk
  have h2 := w64_rotr_limb e 1 2 k (by decide) (by decide) (by decide) hk
  have h3 := w64_rotr_limb e 2 9 k (by decide) (by decide) (by decide) hk
  simp only [Nat.add_zero, show k % 4 = k by omega] at h1
  rw [h1, h2, h3, w64_xor_limb, w64_xor_limb]

private theorem sha512_S0_limb (a : BitVec 64) (k : Nat) (hk : k < 4) :
    (((w64L a ((k + 1) % 4) >>> 12) ||| ((w64L a ((k + 2) % 4) &&& (2 ^ 12 - 1)) <<< 4)) ^^^
     ((w64L a ((k + 2) % 4) >>> 2) ||| ((w64L a ((k + 3) % 4) &&& (2 ^ 2 - 1)) <<< 14))) ^^^
     ((w64L a ((k + 2) % 4) >>> 7) ||| ((w64L a ((k + 3) % 4) &&& (2 ^ 7 - 1)) <<< 9)) =
      w64L (SHA512.bsig0 a) k := by
  unfold SHA512.bsig0
  have h1 := w64_rotr_limb a 1 12 k (by decide) (by decide) (by decide) hk
  have h2 := w64_rotr_limb a 2 2 k (by decide) (by decide) (by decide) hk
  have h3 := w64_rotr_limb a 2 7 k (by decide) (by decide) (by decide) hk
  rw [h1, h2, h3, w64_xor_limb, w64_xor_limb]

/-! ## Constants & helpers -/

private theorem K512_3_eq : K512_3 = SHA512.K.map w64L3 := rfl
private theorem K512_2_eq : K512_2 = SHA512.K.map w64L2 := rfl
private theorem K512_1_eq : K512_1 = SHA512.K.map w64L1 := rfl
private theorem K512_0_eq : K512_0 = SHA512.K.map w64L0 := rfl
private theorem H512_3_eq : H512_3 = SHA512.H0.map w64L3 := rfl
private theorem H512_2_eq : H512_2 = SHA512.H0.map w64L2 := rfl
private theorem H512_1_eq : H512_1 = SHA512.H0.map w64L1 := rfl
private theorem H512_0_eq : H512_0 = SHA512.H0.map w64L0 := rfl

private theorem tsArrGet_w64L (w : List SHA512.Word) (k i : Nat) (hi : i < w.length) :
    tsArrGet (w.map (fun x => w64L x k)) i = .ok (w64L (w[i]!) k) := by
  rw [tsArrGet_ok (by simp [hi]), List.getElem_map, getElem!_pos w i hi]

private theorem scheduleStep512_len (w : List SHA512.Word) : (SHA512.scheduleStep w).length = w.length + 1 := by
  unfold SHA512.scheduleStep; simp

private theorem schedule512_prefix_len (init : List SHA512.Word) (hinit : init.length = 16) (k : Nat) :
    ((List.range k).foldl (fun acc _ => SHA512.scheduleStep acc) init).length = 16 + k := by
  induction k with
  | zero => simp [hinit]
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, scheduleStep512_len, ih]; omega

theorem sha512Pad_correct (msg : Spec.Bytes) (hmsg : msg.length ≤ 2 ^ 49) :
    sha512Pad msg = .ok (SHA512.pad msg) := by
  unfold sha512Pad SHA512.pad
  have hl : msg.length ≤ MAX_SAFE_INT := by unfold MAX_SAFE_INT; omega
  have hm : msg.length % 128 < 128 := Nat.mod_lt _ (by decide)
  rw [tsBytesLen_ok hl, bind_ok,
      tsMod_ok hl (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
      tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
      tsMod_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok]
  dsimp only
  rw [bind_ok, tsBigOfNum_ok hl, bind_ok,
      show tsBigShl msg.length 3 = .ok (msg.length <<< 3) from rfl, bind_ok]
  have h128 : tsBytesFromNums [128] = .ok [0x80#8] := rfl
  rw [h128, bind_ok]
  have hzero : tsZeroBytes ((239 - msg.length % 128) % 128) = .ok (List.replicate ((239 - msg.length % 128) % 128) 0#8) := by
    unfold tsZeroBytes
    simp only [show (239 - msg.length % 128) % 128 ≤ MAX_SAFE_INT by
      have := Nat.mod_lt (239 - msg.length % 128) (show 0 < 128 by decide); unfold MAX_SAFE_INT; omega, ↓reduceIte]
  rw [hzero, bind_ok, primToByteBig_correct _ 16 (by unfold MAX_SAFE_INT; omega), bind_ok]
  simp only [tsBytesConcat, List.flatten, List.append_eq, List.append_nil, List.append_assoc]
  have hsh : msg.length <<< 3 = 8 * msg.length := by rw [Nat.shiftLeft_eq]; omega
  rw [hsh]

theorem sha512Compress_correct (st : List SHA512.Word) (block : Spec.Bytes)
    (hst : st.length = 8) (hb : block.length = 128) :
    sha512Compress (st.map w64L3) (st.map w64L2) (st.map w64L1) (st.map w64L0) block =
      .ok { l3 := (SHA512.compress st block).map w64L3,
            l2 := (SHA512.compress st block).map w64L2,
            l1 := (SHA512.compress st block).map w64L1,
            l0 := (SHA512.compress st block).map w64L0 } := by
  unfold sha512Compress SHA512.compress
  dsimp only
  -- 1. First 16 words from block
  let step16 : List Nat × List Nat × List Nat × List Nat → Nat → TSM (List Nat × List Nat × List Nat × List Nat) :=
    fun (w3, w2, w1, w0) i => do
      let __t1 ← tsMul 8 i; let j := __t1
      let __el2 ← tsBytesGet block j; let __t3 ← tsShl32 __el2 8
      let __t4 ← tsAdd j 1; let __el5 ← tsBytesGet block __t4; let __t6 ← tsBitOr32 __t3 __el5; let w3 := w3 ++ [__t6]
      let __t7 ← tsAdd j 2; let __el8 ← tsBytesGet block __t7; let __t9 ← tsShl32 __el8 8
      let __t10 ← tsAdd j 3; let __el11 ← tsBytesGet block __t10; let __t12 ← tsBitOr32 __t9 __el11; let w2 := w2 ++ [__t12]
      let __t13 ← tsAdd j 4; let __el14 ← tsBytesGet block __t13; let __t15 ← tsShl32 __el14 8
      let __t16 ← tsAdd j 5; let __el17 ← tsBytesGet block __t16; let __t18 ← tsBitOr32 __t15 __el17; let w1 := w1 ++ [__t18]
      let __t19 ← tsAdd j 6; let __el20 ← tsBytesGet block __t19; let __t21 ← tsShl32 __el20 8
      let __t22 ← tsAdd j 7; let __el23 ← tsBytesGet block __t22; let __t24 ← tsBitOr32 __t21 __el23; let w0 := w0 ++ [__t24]
      pure (w3, w2, w1, w0)
  have hbw : tsForRange 16 ([], [], [], []) step16 =
      .ok ((SHA512.blockWords block).map w64L3, (SHA512.blockWords block).map w64L2,
           (SHA512.blockWords block).map w64L1, (SHA512.blockWords block).map w64L0) := by
    have hinv : ∀ k ≤ 16,
        tsForRange k ([], [], [], []) step16 =
        .ok (((List.range k).map fun i => SHA512.word block (8 * i)).map w64L3,
             ((List.range k).map fun i => SHA512.word block (8 * i)).map w64L2,
             ((List.range k).map fun i => SHA512.word block (8 * i)).map w64L1,
             ((List.range k).map fun i => SHA512.word block (8 * i)).map w64L0) := by
      intro k hk; induction k with
      | zero => simp [tsForRange, tsForRangeGo]
      | succ k ih =>
        rw [tsForRange_succ _ _ k (by unfold MAX_SAFE_INT; omega), ih (by omega), bind_ok]
        dsimp only [step16]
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
        rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsBytesGet_ok h0, bind_ok, tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h1, bind_ok,
            tsBitOr32_ok (by rw [Nat.shiftLeft_eq]; unfold I32_POS_LIMIT; omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h2, bind_ok,
            tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h3, bind_ok,
            tsBitOr32_ok (by rw [Nat.shiftLeft_eq]; unfold I32_POS_LIMIT; omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h4, bind_ok,
            tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h5, bind_ok,
            tsBitOr32_ok (by rw [Nat.shiftLeft_eq]; unfold I32_POS_LIMIT; omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h6, bind_ok,
            tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok h7, bind_ok,
            tsBitOr32_ok (by rw [Nat.shiftLeft_eq]; unfold I32_POS_LIMIT; omega) (by unfold I32_POS_LIMIT; omega), bind_ok]
        have hbe := w64_bytes_be (block[8 * k]'h0) (block[8 * k + 1]'h1) (block[8 * k + 2]'h2) (block[8 * k + 3]'h3)
                                 (block[8 * k + 4]'h4) (block[8 * k + 5]'h5) (block[8 * k + 6]'h6) (block[8 * k + 7]'h7)
        simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, SHA512.word,
          getElem!_pos block (8 * k) h0, getElem!_pos block (8 * k + 1) h1, getElem!_pos block (8 * k + 2) h2, getElem!_pos block (8 * k + 3) h3,
          getElem!_pos block (8 * k + 4) h4, getElem!_pos block (8 * k + 5) h5, getElem!_pos block (8 * k + 6) h6, getElem!_pos block (8 * k + 7) h7]
        rw [hbe.1, hbe.2.1, hbe.2.2.1, hbe.2.2.2]; rfl
    exact hinv 16 (Nat.le_refl 16)
  rw [hbw, bind_ok]
  -- 2. Extend schedule 64 steps
  let stepSched : List Nat × List Nat × List Nat × List Nat → Nat → TSM (List Nat × List Nat × List Nat × List Nat) :=
    fun (w0, w1, w2, w3) t => do
      let __t25 ← tsAdd t 16; let idx := __t25
      let __t26 ← tsSub idx 15; let __el27 ← tsArrGet w3 __t26; let x3 := __el27
      let __t28 ← tsSub idx 15; let __el29 ← tsArrGet w2 __t28; let x2 := __el29
      let __t30 ← tsSub idx 15; let __el31 ← tsArrGet w1 __t30; let x1 := __el31
      let __t32 ← tsSub idx 15; let __el33 ← tsArrGet w0 __t32; let x0 := __el33
      let __t34 ← tsUshr32 x3 1; let __t35 ← tsBitAnd32 x0 1; let __t36 ← tsShl32 __t35 15; let __t37 ← tsBitOr32 __t34 __t36
      let __t38 ← tsUshr32 x3 8; let __t39 ← tsBitAnd32 x0 255; let __t40 ← tsShl32 __t39 8; let __t41 ← tsBitOr32 __t38 __t40
      let __t42 ← tsBitXor32 __t37 __t41; let __t43 ← tsUshr32 x3 7; let __t44 ← tsBitXor32 __t42 __t43; let s03 := __t44
      let __t45 ← tsUshr32 x2 1; let __t46 ← tsBitAnd32 x3 1; let __t47 ← tsShl32 __t46 15; let __t48 ← tsBitOr32 __t45 __t47
      let __t49 ← tsUshr32 x2 8; let __t50 ← tsBitAnd32 x3 255; let __t51 ← tsShl32 __t50 8; let __t52 ← tsBitOr32 __t49 __t51
      let __t53 ← tsBitXor32 __t48 __t52; let __t54 ← tsUshr32 x2 7; let __t55 ← tsBitAnd32 x3 127; let __t56 ← tsShl32 __t55 9
      let __t57 ← tsBitOr32 __t54 __t56; let __t58 ← tsBitXor32 __t53 __t57; let s02 := __t58
      let __t59 ← tsUshr32 x1 1; let __t60 ← tsBitAnd32 x2 1; let __t61 ← tsShl32 __t60 15; let __t62 ← tsBitOr32 __t59 __t61
      let __t63 ← tsUshr32 x1 8; let __t64 ← tsBitAnd32 x2 255; let __t65 ← tsShl32 __t64 8; let __t66 ← tsBitOr32 __t63 __t65
      let __t67 ← tsBitXor32 __t62 __t66; let __t68 ← tsUshr32 x1 7; let __t69 ← tsBitAnd32 x2 127; let __t70 ← tsShl32 __t69 9
      let __t71 ← tsBitOr32 __t68 __t70; let __t72 ← tsBitXor32 __t67 __t71; let s01 := __t72
      let __t73 ← tsUshr32 x0 1; let __t74 ← tsBitAnd32 x1 1; let __t75 ← tsShl32 __t74 15; let __t76 ← tsBitOr32 __t73 __t75
      let __t77 ← tsUshr32 x0 8; let __t78 ← tsBitAnd32 x1 255; let __t79 ← tsShl32 __t78 8; let __t80 ← tsBitOr32 __t77 __t79
      let __t81 ← tsBitXor32 __t76 __t80; let __t82 ← tsUshr32 x0 7; let __t83 ← tsBitAnd32 x1 127; let __t84 ← tsShl32 __t83 9
      let __t85 ← tsBitOr32 __t82 __t84; let __t86 ← tsBitXor32 __t81 __t85; let s00 := __t86
      let __t87 ← tsSub idx 2; let __el88 ← tsArrGet w3 __t87; let y3 := __el88
      let __t89 ← tsSub idx 2; let __el90 ← tsArrGet w2 __t89; let y2 := __el90
      let __t91 ← tsSub idx 2; let __el92 ← tsArrGet w1 __t91; let y1 := __el92
      let __t93 ← tsSub idx 2; let __el94 ← tsArrGet w0 __t93; let y0 := __el94
      let __t95 ← tsUshr32 y0 3; let __t96 ← tsBitAnd32 y1 7; let __t97 ← tsShl32 __t96 13; let __t98 ← tsBitOr32 __t95 __t97
      let __t99 ← tsUshr32 y2 13; let __t100 ← tsBitAnd32 y3 8191; let __t101 ← tsShl32 __t100 3; let __t102 ← tsBitOr32 __t99 __t101
      let __t103 ← tsBitXor32 __t98 __t102; let __t104 ← tsUshr32 y3 6; let __t105 ← tsBitXor32 __t103 __t104; let s13 := __t105
      let __t106 ← tsUshr32 y3 3; let __t107 ← tsBitAnd32 y0 7; let __t108 ← tsShl32 __t107 13; let __t109 ← tsBitOr32 __t106 __t108
      let __t110 ← tsUshr32 y1 13; let __t111 ← tsBitAnd32 y2 8191; let __t112 ← tsShl32 __t111 3; let __t113 ← tsBitOr32 __t110 __t112
      let __t114 ← tsBitXor32 __t109 __t113; let __t115 ← tsUshr32 y2 6; let __t116 ← tsBitAnd32 y3 63; let __t117 ← tsShl32 __t116 10
      let __t118 ← tsBitOr32 __t115 __t117; let __t119 ← tsBitXor32 __t114 __t118; let s12 := __t119
      let __t120 ← tsUshr32 y2 3; let __t121 ← tsBitAnd32 y3 7; let __t122 ← tsShl32 __t121 13; let __t123 ← tsBitOr32 __t120 __t122
      let __t124 ← tsUshr32 y0 13; let __t125 ← tsBitAnd32 y1 8191; let __t126 ← tsShl32 __t125 3; let __t127 ← tsBitOr32 __t124 __t126
      let __t128 ← tsBitXor32 __t123 __t127; let __t129 ← tsUshr32 y1 6; let __t130 ← tsBitAnd32 y2 63; let __t131 ← tsShl32 __t130 10
      let __t132 ← tsBitOr32 __t129 __t131; let __t133 ← tsBitXor32 __t128 __t132; let s11 := __t133
      let __t134 ← tsUshr32 y1 3; let __t135 ← tsBitAnd32 y2 7; let __t136 ← tsShl32 __t135 13; let __t137 ← tsBitOr32 __t134 __t136
      let __t138 ← tsUshr32 y3 13; let __t139 ← tsBitAnd32 y0 8191; let __t140 ← tsShl32 __t139 3; let __t141 ← tsBitOr32 __t138 __t140
      let __t142 ← tsBitXor32 __t137 __t141; let __t143 ← tsUshr32 y0 6; let __t144 ← tsBitAnd32 y1 63; let __t145 ← tsShl32 __t144 10
      let __t146 ← tsBitOr32 __t143 __t145; let __t147 ← tsBitXor32 __t142 __t146; let s10 := __t147
      let __t148 ← tsSub idx 7; let __el149 ← tsArrGet w0 __t148; let __t150 ← tsAdd s10 __el149; let __t151 ← tsAdd __t150 s00
      let __t152 ← tsSub idx 16; let __el153 ← tsArrGet w0 __t152; let __t154 ← tsAdd __t151 __el153; let sum0 := __t154
      let __t155 ← tsSub idx 7; let __el156 ← tsArrGet w1 __t155; let __t157 ← tsAdd s11 __el156; let __t158 ← tsAdd __t157 s01
      let __t159 ← tsSub idx 16; let __el160 ← tsArrGet w1 __t159; let __t161 ← tsAdd __t158 __el160
      let __t162 ← tsUshr32 sum0 16; let __t163 ← tsAdd __t161 __t162; let sum1 := __t163
      let __t164 ← tsSub idx 7; let __el165 ← tsArrGet w2 __t164; let __t166 ← tsAdd s12 __el165; let __t167 ← tsAdd __t166 s02
      let __t168 ← tsSub idx 16; let __el169 ← tsArrGet w2 __t168; let __t170 ← tsAdd __t167 __el169
      let __t171 ← tsUshr32 sum1 16; let __t172 ← tsAdd __t170 __t171; let sum2 := __t172
      let __t173 ← tsSub idx 7; let __el174 ← tsArrGet w3 __t173; let __t175 ← tsAdd s13 __el174; let __t176 ← tsAdd __t175 s03
      let __t177 ← tsSub idx 16; let __el178 ← tsArrGet w3 __t177; let __t179 ← tsAdd __t176 __el178
      let __t180 ← tsUshr32 sum2 16; let __t181 ← tsAdd __t179 __t180; let sum3 := __t181
      let __t182 ← tsBitAnd32 sum0 65535; let w0 := w0 ++ [__t182]
      let __t183 ← tsBitAnd32 sum1 65535; let w1 := w1 ++ [__t183]
      let __t184 ← tsBitAnd32 sum2 65535; let w2 := w2 ++ [__t184]
      let __t185 ← tsBitAnd32 sum3 65535; let w3 := w3 ++ [__t185]
      pure (w0, w1, w2, w3)
  have hsched : tsForRange 64
      ((SHA512.blockWords block).map w64L0, (SHA512.blockWords block).map w64L1,
       (SHA512.blockWords block).map w64L2, (SHA512.blockWords block).map w64L3) stepSched =
      .ok ((SHA512.schedule block).map w64L0, (SHA512.schedule block).map w64L1,
           (SHA512.schedule block).map w64L2, (SHA512.schedule block).map w64L3) := by
    have hinv : ∀ k ≤ 64,
        tsForRange k
          ((SHA512.blockWords block).map w64L0, (SHA512.blockWords block).map w64L1,
           (SHA512.blockWords block).map w64L2, (SHA512.blockWords block).map w64L3) stepSched =
        .ok (((List.range k).foldl (fun acc _ => SHA512.scheduleStep acc) (SHA512.blockWords block)).map w64L0,
             ((List.range k).foldl (fun acc _ => SHA512.scheduleStep acc) (SHA512.blockWords block)).map w64L1,
             ((List.range k).foldl (fun acc _ => SHA512.scheduleStep acc) (SHA512.blockWords block)).map w64L2,
             ((List.range k).foldl (fun acc _ => SHA512.scheduleStep acc) (SHA512.blockWords block)).map w64L3) := by
      intro k hk; induction k with
      | zero => simp [tsForRange, tsForRangeGo]
      | succ k ih =>
        rw [tsForRange_succ _ _ k (by unfold MAX_SAFE_INT; omega), ih (by omega), bind_ok,
            List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        generalize hwk : (List.range k).foldl (fun acc _ => SHA512.scheduleStep acc) (SHA512.blockWords block) = wk
        have hlen : wk.length = 16 + k := by rw [← hwk]; exact schedule512_prefix_len _ (by simp [SHA512.blockWords]) k
        dsimp only [stepSched]
        rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok, tsArrGet_w64L wk 3 _ (by omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 2 _ (by omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 1 _ (by omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 0 _ (by omega), bind_ok]
        have hx3 := w64L_lt wk[k + 16 - 15]! 3; have hx2 := w64L_lt wk[k + 16 - 15]! 2
        have hx1 := w64L_lt wk[k + 16 - 15]! 1; have hx0 := w64L_lt wk[k + 16 - 15]! 0
        rw [ts_rotr2_shr_bind hx3 hx0 hx3 hx0 hx3 (by decide) (by decide) (by decide), sha512_s0_l3]
        rw [ts_rotr3_bind hx2 hx3 hx2 hx3 hx2 hx3 (by decide) (by decide) (by decide), sha512_s0_lo _ 2 (by decide)]
        rw [ts_rotr3_bind hx1 hx2 hx1 hx2 hx1 hx2 (by decide) (by decide) (by decide), sha512_s0_lo _ 1 (by decide)]
        rw [ts_rotr3_bind hx0 hx1 hx0 hx1 hx0 hx1 (by decide) (by decide) (by decide), sha512_s0_lo _ 0 (by decide)]
        rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok, tsArrGet_w64L wk 3 _ (by omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 2 _ (by omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 1 _ (by omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 0 _ (by omega), bind_ok]
        have hy3 := w64L_lt wk[k + 16 - 2]! 3; have hy2 := w64L_lt wk[k + 16 - 2]! 2
        have hy1 := w64L_lt wk[k + 16 - 2]! 1; have hy0 := w64L_lt wk[k + 16 - 2]! 0
        rw [ts_rotr2_shr_bind hy0 hy1 hy2 hy3 hy3 (by decide) (by decide) (by decide), sha512_s1_l3]
        rw [ts_rotr3_bind hy3 hy0 hy1 hy2 hy2 hy3 (by decide) (by decide) (by decide), sha512_s1_lo _ 2 (by decide)]
        rw [ts_rotr3_bind hy2 hy3 hy0 hy1 hy1 hy2 (by decide) (by decide) (by decide), sha512_s1_lo _ 1 (by decide)]
        rw [ts_rotr3_bind hy1 hy2 hy3 hy0 hy0 hy1 (by decide) (by decide) (by decide), sha512_s1_lo _ 0 (by decide)]
        -- 4-word 4-limb carry chain
        dsimp only [w64L3, w64L2, w64L1, w64L0]
        have hb_s10 := w64L_lt (SHA512.ssig1 wk[k + 16 - 2]!) 0; have hb_s11 := w64L_lt (SHA512.ssig1 wk[k + 16 - 2]!) 1
        have hb_s12 := w64L_lt (SHA512.ssig1 wk[k + 16 - 2]!) 2; have hb_s13 := w64L_lt (SHA512.ssig1 wk[k + 16 - 2]!) 3
        have hb_s00 := w64L_lt (SHA512.ssig0 wk[k + 16 - 15]!) 0; have hb_s01 := w64L_lt (SHA512.ssig0 wk[k + 16 - 15]!) 1
        have hb_s02 := w64L_lt (SHA512.ssig0 wk[k + 16 - 15]!) 2; have hb_s03 := w64L_lt (SHA512.ssig0 wk[k + 16 - 15]!) 3
        have hb_70 := w64L_lt wk[k + 16 - 7]! 0; have hb_71 := w64L_lt wk[k + 16 - 7]! 1
        have hb_72 := w64L_lt wk[k + 16 - 7]! 2; have hb_73 := w64L_lt wk[k + 16 - 7]! 3
        have hb_60 := w64L_lt wk[k + 16 - 16]! 0; have hb_61 := w64L_lt wk[k + 16 - 16]! 1
        have hb_62 := w64L_lt wk[k + 16 - 16]! 2; have hb_63 := w64L_lt wk[k + 16 - 16]! 3
        rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok, tsArrGet_w64L wk 0 _ (by omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok, tsArrGet_w64L wk 0 _ (by omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 1 _ (by omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 1 _ (by omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
            tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 2 _ (by omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 2 _ (by omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsUshr32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
            tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 3 _ (by omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            bind_ok, tsArrGet_w64L wk 3 _ (by omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsUshr32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
            tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
            tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
            tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
            tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
            tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok]
        have hch := w64_add_chain _ _ _ _ _ (w64_add4_sum (SHA512.ssig1 wk[k + 16 - 2]!) wk[k + 16 - 7]! (SHA512.ssig0 wk[k + 16 - 15]!) wk[k + 16 - 16]!)
        dsimp only at hch
        rw [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2]
        simp [SHA512.scheduleStep, hlen, Nat.add_comm]; rfl
    simpa [SHA512.schedule, nat_repeat_eq_foldl] using hinv 64 (Nat.le_refl 64)
  rw [hsched, bind_ok]
  let w := SHA512.schedule block
  have hw_len : w.length = 80 := by
    show (Nat.repeat SHA512.scheduleStep 64 (SHA512.blockWords block)).length = 80
    rw [nat_repeat_eq_foldl]; exact schedule512_prefix_len _ (by simp [SHA512.blockWords]) 64
  -- 3. Load initial state
  rw [tsArrGet_w64L st 3 0 (by omega), bind_ok, tsArrGet_w64L st 2 0 (by omega), bind_ok,
      tsArrGet_w64L st 1 0 (by omega), bind_ok, tsArrGet_w64L st 0 0 (by omega), bind_ok,
      tsArrGet_w64L st 3 1 (by omega), bind_ok, tsArrGet_w64L st 2 1 (by omega), bind_ok,
      tsArrGet_w64L st 1 1 (by omega), bind_ok, tsArrGet_w64L st 0 1 (by omega), bind_ok,
      tsArrGet_w64L st 3 2 (by omega), bind_ok, tsArrGet_w64L st 2 2 (by omega), bind_ok,
      tsArrGet_w64L st 1 2 (by omega), bind_ok, tsArrGet_w64L st 0 2 (by omega), bind_ok,
      tsArrGet_w64L st 3 3 (by omega), bind_ok, tsArrGet_w64L st 2 3 (by omega), bind_ok,
      tsArrGet_w64L st 1 3 (by omega), bind_ok, tsArrGet_w64L st 0 3 (by omega), bind_ok,
      tsArrGet_w64L st 3 4 (by omega), bind_ok, tsArrGet_w64L st 2 4 (by omega), bind_ok,
      tsArrGet_w64L st 1 4 (by omega), bind_ok, tsArrGet_w64L st 0 4 (by omega), bind_ok,
      tsArrGet_w64L st 3 5 (by omega), bind_ok, tsArrGet_w64L st 2 5 (by omega), bind_ok,
      tsArrGet_w64L st 1 5 (by omega), bind_ok, tsArrGet_w64L st 0 5 (by omega), bind_ok,
      tsArrGet_w64L st 3 6 (by omega), bind_ok, tsArrGet_w64L st 2 6 (by omega), bind_ok,
      tsArrGet_w64L st 1 6 (by omega), bind_ok, tsArrGet_w64L st 0 6 (by omega), bind_ok,
      tsArrGet_w64L st 3 7 (by omega), bind_ok, tsArrGet_w64L st 2 7 (by omega), bind_ok,
      tsArrGet_w64L st 1 7 (by omega), bind_ok, tsArrGet_w64L st 0 7 (by omega), bind_ok]
  -- 4. 80 compression rounds
  let encSt : SHA512.State → _ := fun (a, b, c, d, e, f, g, h) =>
    (w64L3 h, w64L2 h, w64L1 h, w64L0 h, w64L3 g, w64L2 g, w64L1 g, w64L0 g,
     w64L3 f, w64L2 f, w64L1 f, w64L0 f, w64L3 e, w64L2 e, w64L1 e, w64L0 e,
     w64L3 d, w64L2 d, w64L1 d, w64L0 d, w64L3 c, w64L2 c, w64L1 c, w64L0 c,
     w64L3 b, w64L2 b, w64L1 b, w64L0 b, w64L3 a, w64L2 a, w64L1 a, w64L0 a)
  let initS : SHA512.State := (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)
  let stepRound := fun (h3, h2, h1, h0, g3, g2, g1, g0, f3, f2, f1, f0, e3, e2, e1, e0,
      d3, d2, d1, d0, c3, c2, c1, c0, b3, b2, b1, b0, a3, a2, a1, a0) (t : Nat) => do
    let __t218 ← tsUshr32 e3 14; let __t219 ← tsBitAnd32 e0 16383; let __t220 ← tsShl32 __t219 2; let __t221 ← tsBitOr32 __t218 __t220
    let __t222 ← tsUshr32 e0 2; let __t223 ← tsBitAnd32 e1 3; let __t224 ← tsShl32 __t223 14; let __t225 ← tsBitOr32 __t222 __t224
    let __t226 ← tsBitXor32 __t221 __t225; let __t227 ← tsUshr32 e1 9; let __t228 ← tsBitAnd32 e2 511; let __t229 ← tsShl32 __t228 7
    let __t230 ← tsBitOr32 __t227 __t229; let __t231 ← tsBitXor32 __t226 __t230; let S13 := __t231
    let __t232 ← tsUshr32 e2 14; let __t233 ← tsBitAnd32 e3 16383; let __t234 ← tsShl32 __t233 2; let __t235 ← tsBitOr32 __t232 __t234
    let __t236 ← tsUshr32 e3 2; let __t237 ← tsBitAnd32 e0 3; let __t238 ← tsShl32 __t237 14; let __t239 ← tsBitOr32 __t236 __t238
    let __t240 ← tsBitXor32 __t235 __t239; let __t241 ← tsUshr32 e0 9; let __t242 ← tsBitAnd32 e1 511; let __t243 ← tsShl32 __t242 7
    let __t244 ← tsBitOr32 __t241 __t243; let __t245 ← tsBitXor32 __t240 __t244; let S12 := __t245
    let __t246 ← tsUshr32 e1 14; let __t247 ← tsBitAnd32 e2 16383; let __t248 ← tsShl32 __t247 2; let __t249 ← tsBitOr32 __t246 __t248
    let __t250 ← tsUshr32 e2 2; let __t251 ← tsBitAnd32 e3 3; let __t252 ← tsShl32 __t251 14; let __t253 ← tsBitOr32 __t250 __t252
    let __t254 ← tsBitXor32 __t249 __t253; let __t255 ← tsUshr32 e3 9; let __t256 ← tsBitAnd32 e0 511; let __t257 ← tsShl32 __t256 7
    let __t258 ← tsBitOr32 __t255 __t257; let __t259 ← tsBitXor32 __t254 __t258; let S11 := __t259
    let __t260 ← tsUshr32 e0 14; let __t261 ← tsBitAnd32 e1 16383; let __t262 ← tsShl32 __t261 2; let __t263 ← tsBitOr32 __t260 __t262
    let __t264 ← tsUshr32 e1 2; let __t265 ← tsBitAnd32 e2 3; let __t266 ← tsShl32 __t265 14; let __t267 ← tsBitOr32 __t264 __t266
    let __t268 ← tsBitXor32 __t263 __t267; let __t269 ← tsUshr32 e2 9; let __t270 ← tsBitAnd32 e3 511; let __t271 ← tsShl32 __t270 7
    let __t272 ← tsBitOr32 __t269 __t271; let __t273 ← tsBitXor32 __t268 __t272; let S10 := __t273
    let __t274 ← tsBitAnd32 e3 f3; let __t275 ← tsBitXor32 e3 65535; let __t276 ← tsBitAnd32 __t275 g3; let __t277 ← tsBitXor32 __t274 __t276; let ch3 := __t277
    let __t278 ← tsBitAnd32 e2 f2; let __t279 ← tsBitXor32 e2 65535; let __t280 ← tsBitAnd32 __t279 g2; let __t281 ← tsBitXor32 __t278 __t280; let ch2 := __t281
    let __t282 ← tsBitAnd32 e1 f1; let __t283 ← tsBitXor32 e1 65535; let __t284 ← tsBitAnd32 __t283 g1; let __t285 ← tsBitXor32 __t282 __t284; let ch1 := __t285
    let __t286 ← tsBitAnd32 e0 f0; let __t287 ← tsBitXor32 e0 65535; let __t288 ← tsBitAnd32 __t287 g0; let __t289 ← tsBitXor32 __t286 __t288; let ch0 := __t289
    let __t290 ← tsAdd h0 S10; let __t291 ← tsAdd __t290 ch0; let __el292 ← tsArrGet K512_0 t; let __t293 ← tsAdd __t291 __el292
    let __el294 ← tsArrGet (w.map w64L0) t; let __t295 ← tsAdd __t293 __el294; let t1s0 := __t295
    let __t296 ← tsBitAnd32 t1s0 65535; let t10 := __t296
    let __t297 ← tsAdd h1 S11; let __t298 ← tsAdd __t297 ch1; let __el299 ← tsArrGet K512_1 t; let __t300 ← tsAdd __t298 __el299
    let __el301 ← tsArrGet (w.map w64L1) t; let __t302 ← tsAdd __t300 __el301; let __t303 ← tsUshr32 t1s0 16; let __t304 ← tsAdd __t302 __t303; let t1s1 := __t304
    let __t305 ← tsBitAnd32 t1s1 65535; let t11 := __t305
    let __t306 ← tsAdd h2 S12; let __t307 ← tsAdd __t306 ch2; let __el308 ← tsArrGet K512_2 t; let __t309 ← tsAdd __t307 __el308
    let __el310 ← tsArrGet (w.map w64L2) t; let __t311 ← tsAdd __t309 __el310; let __t312 ← tsUshr32 t1s1 16; let __t313 ← tsAdd __t311 __t312; let t1s2 := __t313
    let __t314 ← tsBitAnd32 t1s2 65535; let t12 := __t314
    let __t315 ← tsAdd h3 S13; let __t316 ← tsAdd __t315 ch3; let __el317 ← tsArrGet K512_3 t; let __t318 ← tsAdd __t316 __el317
    let __el319 ← tsArrGet (w.map w64L3) t; let __t320 ← tsAdd __t318 __el319; let __t321 ← tsUshr32 t1s2 16; let __t322 ← tsAdd __t320 __t321
    let __t323 ← tsBitAnd32 __t322 65535; let t13 := __t323
    let __t324 ← tsUshr32 a0 12; let __t325 ← tsBitAnd32 a1 4095; let __t326 ← tsShl32 __t325 4; let __t327 ← tsBitOr32 __t324 __t326
    let __t328 ← tsUshr32 a1 2; let __t329 ← tsBitAnd32 a2 3; let __t330 ← tsShl32 __t329 14; let __t331 ← tsBitOr32 __t328 __t330
    let __t332 ← tsBitXor32 __t327 __t331; let __t333 ← tsUshr32 a1 7; let __t334 ← tsBitAnd32 a2 127; let __t335 ← tsShl32 __t334 9
    let __t336 ← tsBitOr32 __t333 __t335; let __t337 ← tsBitXor32 __t332 __t336; let S03 := __t337
    let __t338 ← tsUshr32 a3 12; let __t339 ← tsBitAnd32 a0 4095; let __t340 ← tsShl32 __t339 4; let __t341 ← tsBitOr32 __t338 __t340
    let __t342 ← tsUshr32 a0 2; let __t343 ← tsBitAnd32 a1 3; let __t344 ← tsShl32 __t343 14; let __t345 ← tsBitOr32 __t342 __t344
    let __t346 ← tsBitXor32 __t341 __t345; let __t347 ← tsUshr32 a0 7; let __t348 ← tsBitAnd32 a1 127; let __t349 ← tsShl32 __t348 9
    let __t350 ← tsBitOr32 __t347 __t349; let __t351 ← tsBitXor32 __t346 __t350; let S02 := __t351
    let __t352 ← tsUshr32 a2 12; let __t353 ← tsBitAnd32 a3 4095; let __t354 ← tsShl32 __t353 4; let __t355 ← tsBitOr32 __t352 __t354
    let __t356 ← tsUshr32 a3 2; let __t357 ← tsBitAnd32 a0 3; let __t358 ← tsShl32 __t357 14; let __t359 ← tsBitOr32 __t356 __t358
    let __t360 ← tsBitXor32 __t355 __t359; let __t361 ← tsUshr32 a3 7; let __t362 ← tsBitAnd32 a0 127; let __t363 ← tsShl32 __t362 9
    let __t364 ← tsBitOr32 __t361 __t363; let __t365 ← tsBitXor32 __t360 __t364; let S01 := __t365
    let __t366 ← tsUshr32 a1 12; let __t367 ← tsBitAnd32 a2 4095; let __t368 ← tsShl32 __t367 4; let __t369 ← tsBitOr32 __t366 __t368
    let __t370 ← tsUshr32 a2 2; let __t371 ← tsBitAnd32 a3 3; let __t372 ← tsShl32 __t371 14; let __t373 ← tsBitOr32 __t370 __t372
    let __t374 ← tsBitXor32 __t369 __t373; let __t375 ← tsUshr32 a2 7; let __t376 ← tsBitAnd32 a3 127; let __t377 ← tsShl32 __t376 9
    let __t378 ← tsBitOr32 __t375 __t377; let __t379 ← tsBitXor32 __t374 __t378; let S00 := __t379
    let __t380 ← tsBitAnd32 a3 b3; let __t381 ← tsBitAnd32 a3 c3; let __t382 ← tsBitXor32 __t380 __t381; let __t383 ← tsBitAnd32 b3 c3; let __t384 ← tsBitXor32 __t382 __t383; let maj3 := __t384
    let __t385 ← tsBitAnd32 a2 b2; let __t386 ← tsBitAnd32 a2 c2; let __t387 ← tsBitXor32 __t385 __t386; let __t388 ← tsBitAnd32 b2 c2; let __t389 ← tsBitXor32 __t387 __t388; let maj2 := __t389
    let __t390 ← tsBitAnd32 a1 b1; let __t391 ← tsBitAnd32 a1 c1; let __t392 ← tsBitXor32 __t390 __t391; let __t393 ← tsBitAnd32 b1 c1; let __t394 ← tsBitXor32 __t392 __t393; let maj1 := __t394
    let __t395 ← tsBitAnd32 a0 b0; let __t396 ← tsBitAnd32 a0 c0; let __t397 ← tsBitXor32 __t395 __t396; let __t398 ← tsBitAnd32 b0 c0; let __t399 ← tsBitXor32 __t397 __t398; let maj0 := __t399
    let __t400 ← tsAdd S00 maj0; let t2s0 := __t400; let __t401 ← tsBitAnd32 t2s0 65535; let t20 := __t401
    let __t402 ← tsAdd S01 maj1; let __t403 ← tsUshr32 t2s0 16; let __t404 ← tsAdd __t402 __t403; let t2s1 := __t404; let __t405 ← tsBitAnd32 t2s1 65535; let t21 := __t405
    let __t406 ← tsAdd S02 maj2; let __t407 ← tsUshr32 t2s1 16; let __t408 ← tsAdd __t406 __t407; let t2s2 := __t408; let __t409 ← tsBitAnd32 t2s2 65535; let t22 := __t409
    let __t410 ← tsAdd S03 maj3; let __t411 ← tsUshr32 t2s2 16; let __t412 ← tsAdd __t410 __t411; let __t413 ← tsBitAnd32 __t412 65535; let t23 := __t413
    let __t414 ← tsAdd d0 t10; let ne0 := __t414
    let __t415 ← tsAdd d1 t11; let __t416 ← tsUshr32 ne0 16; let __t417 ← tsAdd __t415 __t416; let ne1 := __t417
    let __t418 ← tsAdd d2 t12; let __t419 ← tsUshr32 ne1 16; let __t420 ← tsAdd __t418 __t419; let ne2 := __t420
    let __t421 ← tsAdd d3 t13; let __t422 ← tsUshr32 ne2 16; let __t423 ← tsAdd __t421 __t422; let __t424 ← tsBitAnd32 __t423 65535; let ne3 := __t424
    let __t425 ← tsAdd t10 t20; let na0 := __t425
    let __t426 ← tsAdd t11 t21; let __t427 ← tsUshr32 na0 16; let __t428 ← tsAdd __t426 __t427; let na1 := __t428
    let __t429 ← tsAdd t12 t22; let __t430 ← tsUshr32 na1 16; let __t431 ← tsAdd __t429 __t430; let na2 := __t431
    let __t432 ← tsAdd t13 t23; let __t433 ← tsUshr32 na2 16; let __t434 ← tsAdd __t432 __t433; let __t435 ← tsBitAnd32 __t434 65535; let na3 := __t435
    let h3 := g3; let h2 := g2; let h1 := g1; let h0 := g0
    let g3 := f3; let g2 := f2; let g1 := f1; let g0 := f0
    let f3 := e3; let f2 := e2; let f1 := e1; let f0 := e0
    let e3 := ne3; let __t436 ← tsBitAnd32 ne2 65535; let e2 := __t436; let __t437 ← tsBitAnd32 ne1 65535; let e1 := __t437; let __t438 ← tsBitAnd32 ne0 65535; let e0 := __t438
    let d3 := c3; let d2 := c2; let d1 := c1; let d0 := c0
    let c3 := b3; let c2 := b2; let c1 := b1; let c0 := b0
    let b3 := a3; let b2 := a2; let b1 := a1; let b0 := a0
    let a3 := na3; let __t439 ← tsBitAnd32 na2 65535; let a2 := __t439; let __t440 ← tsBitAnd32 na1 65535; let a1 := __t440; let __t441 ← tsBitAnd32 na0 65535; let a0 := __t441
    pure (h3, h2, h1, h0, g3, g2, g1, g0, f3, f2, f1, f0, e3, e2, e1, e0, d3, d2, d1, d0, c3, c2, c1, c0, b3, b2, b1, b0, a3, a2, a1, a0)
  have hrounds : ∀ k ≤ 80, tsForRange k (encSt initS) stepRound = .ok (encSt ((List.range k).foldl (SHA512.round w) initS)) := by
    intro k hk; induction k with
    | zero => simp [tsForRange, tsForRangeGo]
    | succ k ih =>
      rw [tsForRange_succ _ _ k (by unfold MAX_SAFE_INT; omega), ih (by omega), bind_ok,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases (List.range k).foldl (SHA512.round w) initS with ⟨a, b, c, d, e, f, g, h⟩
      dsimp only [encSt, stepRound, SHA512.round]
      have ha3 := w64L_lt a 3; have ha2 := w64L_lt a 2; have ha1 := w64L_lt a 1; have ha0 := w64L_lt a 0
      have hb3 := w64L_lt b 3; have hb2 := w64L_lt b 2; have hb1 := w64L_lt b 1; have hb0 := w64L_lt b 0
      have hc3 := w64L_lt c 3; have hc2 := w64L_lt c 2; have hc1 := w64L_lt c 1; have hc0 := w64L_lt c 0
      have hd3 := w64L_lt d 3; have hd2 := w64L_lt d 2; have hd1 := w64L_lt d 1; have hd0 := w64L_lt d 0
      have he3 := w64L_lt e 3; have he2 := w64L_lt e 2; have he1 := w64L_lt e 1; have he0 := w64L_lt e 0
      have hf3 := w64L_lt f 3; have hf2 := w64L_lt f 2; have hf1 := w64L_lt f 1; have hf0 := w64L_lt f 0
      have hg3 := w64L_lt g 3; have hg2 := w64L_lt g 2; have hg1 := w64L_lt g 1; have hg0 := w64L_lt g 0
      have hh3 := w64L_lt h 3; have hh2 := w64L_lt h 2; have hh1 := w64L_lt h 1; have hh0 := w64L_lt h 0
      rw [ts_rotr3_bind he3 he0 he0 he1 he1 he2 (by decide) (by decide) (by decide), sha512_S1_limb e 3 (by decide)]
      rw [ts_rotr3_bind he2 he3 he3 he0 he0 he1 (by decide) (by decide) (by decide), sha512_S1_limb e 2 (by decide)]
      rw [ts_rotr3_bind he1 he2 he2 he3 he3 he0 (by decide) (by decide) (by decide), sha512_S1_limb e 1 (by decide)]
      rw [ts_rotr3_bind he0 he1 he1 he2 he2 he3 (by decide) (by decide) (by decide), sha512_S1_limb e 0 (by decide)]
      rw [ts_ch_bind he3 hf3 hg3, w64_ch_limb e f g 3 (by decide)]
      rw [ts_ch_bind he2 hf2 hg2, w64_ch_limb e f g 2 (by decide)]
      rw [ts_ch_bind he1 hf1 hg1, w64_ch_limb e f g 1 (by decide)]
      rw [ts_ch_bind he0 hf0 hg0, w64_ch_limb e f g 0 (by decide)]
      dsimp only [w64L3, w64L2, w64L1, w64L0]
      have hS13 := w64L_lt (SHA512.bsig1 e) 3; have hS12 := w64L_lt (SHA512.bsig1 e) 2
      have hS11 := w64L_lt (SHA512.bsig1 e) 1; have hS10 := w64L_lt (SHA512.bsig1 e) 0
      have hch3 := w64L_lt (SHA512.ch e f g) 3; have hch2 := w64L_lt (SHA512.ch e f g) 2
      have hch1 := w64L_lt (SHA512.ch e f g) 1; have hch0 := w64L_lt (SHA512.ch e f g) 0
      have hK3 := w64L_lt SHA512.K[k]! 3; have hK2 := w64L_lt SHA512.K[k]! 2
      have hK1 := w64L_lt SHA512.K[k]! 1; have hK0 := w64L_lt SHA512.K[k]! 0
      have hW3 := w64L_lt w[k]! 3; have hW2 := w64L_lt w[k]! 2
      have hW1 := w64L_lt w[k]! 1; have hW0 := w64L_lt w[k]! 0
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          K512_0_eq, tsArrGet_w64L SHA512.K 0 k (by show k < 80; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_w64L w 0 k (by omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          K512_1_eq, tsArrGet_w64L SHA512.K 1 k (by show k < 80; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_w64L w 1 k (by omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          K512_2_eq, tsArrGet_w64L SHA512.K 2 k (by show k < 80; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_w64L w 2 k (by omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsUshr32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          K512_3_eq, tsArrGet_w64L SHA512.K 3 k (by show k < 80; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsArrGet_w64L w 3 k (by omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsUshr32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok]
      have ht1c := w64_add_chain _ _ _ _ _ (w64_add5_sum h (SHA512.bsig1 e) (SHA512.ch e f g) SHA512.K[k]! w[k]!)
      dsimp only at ht1c
      rw [ht1c.1, ht1c.2.1, ht1c.2.2.1, ht1c.2.2.2]
      rw [ts_rotr3_bind ha0 ha1 ha1 ha2 ha1 ha2 (by decide) (by decide) (by decide), sha512_S0_limb a 3 (by decide)]
      rw [ts_rotr3_bind ha3 ha0 ha0 ha1 ha0 ha1 (by decide) (by decide) (by decide), sha512_S0_limb a 2 (by decide)]
      rw [ts_rotr3_bind ha2 ha3 ha3 ha0 ha3 ha0 (by decide) (by decide) (by decide), sha512_S0_limb a 1 (by decide)]
      rw [ts_rotr3_bind ha1 ha2 ha2 ha3 ha2 ha3 (by decide) (by decide) (by decide), sha512_S0_limb a 0 (by decide)]
      rw [ts_maj_bind ha3 hb3 hc3, w64_maj_limb a b c 3]
      rw [ts_maj_bind ha2 hb2 hc2, w64_maj_limb a b c 2]
      rw [ts_maj_bind ha1 hb1 hc1, w64_maj_limb a b c 1]
      rw [ts_maj_bind ha0 hb0 hc0, w64_maj_limb a b c 0]
      have hS03 := w64L_lt (SHA512.bsig0 a) 3; have hS02 := w64L_lt (SHA512.bsig0 a) 2
      have hS01 := w64L_lt (SHA512.bsig0 a) 1; have hS00 := w64L_lt (SHA512.bsig0 a) 0
      have hmaj3 := w64L_lt (SHA512.maj a b c) 3; have hmaj2 := w64L_lt (SHA512.maj a b c) 2
      have hmaj1 := w64L_lt (SHA512.maj a b c) 1; have hmaj0 := w64L_lt (SHA512.maj a b c) 0
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok]
      have ht2c := w64_add_chain _ _ _ _ _ (w64_add2_sum (SHA512.bsig0 a) (SHA512.maj a b c))
      dsimp only at ht2c
      rw [ht2c.1, ht2c.2.1, ht2c.2.2.1, ht2c.2.2.2]
      dsimp only [w64L3, w64L2, w64L1, w64L0]
      have ht13 := w64L_lt (h + SHA512.bsig1 e + SHA512.ch e f g + SHA512.K[k]! + w[k]!) 3
      have ht12 := w64L_lt (h + SHA512.bsig1 e + SHA512.ch e f g + SHA512.K[k]! + w[k]!) 2
      have ht11 := w64L_lt (h + SHA512.bsig1 e + SHA512.ch e f g + SHA512.K[k]! + w[k]!) 1
      have ht10 := w64L_lt (h + SHA512.bsig1 e + SHA512.ch e f g + SHA512.K[k]! + w[k]!) 0
      have ht23 := w64L_lt (SHA512.bsig0 a + SHA512.maj a b c) 3
      have ht22 := w64L_lt (SHA512.bsig0 a + SHA512.maj a b c) 2
      have ht21 := w64L_lt (SHA512.bsig0 a + SHA512.maj a b c) 1
      have ht20 := w64L_lt (SHA512.bsig0 a + SHA512.maj a b c) 0
      rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
          tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
          tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok]
      have hne := w64_add_chain _ _ _ _ _ (w64_add2_sum d (h + SHA512.bsig1 e + SHA512.ch e f g + SHA512.K[k]! + w[k]!))
      have hna := w64_add_chain _ _ _ _ _ (w64_add2_sum (h + SHA512.bsig1 e + SHA512.ch e f g + SHA512.K[k]! + w[k]!) (SHA512.bsig0 a + SHA512.maj a b c))
      dsimp only at hne hna
      rw [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, hna.1, hna.2.1, hna.2.2.1, hna.2.2.2]; rfl
  rw [hrounds 80 (Nat.le_refl 80), bind_ok]
  rcases (List.range 80).foldl (SHA512.round w) initS with ⟨a, b, c, d, e, f, g, h⟩
  dsimp only [encSt]
  let addW : List SHA512.Word := [a, b, c, d, e, f, g, h]
  have hadd0 : [w64L0 a, w64L0 b, w64L0 c, w64L0 d, w64L0 e, w64L0 f, w64L0 g, w64L0 h] = addW.map w64L0 := rfl
  have hadd1 : [w64L1 a, w64L1 b, w64L1 c, w64L1 d, w64L1 e, w64L1 f, w64L1 g, w64L1 h] = addW.map w64L1 := rfl
  have hadd2 : [w64L2 a, w64L2 b, w64L2 c, w64L2 d, w64L2 e, w64L2 f, w64L2 g, w64L2 h] = addW.map w64L2 := rfl
  have hadd3 : [w64L3 a, w64L3 b, w64L3 c, w64L3 d, w64L3 e, w64L3 f, w64L3 g, w64L3 h] = addW.map w64L3 := rfl
  rw [hadd0, hadd1, hadd2, hadd3]
  let stepFin := fun (out0, out1, out2, out3) (i : Nat) => do
      let __el442 ← tsArrGet (st.map w64L0) i; let __el443 ← tsArrGet (addW.map w64L0) i
      let __t444 ← tsAdd __el442 __el443; let s0 := __t444
      let __el445 ← tsArrGet (st.map w64L1) i; let __el446 ← tsArrGet (addW.map w64L1) i
      let __t447 ← tsAdd __el445 __el446; let __t448 ← tsUshr32 s0 16; let __t449 ← tsAdd __t447 __t448; let s1 := __t449
      let __el450 ← tsArrGet (st.map w64L2) i; let __el451 ← tsArrGet (addW.map w64L2) i
      let __t452 ← tsAdd __el450 __el451; let __t453 ← tsUshr32 s1 16; let __t454 ← tsAdd __t452 __t453; let s2 := __t454
      let __el455 ← tsArrGet (st.map w64L3) i; let __el456 ← tsArrGet (addW.map w64L3) i
      let __t457 ← tsAdd __el455 __el456; let __t458 ← tsUshr32 s2 16; let __t459 ← tsAdd __t457 __t458; let s3 := __t459
      let __t460 ← tsBitAnd32 s0 65535; let out0 := out0 ++ [__t460]
      let __t461 ← tsBitAnd32 s1 65535; let out1 := out1 ++ [__t461]
      let __t462 ← tsBitAnd32 s2 65535; let out2 := out2 ++ [__t462]
      let __t463 ← tsBitAnd32 s3 65535; let out3 := out3 ++ [__t463]
      pure (out0, out1, out2, out3)
  have hfin : tsForRange 8 ([], [], [], []) stepFin =
      .ok ([st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d, st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h].map w64L0,
           [st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d, st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h].map w64L1,
           [st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d, st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h].map w64L2,
           [st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d, st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h].map w64L3) := by
    have hinv : ∀ k ≤ 8, tsForRange k ([], [], [], []) stepFin =
        .ok (((List.range k).map fun i => st[i]! + addW[i]!).map w64L0,
             ((List.range k).map fun i => st[i]! + addW[i]!).map w64L1,
             ((List.range k).map fun i => st[i]! + addW[i]!).map w64L2,
             ((List.range k).map fun i => st[i]! + addW[i]!).map w64L3) := by
      intro k hk; induction k with
      | zero => simp [tsForRange, tsForRangeGo]
      | succ k ih =>
        rw [tsForRange_succ _ _ k (by unfold MAX_SAFE_INT; omega), ih (by omega), bind_ok]
        dsimp only [stepFin]
        have hs0 := w64L_lt st[k]! 0; have hs1 := w64L_lt st[k]! 1; have hs2 := w64L_lt st[k]! 2; have hs3 := w64L_lt st[k]! 3
        have ha0 := w64L_lt addW[k]! 0; have ha1 := w64L_lt addW[k]! 1; have ha2 := w64L_lt addW[k]! 2; have ha3 := w64L_lt addW[k]! 3
        rw [tsArrGet_w64L st 0 k (by omega), bind_ok, tsArrGet_w64L addW 0 k (by simp [addW]; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
            tsArrGet_w64L st 1 k (by omega), bind_ok, tsArrGet_w64L addW 1 k (by simp [addW]; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega), bind_ok,
            tsAdd_ok (by rw [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
            tsArrGet_w64L st 2 k (by omega), bind_ok, tsArrGet_w64L addW 2 k (by simp [addW]; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
            tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
            tsArrGet_w64L st 3 k (by omega), bind_ok, tsArrGet_w64L addW 3 k (by simp [addW]; omega), bind_ok,
            tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsUshr32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by omega), bind_ok,
            tsAdd_ok (by simp only [nat_ushr16_eq]; unfold MAX_SAFE_INT; omega), bind_ok,
            tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
            tsBitAnd32_ok (by rw [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
            tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok,
            tsBitAnd32_ok (by simp only [nat_ushr16_eq]; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega), bind_ok]
        have hc := w64_add_chain _ _ _ _ _ (w64_add2_sum st[k]! addW[k]!)
        dsimp only at hc
        rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
        simp [List.range_succ]; rfl
    have h8 := hinv 8 (Nat.le_refl 8)
    simpa [addW, List.range_succ] using h8
  rw [hfin, bind_ok, pure_eq_ok]

private theorem sha512_pad_len_mod (msg : Spec.Bytes) :
    (SHA512.pad msg).length % 128 = 0 ∧ (SHA512.pad msg).length ≤ msg.length + 144 := by
  unfold SHA512.pad Spec.toByte
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, List.length_map, List.length_range]
  have hm : msg.length % 128 < 128 := Nat.mod_lt _ (by decide)
  omega

private theorem sha512_compress_len (st : List SHA512.Word) (b : Spec.Bytes) : (SHA512.compress st b).length = 8 := by
  unfold SHA512.compress; simp

private theorem spec_sha512_len (m : Spec.Bytes) : (Spec.sha512 m).length = 64 := by
  unfold Spec.sha512
  have hfl : ((List.range ((SHA512.pad m).length / 128)).foldl (fun st i => SHA512.compress st (SHA512.blockAt (SHA512.pad m) i)) SHA512.H0).length = 8 := by
    cases (SHA512.pad m).length / 128 with
    | zero => rfl
    | succ n => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact sha512_compress_len _ _
  rw [List.length_flatMap]; simp [Spec.toByte, List.map_const', hfl]

theorem sha512Core_correct (msg : Spec.Bytes) (hmsg : msg.length ≤ 2 ^ 49) :
    sha512Core msg = .ok (Spec.sha512 msg) := by
  unfold sha512Core Spec.sha512
  rw [sha512Pad_correct msg hmsg, bind_ok]
  dsimp only
  generalize hp_eq : SHA512.pad msg = p
  have ⟨hp_mod, hp_le⟩ : p.length % 128 = 0 ∧ p.length ≤ msg.length + 144 := by rw [← hp_eq]; exact sha512_pad_len_mod msg
  have hp_safe : p.length ≤ MAX_SAFE_INT := by unfold MAX_SAFE_INT; omega
  rw [tsBytesLen_ok hp_safe, bind_ok,
      tsDivFloor_ok hp_safe (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok]
  have hblocks : p.length / 128 ≤ MAX_SAFE_INT := by omega
  have hfold_len : ∀ k, ((List.range k).foldl (fun st i => SHA512.compress st (SHA512.blockAt p i)) SHA512.H0).length = 8 := by
    intro k; induction k with
    | zero => rfl
    | succ k _ => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact sha512_compress_len _ _
  have hloop : ∀ k ≤ p.length / 128,
      tsForRange k (H512_3, H512_2, H512_1, H512_0) (fun (st3, st2, st1, st0) j => do
        let __t4 ← tsMul 128 j; let __t5 ← tsMul 128 j; let __t6 ← tsAdd __t5 128
        let __r7 ← tsBytesSlice p __t4 __t6
        let __r8 ← sha512Compress st3 st2 st1 st0 __r7
        let nxt : U64Limbs := __r8
        pure (nxt.l3, nxt.l2, nxt.l1, nxt.l0)) =
      .ok (((List.range k).foldl (fun st i => SHA512.compress st (SHA512.blockAt p i)) SHA512.H0).map w64L3,
           ((List.range k).foldl (fun st i => SHA512.compress st (SHA512.blockAt p i)) SHA512.H0).map w64L2,
           ((List.range k).foldl (fun st i => SHA512.compress st (SHA512.blockAt p i)) SHA512.H0).map w64L1,
           ((List.range k).foldl (fun st i => SHA512.compress st (SHA512.blockAt p i)) SHA512.H0).map w64L0) := by
    intro k hk; induction k with
    | zero => simp [tsForRange, tsForRangeGo, H512_3_eq, H512_2_eq, H512_1_eq, H512_0_eq]
    | succ k ih =>
      rw [tsForRange_succ _ _ k (by omega), ih (by omega), bind_ok,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      have hm1 : 128 * k ≤ MAX_SAFE_INT := by omega
      have hslice_hi : 128 * k + 128 ≤ p.length := by omega
      rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by omega) hm1, bind_ok, bind_ok,
          tsAdd_ok (by omega), bind_ok]
      have hsl : tsBytesSlice p (128 * k) (128 * k + 128) = .ok (SHA512.blockAt p k) := by
        unfold tsBytesSlice SHA512.blockAt
        simp only [show 128 * k ≤ 128 * k + 128 ∧ 128 * k + 128 ≤ p.length ∧ 128 * k + 128 ≤ MAX_SAFE_INT by omega,
          and_self, ↓reduceIte, show 128 * k + 128 - 128 * k = 128 by omega]
      rw [hsl, bind_ok]
      have hblen : (SHA512.blockAt p k).length = 128 := by unfold SHA512.blockAt; simp; omega
      rw [sha512Compress_correct _ _ (hfold_len k) hblen, bind_ok]; rfl
  rw [hloop (p.length / 128) (Nat.le_refl _), bind_ok]
  let finalSt := (List.range (p.length / 128)).foldl (fun st k => SHA512.compress st (SHA512.blockAt p k)) SHA512.H0
  have hf_len : finalSt.length = 8 := hfold_len _
  have hchunks : tsMapRange 8 (fun i => do
      let __el9 ← tsArrGet (finalSt.map w64L3) i; let v3 := __el9
      let __el10 ← tsArrGet (finalSt.map w64L2) i; let v2 := __el10
      let __el11 ← tsArrGet (finalSt.map w64L1) i; let v1 := __el11
      let __el12 ← tsArrGet (finalSt.map w64L0) i; let v0 := __el12
      let __t13 ← tsUshr32 v3 8; let __t14 ← tsBitAnd32 __t13 255; let __t15 ← tsBitAnd32 v3 255
      let __t16 ← tsUshr32 v2 8; let __t17 ← tsBitAnd32 __t16 255; let __t18 ← tsBitAnd32 v2 255
      let __t19 ← tsUshr32 v1 8; let __t20 ← tsBitAnd32 __t19 255; let __t21 ← tsBitAnd32 v1 255
      let __t22 ← tsUshr32 v0 8; let __t23 ← tsBitAnd32 __t22 255; let __t24 ← tsBitAnd32 v0 255
      tsBytesFromNums [__t14, __t15, __t17, __t18, __t20, __t21, __t23, __t24]) =
      .ok (finalSt.map fun w => Spec.toByte w.toNat 8) := by
    rw [tsMapRange_eq_map _ (fun i => Spec.toByte (finalSt[i]!).toNat 8) 8 (by unfold MAX_SAFE_INT; omega)]
    · congr 1
      apply List.ext_getElem (by simp [hf_len])
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem!_pos finalSt i (by simp at hi1; omega)]
    · intro i hi
      have h3 := w64L_lt finalSt[i]! 3; have h2 := w64L_lt finalSt[i]! 2
      have h1 := w64L_lt finalSt[i]! 1; have h0 := w64L_lt finalSt[i]! 0
      rw [tsArrGet_w64L finalSt 3 i (by omega), bind_ok, tsArrGet_w64L finalSt 2 i (by omega), bind_ok,
          tsArrGet_w64L finalSt 1 i (by omega), bind_ok, tsArrGet_w64L finalSt 0 i (by omega), bind_ok]
      dsimp only
      rw [tsUshr32_ok (lt16_u32 h3) (by omega), bind_ok, tsBitAnd32_ok (lt16_u32 (nat_shr_lt16 h3)) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 h3) (by unfold U32_LIMIT; omega), bind_ok,
          tsUshr32_ok (lt16_u32 h2) (by omega), bind_ok, tsBitAnd32_ok (lt16_u32 (nat_shr_lt16 h2)) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 h2) (by unfold U32_LIMIT; omega), bind_ok,
          tsUshr32_ok (lt16_u32 h1) (by omega), bind_ok, tsBitAnd32_ok (lt16_u32 (nat_shr_lt16 h1)) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 h1) (by unfold U32_LIMIT; omega), bind_ok,
          tsUshr32_ok (lt16_u32 h0) (by omega), bind_ok, tsBitAnd32_ok (lt16_u32 (nat_shr_lt16 h0)) (by unfold U32_LIMIT; omega), bind_ok,
          tsBitAnd32_ok (lt16_u32 h0) (by unfold U32_LIMIT; omega), bind_ok]
      have hall : ([((w64L3 finalSt[i]!) >>> 8) &&& 255, (w64L3 finalSt[i]!) &&& 255,
                    ((w64L2 finalSt[i]!) >>> 8) &&& 255, (w64L2 finalSt[i]!) &&& 255,
                    ((w64L1 finalSt[i]!) >>> 8) &&& 255, (w64L1 finalSt[i]!) &&& 255,
                    ((w64L0 finalSt[i]!) >>> 8) &&& 255, (w64L0 finalSt[i]!) &&& 255]).all (· < 256) = true := by
        simp [nat_and_ff_eq]; omega
      simp only [tsBytesFromNums, hall, ↓reduceIte, List.map_cons, List.map_nil]
      rw [w64_unpack_be]
  rw [hchunks, bind_ok]
  unfold tsBytesConcat; rfl

theorem hmacSha512Core_correct (key msg : Spec.Bytes) (hk : key.length ≤ 2 ^ 48) (hm : msg.length ≤ 2 ^ 48) :
    hmacSha512Core key msg = .ok (Spec.hmacSha512 key msg) := by
  unfold hmacSha512Core Spec.hmacSha512
  have hkl : key.length ≤ MAX_SAFE_INT := by unfold MAX_SAFE_INT; omega
  rw [tsBytesLen_ok hkl, bind_ok]
  have hbody : ∀ k : Spec.Bytes, k.length ≤ 128 →
      (do
        let ipadNums ← tsMapRange 128 (fun i => do
          let __len3 ← tsBytesLen k
          let __ite5 ← if (i < __len3) then (do let __el4 ← tsBytesGet k i; pure __el4) else (pure 0)
          let b : Nat := __ite5; let __t6 ← tsBitXor32 b 54; pure __t6)
        let __r7 ← tsBytesFromNums ipadNums; let __r8 ← tsBytesConcat [__r7, msg]
        let __r9 ← sha512Core __r8; let inner : Spec.Bytes := __r9
        let opadNums ← tsMapRange 128 (fun i => do
          let __len10 ← tsBytesLen k
          let __ite12 ← if (i < __len10) then (do let __el11 ← tsBytesGet k i; pure __el11) else (pure 0)
          let b : Nat := __ite12; let __t13 ← tsBitXor32 b 92; pure __t13)
        let __r14 ← tsBytesFromNums opadNums; let __r15 ← tsBytesConcat [__r14, inner]
        let __r16 ← sha512Core __r15; pure __r16) =
      .ok (Spec.sha512 ((k ++ List.replicate (128 - k.length) 0#8).map (· ^^^ 0x5c#8) ++
            Spec.sha512 ((k ++ List.replicate (128 - k.length) 0#8).map (· ^^^ 0x36#8) ++ msg))) := by
    intro k hk128
    have hmap : ∀ c : Nat, c < 256 →
        tsMapRange 128 (fun i => do
          let __len ← tsBytesLen k
          let __ite ← if (i < __len) then (do let __el ← tsBytesGet k i; pure __el) else (pure 0)
          let b : Nat := __ite; let __t ← tsBitXor32 b c; pure __t) =
        .ok ((List.range 128).map (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c)) := by
      intro c hc
      rw [tsMapRange_eq_map _ (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c) 128 (by unfold MAX_SAFE_INT; omega)]
      intro i hi
      rw [tsBytesLen_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
      by_cases hik : i < k.length
      · simp only [hik, ↓reduceIte, tsBytesGet_ok hik, bind_ok, getElem!_pos k i hik]
        exact tsBitXor32_ok (by have := (k[i]'hik).isLt; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega)
      · simp only [hik, ↓reduceIte, pure_eq_ok, bind_ok]
        exact tsBitXor32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega)
    have hfrom : ∀ (c : BitVec 8),
        tsBytesFromNums ((List.range 128).map (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c.toNat)) =
        .ok ((k ++ List.replicate (128 - k.length) 0#8).map (· ^^^ c)) := by
      intro c
      have hall : ((List.range 128).map (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c.toNat)).all (· < 256) = true := by
        rw [List.all_eq_true]; intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩
        have hlt : (if i < k.length then (k[i]!).toNat else 0) < 256 := by split; exact (k[i]!).isLt; omega
        exact decide_eq_true (Nat.xor_lt_two_pow (n := 8) hlt c.isLt)
      simp only [tsBytesFromNums, hall, ↓reduceIte, List.map_map]
      congr 1; exact padXor_eq k 128 c hk128
    have hf54 : tsBytesFromNums ((List.range 128).map (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ 54)) =
        .ok ((k ++ List.replicate (128 - k.length) 0#8).map (· ^^^ 0x36#8)) := hfrom 0x36#8
    have hf92 : tsBytesFromNums ((List.range 128).map (fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ 92)) =
        .ok ((k ++ List.replicate (128 - k.length) 0#8).map (· ^^^ 0x5c#8)) := hfrom 0x5c#8
    rw [hmap 54 (by decide), bind_ok, hf54, bind_ok]
    simp only [tsBytesConcat, List.flatten, List.append_eq, List.append_nil, bind_ok]
    have hlen1 : ((k ++ List.replicate (128 - k.length) 0#8).map (· ^^^ 0x36#8) ++ msg).length ≤ 2 ^ 49 := by simp; omega
    rw [sha512Core_correct _ hlen1, bind_ok]
    rw [hmap 92 (by decide), bind_ok, hf92, bind_ok]
    have hinner_len := spec_sha512_len ((k ++ List.replicate (128 - k.length) 0#8).map (· ^^^ 0x36#8) ++ msg)
    have hlen2 : ((k ++ List.replicate (128 - k.length) 0#8).map (· ^^^ 0x5c#8) ++ Spec.sha512 ((k ++ List.replicate (128 - k.length) 0#8).map (· ^^^ 0x36#8) ++ msg)).length ≤ 2 ^ 49 := by
      rw [List.length_append, hinner_len]; simp; omega
    exact sha512Core_correct _ hlen2
  by_cases hgt : key.length > 128
  · simp only [hgt, ↓reduceIte, sha512Core_correct key (by omega), bind_ok]
    have hkl2 : (Spec.sha512 key).length ≤ 128 := by rw [spec_sha512_len]; omega
    exact hbody (Spec.sha512 key) hkl2
  · simp only [hgt, ↓reduceIte, pure_eq_ok, bind_ok]
    exact hbody key (by omega)

end Proofs.PrimSha512

