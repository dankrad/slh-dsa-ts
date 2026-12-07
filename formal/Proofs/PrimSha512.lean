import Spec.Sha512
import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Primitives
import Proofs.Hashes
import Proofs.PrimSha256
import Proofs.U64Pair

/-!
# Verification of Pure-TS SHA-512 and HMAC-SHA-512

Proves Generated.Primitives.{sha512Core, hmacSha512Core} equal
Spec.{sha512, hmacSha512} with zero sorry and only standard Lean axioms.
-/

namespace Proofs.PrimSha512

open CoreTS hiding tsAdd_ok tsSub_ok tsMul_ok tsDivFloor_ok tsMod_ok tsUshr32_ok tsBitAnd32_ok tsBitXor32_ok tsBytesLen_ok tsBytesGet_ok tsArrGet_ok tsBigOfNum_ok tsNumOfBig_ok
open Spec Generated.Primitives Proofs.PrimSha256 Proofs.U64Pair

private theorem K512_HI_eq : K512_HI = SHA512.K.map (fun w => (hi32 w).toNat) := rfl
private theorem K512_LO_eq : K512_LO = SHA512.K.map (fun w => (lo32 w).toNat) := rfl
private theorem H512_HI_eq : H512_HI = SHA512.H0.map (fun w => (hi32 w).toNat) := rfl
private theorem H512_LO_eq : H512_LO = SHA512.H0.map (fun w => (lo32 w).toNat) := rfl

theorem tsArrGet_map_hi (w : List (BitVec 64)) (i : Nat) (hi : i < w.length) :
    tsArrGet (w.map fun x => (hi32 x).toNat) i = .ok (hi32 w[i]!).toNat := by
  rw [tsArrGet_ok (by simp [hi]), List.getElem_map, getElem!_pos w i hi]

theorem tsArrGet_map_lo (w : List (BitVec 64)) (i : Nat) (hi : i < w.length) :
    tsArrGet (w.map fun x => (lo32 x).toNat) i = .ok (lo32 w[i]!).toNat := by
  rw [tsArrGet_ok (by simp [hi]), List.getElem_map, getElem!_pos w i hi]

theorem tsUshr32_bv (a : BitVec 32) (r : Nat) (hr : r < 32) :
    tsUshr32 a.toNat r = .ok (a >>> r).toNat := by
  rw [tsUshr32_ok (u32_lt a) hr]; simp [BitVec.toNat_ushiftRight]

theorem tsU32Shl_bv (a : BitVec 32) (r : Nat) (hr : r < 32) :
    tsU32Shl a.toNat r = .ok (a <<< r).toNat := by
  rw [tsU32Shl_ok (u32_lt a) hr]; simp [BitVec.toNat_shiftLeft, U32_LIMIT]

theorem tsU32BitOr_bv (a b : BitVec 32) : tsU32BitOr a.toNat b.toNat = .ok (a ||| b).toNat := by
  rw [tsU32BitOr_ok (u32_lt a) (u32_lt b), u32_bv_or]

theorem tsBitXor32_bv (a b : BitVec 32) : tsBitXor32 a.toNat b.toNat = .ok (a ^^^ b).toNat := by
  rw [tsBitXor32_ok (u32_lt a) (u32_lt b), u32_bv_xor]

theorem tsBitAnd32_bv (a b : BitVec 32) : tsBitAnd32 a.toNat b.toNat = .ok (a &&& b).toNat := by
  rw [tsBitAnd32_ok (u32_lt a) (u32_lt b), u32_bv_and]

theorem tsU32BitNot_bv (a : BitVec 32) : tsU32BitNot a.toNat = .ok (~~~a).toNat := by
  rw [tsU32BitNot_ok (u32_lt a), u32_bv_not]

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
  have hmod2 : (239 - msg.length % 128) % 128 = (128 - (msg.length + 17) % 128) % 128 := by omega
  rw [hsh, hmod2]

private theorem pack4_bytes_be_bv (b0 b1 b2 b3 : BitVec 8) :
    let w0 := b0.zeroExtend 32; let w1 := b1.zeroExtend 32; let w2 := b2.zeroExtend 32; let w3 := b3.zeroExtend 32
    b0.toNat = w0.toNat ∧ b1.toNat = w1.toNat ∧ b2.toNat = w2.toNat ∧ b3.toNat = w3.toNat := by
  have hz : ∀ b : BitVec 8, b.toNat = (b.zeroExtend 32).toNat := fun b => by
    have := b.isLt; simp [Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
  exact ⟨hz b0, hz b1, hz b2, hz b3⟩

private theorem scheduleStep512_len (w : List SHA512.Word) : (SHA512.scheduleStep w).length = w.length + 1 := by
  simp [SHA512.scheduleStep]

private theorem schedule512_prefix_len (init : List SHA512.Word) (hinit : init.length = 16) (k : Nat) :
    ((List.range k).foldl (fun w _ => SHA512.scheduleStep w) init).length = 16 + k := by
  induction k with
  | zero => simp [hinit]
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, scheduleStep512_len, ih]; omega

private theorem sha512_sched_step_ok (wk : List SHA512.Word) (t : Nat) (ht : t < 64) (hlen : wk.length = 16 + t) :
    let wHi := wk.map fun x => (hi32 x).toNat
    let wLo := wk.map fun x => (lo32 x).toNat
    (do
      let __t31 ← tsAdd t 16; let idx : Nat := __t31
      let __t32 ← tsSub idx 15; let __el33 ← tsArrGet wHi __t32; let xh : Nat := __el33
      let __t34 ← tsSub idx 15; let __el35 ← tsArrGet wLo __t34; let xl : Nat := __el35
      let __t36 ← tsUshr32 xh 1; let __t37 ← tsU32Shl xl 31; let __t38 ← tsU32BitOr __t36 __t37
      let __t39 ← tsUshr32 xh 8; let __t40 ← tsU32Shl xl 24; let __t41 ← tsU32BitOr __t39 __t40
      let __t42 ← tsBitXor32 __t38 __t41; let __t43 ← tsUshr32 xh 7; let __t44 ← tsBitXor32 __t42 __t43
      let __u3245 ← tsU32 __t44; let s0h : Nat := __u3245
      let __t46 ← tsUshr32 xl 1; let __t47 ← tsU32Shl xh 31; let __t48 ← tsU32BitOr __t46 __t47
      let __t49 ← tsUshr32 xl 8; let __t50 ← tsU32Shl xh 24; let __t51 ← tsU32BitOr __t49 __t50
      let __t52 ← tsBitXor32 __t48 __t51; let __t53 ← tsUshr32 xl 7; let __t54 ← tsU32Shl xh 25
      let __t55 ← tsU32BitOr __t53 __t54; let __t56 ← tsBitXor32 __t52 __t55; let __u3257 ← tsU32 __t56; let s0l : Nat := __u3257
      let __t58 ← tsSub idx 2; let __el59 ← tsArrGet wHi __t58; let yh : Nat := __el59
      let __t60 ← tsSub idx 2; let __el61 ← tsArrGet wLo __t60; let yl : Nat := __el61
      let __t62 ← tsUshr32 yh 19; let __t63 ← tsU32Shl yl 13; let __t64 ← tsU32BitOr __t62 __t63
      let __t65 ← tsUshr32 yl 29; let __t66 ← tsU32Shl yh 3; let __t67 ← tsU32BitOr __t65 __t66
      let __t68 ← tsBitXor32 __t64 __t67; let __t69 ← tsUshr32 yh 6; let __t70 ← tsBitXor32 __t68 __t69
      let __u3271 ← tsU32 __t70; let s1h : Nat := __u3271
      let __t72 ← tsUshr32 yl 19; let __t73 ← tsU32Shl yh 13; let __t74 ← tsU32BitOr __t72 __t73
      let __t75 ← tsUshr32 yh 29; let __t76 ← tsU32Shl yl 3; let __t77 ← tsU32BitOr __t75 __t76
      let __t78 ← tsBitXor32 __t74 __t77; let __t79 ← tsUshr32 yl 6; let __t80 ← tsU32Shl yh 26
      let __t81 ← tsU32BitOr __t79 __t80; let __t82 ← tsBitXor32 __t78 __t81; let __u3283 ← tsU32 __t82; let s1l : Nat := __u3283
      let __t84 ← tsSub idx 7; let __el85 ← tsArrGet wLo __t84; let __t86 ← tsAdd s1l __el85
      let __t87 ← tsAdd __t86 s0l; let __t88 ← tsSub idx 16; let __el89 ← tsArrGet wLo __t88
      let __t90 ← tsAdd __t87 __el89; let loSum : Nat := __t90
      let __div91 ← tsDivFloor loSum 4294967296; let carry : Nat := __div91
      let __u3292 ← tsU32 loSum; let wLo := wLo ++ [__u3292]
      let __t93 ← tsSub idx 7; let __el94 ← tsArrGet wHi __t93; let __t95 ← tsAdd s1h __el94
      let __t96 ← tsAdd __t95 s0h; let __t97 ← tsSub idx 16; let __el98 ← tsArrGet wHi __t97
      let __t99 ← tsAdd __t96 __el98; let __t100 ← tsAdd __t99 carry; let __u32101 ← tsU32 __t100
      let wHi := wHi ++ [__u32101]; pure (wLo, wHi)) =
    .ok ((SHA512.scheduleStep wk).map fun x => (lo32 x).toNat, (SHA512.scheduleStep wk).map fun x => (hi32 x).toNat) := by
  dsimp only
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
      show t + 16 - 15 = t + 1 by omega, tsArrGet_map_hi wk (t + 1) (by omega), bind_ok,
      tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
      tsArrGet_map_lo wk (t + 1) (by omega), bind_ok]
  let x := wk[t + 1]!; let y := wk[t + 14]!; let w7 := wk[t + 9]!; let w16 := wk[t]!
  rw [tsUshr32_bv _ 1 (by decide), bind_ok, tsU32Shl_bv _ 31 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsUshr32_bv _ 8 (by decide), bind_ok, tsU32Shl_bv _ 24 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsBitXor32_bv, bind_ok, tsUshr32_bv _ 7 (by decide), bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok]
  rw [u64_rotr_lt32_hi x 1 (by decide) (by decide), u64_rotr_lt32_hi x 8 (by decide) (by decide),
      u64_ushr_lt32_hi x 7 (by decide), ← hi32_xor, ← hi32_xor]
  rw [tsUshr32_bv _ 1 (by decide), bind_ok, tsU32Shl_bv _ 31 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsUshr32_bv _ 8 (by decide), bind_ok, tsU32Shl_bv _ 24 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsBitXor32_bv, bind_ok, tsUshr32_bv _ 7 (by decide), bind_ok, tsU32Shl_bv _ 25 (by decide), bind_ok,
      tsU32BitOr_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok]
  rw [u64_rotr_lt32_lo x 1 (by decide) (by decide), u64_rotr_lt32_lo x 8 (by decide) (by decide),
      u64_ushr_lt32_lo x 7 (by decide) (by decide), ← lo32_xor, ← lo32_xor]
  rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
      show t + 16 - 2 = t + 14 by omega, tsArrGet_map_hi wk (t + 14) (by omega), bind_ok,
      tsSub_ok (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok,
      tsArrGet_map_lo wk (t + 14) (by omega), bind_ok]
  rw [tsUshr32_bv _ 19 (by decide), bind_ok, tsU32Shl_bv _ 13 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsUshr32_bv _ 29 (by decide), bind_ok, tsU32Shl_bv _ 3 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsBitXor32_bv, bind_ok, tsUshr32_bv _ 6 (by decide), bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok]
  rw [u64_rotr_lt32_hi y 19 (by decide) (by decide), u64_rotr_gt32_hi y 61 (by decide) (by decide),
      u64_ushr_lt32_hi y 6 (by decide), ← hi32_xor, ← hi32_xor]
  rw [tsUshr32_bv _ 19 (by decide), bind_ok, tsU32Shl_bv _ 13 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsUshr32_bv _ 29 (by decide), bind_ok, tsU32Shl_bv _ 3 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsBitXor32_bv, bind_ok, tsUshr32_bv _ 6 (by decide), bind_ok, tsU32Shl_bv _ 26 (by decide), bind_ok,
      tsU32BitOr_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok]
  rw [u64_rotr_lt32_lo y 19 (by decide) (by decide), u64_rotr_gt32_lo y 61 (by decide) (by decide),
      u64_ushr_lt32_lo y 6 (by decide) (by decide), ← lo32_xor, ← lo32_xor]
  rw [show x.rotateRight 1 ^^^ x.rotateRight 8 ^^^ x >>> 7 = SHA512.ssig0 x from rfl,
      show y.rotateRight 19 ^^^ y.rotateRight 61 ^^^ y >>> 6 = SHA512.ssig1 y from rfl]
  have b1 := (lo32 (SHA512.ssig1 y)).isLt; have b2 := (lo32 w7).isLt
  have b3 := (lo32 (SHA512.ssig0 x)).isLt; have b4 := (lo32 w16).isLt
  have c1 := (hi32 (SHA512.ssig1 y)).isLt; have c2 := (hi32 w7).isLt
  have c3 := (hi32 (SHA512.ssig0 x)).isLt; have c4 := (hi32 w16).isLt
  rw [bind_ok,
      show t + 16 - 7 = t + 9 by omega, tsArrGet_map_lo wk (t + 9) (by omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      bind_ok,
      show t + 16 - 16 = t by omega, tsArrGet_map_lo wk t (by omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add4_lo,
      bind_ok,
      tsArrGet_map_hi wk (t + 9) (by omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      bind_ok,
      tsArrGet_map_hi wk t (by omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add4_hi, pure_eq_ok]
  simp only [SHA512.scheduleStep, List.map_append, List.map_singleton, hlen]
  rw [show 16 + t - 2 = t + 14 by omega, show 16 + t - 7 = t + 9 by omega,
      show 16 + t - 15 = t + 1 by omega, show 16 + t - 16 = t by omega]

private theorem sha512_round_step_ok (w : List SHA512.Word) (hw_len : w.length = 80)
    (a b c d e f g h : SHA512.Word) (t : Nat) (ht : t < 80) :
    let wHi := w.map fun x => (hi32 x).toNat
    let wLo := w.map fun x => (lo32 x).toNat
    (do
      let __t118 ← tsUshr32 (hi32 e).toNat 14; let __t119 ← tsU32Shl (lo32 e).toNat 18; let __t120 ← tsU32BitOr __t118 __t119
      let __t121 ← tsUshr32 (hi32 e).toNat 18; let __t122 ← tsU32Shl (lo32 e).toNat 14; let __t123 ← tsU32BitOr __t121 __t122
      let __t124 ← tsBitXor32 __t120 __t123; let __t125 ← tsUshr32 (lo32 e).toNat 9; let __t126 ← tsU32Shl (hi32 e).toNat 23
      let __t127 ← tsU32BitOr __t125 __t126; let __t128 ← tsBitXor32 __t124 __t127; let __u32129 ← tsU32 __t128; let S1h : Nat := __u32129
      let __t130 ← tsUshr32 (lo32 e).toNat 14; let __t131 ← tsU32Shl (hi32 e).toNat 18; let __t132 ← tsU32BitOr __t130 __t131
      let __t133 ← tsUshr32 (lo32 e).toNat 18; let __t134 ← tsU32Shl (hi32 e).toNat 14; let __t135 ← tsU32BitOr __t133 __t134
      let __t136 ← tsBitXor32 __t132 __t135; let __t137 ← tsUshr32 (hi32 e).toNat 9; let __t138 ← tsU32Shl (lo32 e).toNat 23
      let __t139 ← tsU32BitOr __t137 __t138; let __t140 ← tsBitXor32 __t136 __t139; let __u32141 ← tsU32 __t140; let S1l : Nat := __u32141
      let __t142 ← tsBitAnd32 (hi32 e).toNat (hi32 f).toNat; let __not143 ← tsU32BitNot (hi32 e).toNat; let __u32144 ← tsU32 __not143
      let __t145 ← tsBitAnd32 __u32144 (hi32 g).toNat; let __t146 ← tsBitXor32 __t142 __t145; let __u32147 ← tsU32 __t146; let chh : Nat := __u32147
      let __t148 ← tsBitAnd32 (lo32 e).toNat (lo32 f).toNat; let __not149 ← tsU32BitNot (lo32 e).toNat; let __u32150 ← tsU32 __not149
      let __t151 ← tsBitAnd32 __u32150 (lo32 g).toNat; let __t152 ← tsBitXor32 __t148 __t151; let __u32153 ← tsU32 __t152; let chl : Nat := __u32153
      let __t154 ← tsAdd (lo32 h).toNat S1l; let __t155 ← tsAdd __t154 chl; let __el156 ← tsArrGet K512_LO t
      let __t157 ← tsAdd __t155 __el156; let __el158 ← tsArrGet wLo t; let __t159 ← tsAdd __t157 __el158; let t1lSum : Nat := __t159
      let __u32160 ← tsU32 t1lSum; let t1l : Nat := __u32160
      let __t161 ← tsAdd (hi32 h).toNat S1h; let __t162 ← tsAdd __t161 chh; let __el163 ← tsArrGet K512_HI t
      let __t164 ← tsAdd __t162 __el163; let __el165 ← tsArrGet wHi t; let __t166 ← tsAdd __t164 __el165
      let __div167 ← tsDivFloor t1lSum 4294967296; let __t168 ← tsAdd __t166 __div167; let __u32169 ← tsU32 __t168; let t1h : Nat := __u32169
      let __t170 ← tsUshr32 (hi32 a).toNat 28; let __t171 ← tsU32Shl (lo32 a).toNat 4; let __t172 ← tsU32BitOr __t170 __t171
      let __t173 ← tsUshr32 (lo32 a).toNat 2; let __t174 ← tsU32Shl (hi32 a).toNat 30; let __t175 ← tsU32BitOr __t173 __t174
      let __t176 ← tsBitXor32 __t172 __t175; let __t177 ← tsUshr32 (lo32 a).toNat 7; let __t178 ← tsU32Shl (hi32 a).toNat 25
      let __t179 ← tsU32BitOr __t177 __t178; let __t180 ← tsBitXor32 __t176 __t179; let __u32181 ← tsU32 __t180; let S0h : Nat := __u32181
      let __t182 ← tsUshr32 (lo32 a).toNat 28; let __t183 ← tsU32Shl (hi32 a).toNat 4; let __t184 ← tsU32BitOr __t182 __t183
      let __t185 ← tsUshr32 (hi32 a).toNat 2; let __t186 ← tsU32Shl (lo32 a).toNat 30; let __t187 ← tsU32BitOr __t185 __t186
      let __t188 ← tsBitXor32 __t184 __t187; let __t189 ← tsUshr32 (hi32 a).toNat 7; let __t190 ← tsU32Shl (lo32 a).toNat 25
      let __t191 ← tsU32BitOr __t189 __t190; let __t192 ← tsBitXor32 __t188 __t191; let __u32193 ← tsU32 __t192; let S0l : Nat := __u32193
      let __t194 ← tsBitAnd32 (hi32 a).toNat (hi32 b).toNat; let __t195 ← tsBitAnd32 (hi32 a).toNat (hi32 c).toNat
      let __t196 ← tsBitXor32 __t194 __t195; let __t197 ← tsBitAnd32 (hi32 b).toNat (hi32 c).toNat
      let __t198 ← tsBitXor32 __t196 __t197; let __u32199 ← tsU32 __t198; let majh : Nat := __u32199
      let __t200 ← tsBitAnd32 (lo32 a).toNat (lo32 b).toNat; let __t201 ← tsBitAnd32 (lo32 a).toNat (lo32 c).toNat
      let __t202 ← tsBitXor32 __t200 __t201; let __t203 ← tsBitAnd32 (lo32 b).toNat (lo32 c).toNat
      let __t204 ← tsBitXor32 __t202 __t203; let __u32205 ← tsU32 __t204; let majl : Nat := __u32205
      let __t206 ← tsAdd S0l majl; let t2lSum : Nat := __t206; let __u32207 ← tsU32 t2lSum; let t2l : Nat := __u32207
      let __t208 ← tsAdd S0h majh; let __div209 ← tsDivFloor t2lSum 4294967296; let __t210 ← tsAdd __t208 __div209
      let __u32211 ← tsU32 __t210; let t2h : Nat := __u32211
      let __t212 ← tsAdd (lo32 d).toNat t1l; let newElSum : Nat := __t212
      let __t213 ← tsAdd t1l t2l; let newAlSum : Nat := __t213
      let __u32214 ← tsU32 newElSum
      let __t215 ← tsAdd (hi32 d).toNat t1h; let __div216 ← tsDivFloor newElSum 4294967296
      let __t217 ← tsAdd __t215 __div216; let __u32218 ← tsU32 __t217
      let __u32219 ← tsU32 newAlSum
      let __t220 ← tsAdd t1h t2h; let __div221 ← tsDivFloor newAlSum 4294967296
      let __t222 ← tsAdd __t220 __div221; let __u32223 ← tsU32 __t222
      pure ((hi32 g).toNat, (lo32 g).toNat, (hi32 f).toNat, (lo32 f).toNat, (hi32 e).toNat, (lo32 e).toNat,
            __u32214, __u32218, (hi32 c).toNat, (lo32 c).toNat, (hi32 b).toNat, (lo32 b).toNat,
            (hi32 a).toNat, (lo32 a).toNat, __u32219, __u32223)) =
    .ok (let r := SHA512.round w (a, b, c, d, e, f, g, h) t
         ((hi32 r.2.2.2.2.2.2.2).toNat, (lo32 r.2.2.2.2.2.2.2).toNat,
          (hi32 r.2.2.2.2.2.2.1).toNat, (lo32 r.2.2.2.2.2.2.1).toNat,
          (hi32 r.2.2.2.2.2.1).toNat, (lo32 r.2.2.2.2.2.1).toNat,
          (lo32 r.2.2.2.2.1).toNat, (hi32 r.2.2.2.2.1).toNat,
          (hi32 r.2.2.2.1).toNat, (lo32 r.2.2.2.1).toNat,
          (hi32 r.2.2.1).toNat, (lo32 r.2.2.1).toNat,
          (hi32 r.2.1).toNat, (lo32 r.2.1).toNat,
          (lo32 r.1).toNat, (hi32 r.1).toNat)) := by
  dsimp only
  rw [tsUshr32_bv _ 14 (by decide), bind_ok, tsU32Shl_bv _ 18 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsUshr32_bv _ 18 (by decide), bind_ok, tsU32Shl_bv _ 14 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsBitXor32_bv, bind_ok, tsUshr32_bv _ 9 (by decide), bind_ok, tsU32Shl_bv _ 23 (by decide), bind_ok,
      tsU32BitOr_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok]
  rw [u64_rotr_lt32_hi e 14 (by decide) (by decide), u64_rotr_lt32_hi e 18 (by decide) (by decide),
      u64_rotr_gt32_hi e 41 (by decide) (by decide), ← hi32_xor, ← hi32_xor]
  rw [tsUshr32_bv _ 14 (by decide), bind_ok, tsU32Shl_bv _ 18 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsUshr32_bv _ 18 (by decide), bind_ok, tsU32Shl_bv _ 14 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsBitXor32_bv, bind_ok, tsUshr32_bv _ 9 (by decide), bind_ok, tsU32Shl_bv _ 23 (by decide), bind_ok,
      tsU32BitOr_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok]
  rw [u64_rotr_lt32_lo e 14 (by decide) (by decide), u64_rotr_lt32_lo e 18 (by decide) (by decide),
      u64_rotr_gt32_lo e 41 (by decide) (by decide), ← lo32_xor, ← lo32_xor]
  rw [tsBitAnd32_bv, bind_ok, tsU32BitNot_bv, bind_ok, tsU32_bv, bind_ok, tsBitAnd32_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
      ← hi32_and, ← hi32_not, ← hi32_and, ← hi32_xor]
  rw [tsBitAnd32_bv, bind_ok, tsU32BitNot_bv, bind_ok, tsU32_bv, bind_ok, tsBitAnd32_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
      ← lo32_and, ← lo32_not, ← lo32_and, ← lo32_xor]
  rw [show e.rotateRight 14 ^^^ e.rotateRight 18 ^^^ e.rotateRight 41 = SHA512.bsig1 e from rfl,
      show (e &&& f) ^^^ (~~~e &&& g) = SHA512.ch e f g from rfl]
  have hkl : tsArrGet K512_LO t = .ok (lo32 SHA512.K[t]!).toNat := by
    rw [K512_LO_eq]; exact tsArrGet_map_lo SHA512.K t (by simp [SHA512.K]; omega)
  have hkh : tsArrGet K512_HI t = .ok (hi32 SHA512.K[t]!).toNat := by
    rw [K512_HI_eq]; exact tsArrGet_map_hi SHA512.K t (by simp [SHA512.K]; omega)
  have hwl : tsArrGet (w.map fun x => (lo32 x).toNat) t = .ok (lo32 w[t]!).toNat := tsArrGet_map_lo w t (by omega)
  have hwh : tsArrGet (w.map fun x => (hi32 x).toNat) t = .ok (hi32 w[t]!).toNat := tsArrGet_map_hi w t (by omega)
  have l1 := (lo32 h).isLt; have l2 := (lo32 (SHA512.bsig1 e)).isLt; have l3 := (lo32 (SHA512.ch e f g)).isLt
  have l4 := (lo32 SHA512.K[t]!).isLt; have l5 := (lo32 w[t]!).isLt
  have u1 := (hi32 h).isLt; have u2 := (hi32 (SHA512.bsig1 e)).isLt; have u3 := (hi32 (SHA512.ch e f g)).isLt
  have u4 := (hi32 SHA512.K[t]!).isLt; have u5 := (hi32 w[t]!).isLt
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      hkl, bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      hwl, bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add5_lo,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      hkh, bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      hwh, bind_ok, tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add5_hi]
  let t1 := h + SHA512.bsig1 e + SHA512.ch e f g + SHA512.K[t]! + w[t]!
  rw [tsUshr32_bv _ 28 (by decide), bind_ok, tsU32Shl_bv _ 4 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsUshr32_bv _ 2 (by decide), bind_ok, tsU32Shl_bv _ 30 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsBitXor32_bv, bind_ok, tsUshr32_bv _ 7 (by decide), bind_ok, tsU32Shl_bv _ 25 (by decide), bind_ok,
      tsU32BitOr_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok]
  rw [u64_rotr_lt32_hi a 28 (by decide) (by decide), u64_rotr_gt32_hi a 34 (by decide) (by decide),
      u64_rotr_gt32_hi a 39 (by decide) (by decide), ← hi32_xor, ← hi32_xor]
  rw [tsUshr32_bv _ 28 (by decide), bind_ok, tsU32Shl_bv _ 4 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsUshr32_bv _ 2 (by decide), bind_ok, tsU32Shl_bv _ 30 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
      tsBitXor32_bv, bind_ok, tsUshr32_bv _ 7 (by decide), bind_ok, tsU32Shl_bv _ 25 (by decide), bind_ok,
      tsU32BitOr_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok]
  rw [u64_rotr_lt32_lo a 28 (by decide) (by decide), u64_rotr_gt32_lo a 34 (by decide) (by decide),
      u64_rotr_gt32_lo a 39 (by decide) (by decide), ← lo32_xor, ← lo32_xor]
  rw [tsBitAnd32_bv, bind_ok, tsBitAnd32_bv, bind_ok, tsBitXor32_bv, bind_ok, tsBitAnd32_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
      ← hi32_and, ← hi32_and, ← hi32_xor, ← hi32_and, ← hi32_xor]
  rw [tsBitAnd32_bv, bind_ok, tsBitAnd32_bv, bind_ok, tsBitXor32_bv, bind_ok, tsBitAnd32_bv, bind_ok, tsBitXor32_bv, bind_ok, tsU32_bv, bind_ok,
      ← lo32_and, ← lo32_and, ← lo32_xor, ← lo32_and, ← lo32_xor]
  rw [show a.rotateRight 28 ^^^ a.rotateRight 34 ^^^ a.rotateRight 39 = SHA512.bsig0 a from rfl,
      show (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) = SHA512.maj a b c from rfl]
  have s0l := (lo32 (SHA512.bsig0 a)).isLt; have mjl := (lo32 (SHA512.maj a b c)).isLt
  have s0h := (hi32 (SHA512.bsig0 a)).isLt; have mjh := (hi32 (SHA512.maj a b c)).isLt
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add2_lo,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add2_hi]
  let t2 := SHA512.bsig0 a + SHA512.maj a b c
  have dl := (lo32 d).isLt; have dh := (hi32 d).isLt
  have t1l' := (lo32 t1).isLt; have t1h' := (hi32 t1).isLt
  have t2l' := (lo32 t2).isLt; have t2h' := (hi32 t2).isLt
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add2_lo,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add2_hi,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add2_lo,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
      tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
      tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add2_hi, pure_eq_ok]
  rfl

theorem sha512Compress_correct (st : List SHA512.Word) (block : Spec.Bytes)
    (hst : st.length = 8) (hbl : block.length = 128) :
    sha512Compress (st.map fun x => (hi32 x).toNat) (st.map fun x => (lo32 x).toNat) block =
      .ok { hi := (SHA512.compress st block).map fun x => (hi32 x).toNat,
            lo := (SHA512.compress st block).map fun x => (lo32 x).toNat } := by
  unfold sha512Compress; dsimp only
  -- Step 1: 16 initial 64-bit words
  have hw0 : tsForRange 16 ([], []) (fun (wHi, wLo) i => do
      let __t1 ← tsMul 8 i; let j : Nat := __t1
      let __el2 ← tsBytesGet block j; let __t3 ← tsU32Shl __el2 24
      let __t4 ← tsAdd j 1; let __el5 ← tsBytesGet block __t4; let __t6 ← tsU32Shl __el5 16
      let __t7 ← tsU32BitOr __t3 __t6; let __t8 ← tsAdd j 2; let __el9 ← tsBytesGet block __t8
      let __t10 ← tsU32Shl __el9 8; let __t11 ← tsU32BitOr __t7 __t10
      let __t12 ← tsAdd j 3; let __el13 ← tsBytesGet block __t12
      let __t14 ← tsU32BitOr __t11 __el13; let __u3215 ← tsU32 __t14; let wHi := wHi ++ [__u3215]
      let __t16 ← tsAdd j 4; let __el17 ← tsBytesGet block __t16; let __t18 ← tsU32Shl __el17 24
      let __t19 ← tsAdd j 5; let __el20 ← tsBytesGet block __t19; let __t21 ← tsU32Shl __el20 16
      let __t22 ← tsU32BitOr __t18 __t21; let __t23 ← tsAdd j 6; let __el24 ← tsBytesGet block __t23
      let __t25 ← tsU32Shl __el24 8; let __t26 ← tsU32BitOr __t22 __t25
      let __t27 ← tsAdd j 7; let __el28 ← tsBytesGet block __t27
      let __t29 ← tsU32BitOr __t26 __el28; let __u3230 ← tsU32 __t29; let wLo := wLo ++ [__u3230]
      pure (wHi, wLo)) =
      .ok ((SHA512.blockWords block).map fun x => (hi32 x).toNat, (SHA512.blockWords block).map fun x => (lo32 x).toNat) := by
    let pStep (acc : List Nat × List Nat) (i : Nat) : List Nat × List Nat :=
      (acc.1 ++ [(hi32 (SHA512.word block (8 * i))).toNat], acc.2 ++ [(lo32 (SHA512.word block (8 * i))).toNat])
    have hfold : ∀ k, (List.range k).foldl pStep ([], []) =
        ((List.range k).map fun i => (hi32 (SHA512.word block (8 * i))).toNat,
         (List.range k).map fun i => (lo32 (SHA512.word block (8 * i))).toNat) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; simp [pStep]
    have hbw : ((SHA512.blockWords block).map fun x => (hi32 x).toNat,
                (SHA512.blockWords block).map fun x => (lo32 x).toNat) = (List.range 16).foldl pStep ([], []) := by
      rw [hfold 16]; simp [SHA512.blockWords, List.map_map, Function.comp]
    rw [hbw]
    apply tsForRange_eq_foldl _ pStep 16 _ (by unfold MAX_SAFE_INT; omega)
    intro i acc hi _
    rcases acc with ⟨wHi, wLo⟩
    dsimp only
    rw [tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
    have hpack : ∀ (k : Nat) (hk : k < block.length),
        (block[k]'hk).toNat = ((block[k]'hk).zeroExtend 32).toNat := by
      intro k hk; have := (block[k]'hk).isLt; simp [Nat.mod_eq_of_lt (show (block[k]'hk).toNat < 2 ^ 32 by omega)]
    rw [tsBytesGet_ok (by omega), bind_ok, hpack (8 * i) (by omega), tsU32Shl_bv _ 24 (by decide), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok, hpack (8 * i + 1) (by omega),
        tsU32Shl_bv _ 16 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok, hpack (8 * i + 2) (by omega),
        tsU32Shl_bv _ 8 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok, hpack (8 * i + 3) (by omega),
        tsU32BitOr_bv, bind_ok, tsU32_bv, bind_ok, bv32_concat4]
    rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok, hpack (8 * i + 4) (by omega),
        tsU32Shl_bv _ 24 (by decide), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok, hpack (8 * i + 5) (by omega),
        tsU32Shl_bv _ 16 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok, hpack (8 * i + 6) (by omega),
        tsU32Shl_bv _ 8 (by decide), bind_ok, tsU32BitOr_bv, bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok, tsBytesGet_ok (by omega), bind_ok,
        show (block[8 * i + 7]'(by omega)).toNat = ((block[8 * i + 7]'(by omega)).zeroExtend 32).toNat from by
          have := (block[8 * i + 7]'(by omega)).isLt; simp [Nat.mod_eq_of_lt (show (block[8 * i + 7]'(by omega)).toNat < 2 ^ 32 by omega)],
        tsU32BitOr_bv, bind_ok, tsU32_bv, bind_ok, bv32_concat4, pure_eq_ok]
    simp only [pStep, SHA512.word]
    rw [getElem!_pos block (8 * i) (by omega), getElem!_pos block (8 * i + 1) (by omega),
        getElem!_pos block (8 * i + 2) (by omega), getElem!_pos block (8 * i + 3) (by omega),
        getElem!_pos block (8 * i + 4) (by omega), getElem!_pos block (8 * i + 5) (by omega),
        getElem!_pos block (8 * i + 6) (by omega), getElem!_pos block (8 * i + 7) (by omega),
        hi32_concat8, lo32_concat8]
  erw [hw0]; rw [bind_ok]
  -- Step 2: 64 schedule steps
  let schedK (k : Nat) := (List.range k).foldl (fun w _ => SHA512.scheduleStep w) (SHA512.blockWords block)
  have hsched_eq : SHA512.schedule block = schedK 64 := nat_repeat_eq_foldl SHA512.scheduleStep 64 (SHA512.blockWords block)
  have hw_sched : tsForRange 64 ((SHA512.blockWords block).map fun x => (lo32 x).toNat, (SHA512.blockWords block).map fun x => (hi32 x).toNat)
      (fun (wLo, wHi) t => do
        let __t31 ← tsAdd t 16; let idx : Nat := __t31
        let __t32 ← tsSub idx 15; let __el33 ← tsArrGet wHi __t32; let xh : Nat := __el33
        let __t34 ← tsSub idx 15; let __el35 ← tsArrGet wLo __t34; let xl : Nat := __el35
        let __t36 ← tsUshr32 xh 1; let __t37 ← tsU32Shl xl 31; let __t38 ← tsU32BitOr __t36 __t37
        let __t39 ← tsUshr32 xh 8; let __t40 ← tsU32Shl xl 24; let __t41 ← tsU32BitOr __t39 __t40
        let __t42 ← tsBitXor32 __t38 __t41; let __t43 ← tsUshr32 xh 7; let __t44 ← tsBitXor32 __t42 __t43
        let __u3245 ← tsU32 __t44; let s0h : Nat := __u3245
        let __t46 ← tsUshr32 xl 1; let __t47 ← tsU32Shl xh 31; let __t48 ← tsU32BitOr __t46 __t47
        let __t49 ← tsUshr32 xl 8; let __t50 ← tsU32Shl xh 24; let __t51 ← tsU32BitOr __t49 __t50
        let __t52 ← tsBitXor32 __t48 __t51; let __t53 ← tsUshr32 xl 7; let __t54 ← tsU32Shl xh 25
        let __t55 ← tsU32BitOr __t53 __t54; let __t56 ← tsBitXor32 __t52 __t55; let __u3257 ← tsU32 __t56; let s0l : Nat := __u3257
        let __t58 ← tsSub idx 2; let __el59 ← tsArrGet wHi __t58; let yh : Nat := __el59
        let __t60 ← tsSub idx 2; let __el61 ← tsArrGet wLo __t60; let yl : Nat := __el61
        let __t62 ← tsUshr32 yh 19; let __t63 ← tsU32Shl yl 13; let __t64 ← tsU32BitOr __t62 __t63
        let __t65 ← tsUshr32 yl 29; let __t66 ← tsU32Shl yh 3; let __t67 ← tsU32BitOr __t65 __t66
        let __t68 ← tsBitXor32 __t64 __t67; let __t69 ← tsUshr32 yh 6; let __t70 ← tsBitXor32 __t68 __t69
        let __u3271 ← tsU32 __t70; let s1h : Nat := __u3271
        let __t72 ← tsUshr32 yl 19; let __t73 ← tsU32Shl yh 13; let __t74 ← tsU32BitOr __t72 __t73
        let __t75 ← tsUshr32 yh 29; let __t76 ← tsU32Shl yl 3; let __t77 ← tsU32BitOr __t75 __t76
        let __t78 ← tsBitXor32 __t74 __t77; let __t79 ← tsUshr32 yl 6; let __t80 ← tsU32Shl yh 26
        let __t81 ← tsU32BitOr __t79 __t80; let __t82 ← tsBitXor32 __t78 __t81; let __u3283 ← tsU32 __t82; let s1l : Nat := __u3283
        let __t84 ← tsSub idx 7; let __el85 ← tsArrGet wLo __t84; let __t86 ← tsAdd s1l __el85
        let __t87 ← tsAdd __t86 s0l; let __t88 ← tsSub idx 16; let __el89 ← tsArrGet wLo __t88
        let __t90 ← tsAdd __t87 __el89; let loSum : Nat := __t90
        let __div91 ← tsDivFloor loSum 4294967296; let carry : Nat := __div91
        let __u3292 ← tsU32 loSum; let wLo := wLo ++ [__u3292]
        let __t93 ← tsSub idx 7; let __el94 ← tsArrGet wHi __t93; let __t95 ← tsAdd s1h __el94
        let __t96 ← tsAdd __t95 s0h; let __t97 ← tsSub idx 16; let __el98 ← tsArrGet wHi __t97
        let __t99 ← tsAdd __t96 __el98; let __t100 ← tsAdd __t99 carry; let __u32101 ← tsU32 __t100
        let wHi := wHi ++ [__u32101]; pure (wLo, wHi)) =
      .ok ((SHA512.schedule block).map fun x => (lo32 x).toNat, (SHA512.schedule block).map fun x => (hi32 x).toNat) := by
    let pSched (p : List Nat × List Nat) (t : Nat) : List Nat × List Nat :=
      ((schedK (t + 1)).map fun x => (lo32 x).toNat, (schedK (t + 1)).map fun x => (hi32 x).toNat)
    have hfold : ∀ k, (List.range k).foldl pSched
        ((SHA512.blockWords block).map fun x => (lo32 x).toNat, (SHA512.blockWords block).map fun x => (hi32 x).toNat) =
        ((schedK k).map fun x => (lo32 x).toNat, (schedK k).map fun x => (hi32 x).toNat) := by
      intro k; cases k with
      | zero => rfl
      | succ k => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsched_eq, ← hfold 64]
    refine tsForRange_eq_foldl _ pSched 64 _ (by unfold MAX_SAFE_INT; omega) ?_
    intro t s ht hs; rw [hfold t] at hs; subst hs
    have hlen : (schedK t).length = 16 + t := schedule512_prefix_len _ (by simp [SHA512.blockWords]) t
    dsimp only
    rw [sha512_sched_step_ok (schedK t) t ht hlen]
    simp [pSched, schedK, List.range_succ, List.foldl_append]
  erw [hw_sched]; rw [bind_ok]
  -- Step 3: load ah..hl
  rw [tsArrGet_map_hi st 0 (by omega), bind_ok, tsArrGet_map_lo st 0 (by omega), bind_ok,
      tsArrGet_map_hi st 1 (by omega), bind_ok, tsArrGet_map_lo st 1 (by omega), bind_ok,
      tsArrGet_map_hi st 2 (by omega), bind_ok, tsArrGet_map_lo st 2 (by omega), bind_ok,
      tsArrGet_map_hi st 3 (by omega), bind_ok, tsArrGet_map_lo st 3 (by omega), bind_ok,
      tsArrGet_map_hi st 4 (by omega), bind_ok, tsArrGet_map_lo st 4 (by omega), bind_ok,
      tsArrGet_map_hi st 5 (by omega), bind_ok, tsArrGet_map_lo st 5 (by omega), bind_ok,
      tsArrGet_map_hi st 6 (by omega), bind_ok, tsArrGet_map_lo st 6 (by omega), bind_ok,
      tsArrGet_map_hi st 7 (by omega), bind_ok, tsArrGet_map_lo st 7 (by omega), bind_ok]
  -- Step 4: 80 rounds
  let w := SHA512.schedule block
  have hw_len : w.length = 80 := by rw [show w = schedK 64 from hsched_eq]; exact schedule512_prefix_len _ (by simp [SHA512.blockWords]) 64
  let toTup (r : SHA512.State) :=
    ((hi32 r.2.2.2.2.2.2.2).toNat, (lo32 r.2.2.2.2.2.2.2).toNat,
     (hi32 r.2.2.2.2.2.2.1).toNat, (lo32 r.2.2.2.2.2.2.1).toNat,
     (hi32 r.2.2.2.2.2.1).toNat, (lo32 r.2.2.2.2.2.1).toNat,
     (lo32 r.2.2.2.2.1).toNat, (hi32 r.2.2.2.2.1).toNat,
     (hi32 r.2.2.2.1).toNat, (lo32 r.2.2.2.1).toNat,
     (hi32 r.2.2.1).toNat, (lo32 r.2.2.1).toNat,
     (hi32 r.2.1).toNat, (lo32 r.2.1).toNat,
     (lo32 r.1).toNat, (hi32 r.1).toNat)
  let initR : SHA512.State := (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)
  let roundK (k : Nat) := (List.range k).foldl (SHA512.round w) initR
  have hrounds : tsForRange 80 (toTup initR)
      (fun (hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah) t => do
        let __t118 ← tsUshr32 eh 14; let __t119 ← tsU32Shl el 18; let __t120 ← tsU32BitOr __t118 __t119
        let __t121 ← tsUshr32 eh 18; let __t122 ← tsU32Shl el 14; let __t123 ← tsU32BitOr __t121 __t122
        let __t124 ← tsBitXor32 __t120 __t123; let __t125 ← tsUshr32 el 9; let __t126 ← tsU32Shl eh 23
        let __t127 ← tsU32BitOr __t125 __t126; let __t128 ← tsBitXor32 __t124 __t127; let __u32129 ← tsU32 __t128; let S1h : Nat := __u32129
        let __t130 ← tsUshr32 el 14; let __t131 ← tsU32Shl eh 18; let __t132 ← tsU32BitOr __t130 __t131
        let __t133 ← tsUshr32 el 18; let __t134 ← tsU32Shl eh 14; let __t135 ← tsU32BitOr __t133 __t134
        let __t136 ← tsBitXor32 __t132 __t135; let __t137 ← tsUshr32 eh 9; let __t138 ← tsU32Shl el 23
        let __t139 ← tsU32BitOr __t137 __t138; let __t140 ← tsBitXor32 __t136 __t139; let __u32141 ← tsU32 __t140; let S1l : Nat := __u32141
        let __t142 ← tsBitAnd32 eh fh; let __not143 ← tsU32BitNot eh; let __u32144 ← tsU32 __not143
        let __t145 ← tsBitAnd32 __u32144 gh; let __t146 ← tsBitXor32 __t142 __t145; let __u32147 ← tsU32 __t146; let chh : Nat := __u32147
        let __t148 ← tsBitAnd32 el fl; let __not149 ← tsU32BitNot el; let __u32150 ← tsU32 __not149
        let __t151 ← tsBitAnd32 __u32150 gl; let __t152 ← tsBitXor32 __t148 __t151; let __u32153 ← tsU32 __t152; let chl : Nat := __u32153
        let __t154 ← tsAdd hl S1l; let __t155 ← tsAdd __t154 chl; let __el156 ← tsArrGet K512_LO t
        let __t157 ← tsAdd __t155 __el156; let __el158 ← tsArrGet (w.map fun x => (lo32 x).toNat) t
        let __t159 ← tsAdd __t157 __el158; let t1lSum : Nat := __t159; let __u32160 ← tsU32 t1lSum; let t1l : Nat := __u32160
        let __t161 ← tsAdd hh S1h; let __t162 ← tsAdd __t161 chh; let __el163 ← tsArrGet K512_HI t
        let __t164 ← tsAdd __t162 __el163; let __el165 ← tsArrGet (w.map fun x => (hi32 x).toNat) t
        let __t166 ← tsAdd __t164 __el165; let __div167 ← tsDivFloor t1lSum 4294967296
        let __t168 ← tsAdd __t166 __div167; let __u32169 ← tsU32 __t168; let t1h : Nat := __u32169
        let __t170 ← tsUshr32 ah 28; let __t171 ← tsU32Shl al 4; let __t172 ← tsU32BitOr __t170 __t171
        let __t173 ← tsUshr32 al 2; let __t174 ← tsU32Shl ah 30; let __t175 ← tsU32BitOr __t173 __t174
        let __t176 ← tsBitXor32 __t172 __t175; let __t177 ← tsUshr32 al 7; let __t178 ← tsU32Shl ah 25
        let __t179 ← tsU32BitOr __t177 __t178; let __t180 ← tsBitXor32 __t176 __t179; let __u32181 ← tsU32 __t180; let S0h : Nat := __u32181
        let __t182 ← tsUshr32 al 28; let __t183 ← tsU32Shl ah 4; let __t184 ← tsU32BitOr __t182 __t183
        let __t185 ← tsUshr32 ah 2; let __t186 ← tsU32Shl al 30; let __t187 ← tsU32BitOr __t185 __t186
        let __t188 ← tsBitXor32 __t184 __t187; let __t189 ← tsUshr32 ah 7; let __t190 ← tsU32Shl al 25
        let __t191 ← tsU32BitOr __t189 __t190; let __t192 ← tsBitXor32 __t188 __t191; let __u32193 ← tsU32 __t192; let S0l : Nat := __u32193
        let __t194 ← tsBitAnd32 ah bh; let __t195 ← tsBitAnd32 ah ch; let __t196 ← tsBitXor32 __t194 __t195
        let __t197 ← tsBitAnd32 bh ch; let __t198 ← tsBitXor32 __t196 __t197; let __u32199 ← tsU32 __t198; let majh : Nat := __u32199
        let __t200 ← tsBitAnd32 al bl; let __t201 ← tsBitAnd32 al cl; let __t202 ← tsBitXor32 __t200 __t201
        let __t203 ← tsBitAnd32 bl cl; let __t204 ← tsBitXor32 __t202 __t203; let __u32205 ← tsU32 __t204; let majl : Nat := __u32205
        let __t206 ← tsAdd S0l majl; let t2lSum : Nat := __t206; let __u32207 ← tsU32 t2lSum; let t2l : Nat := __u32207
        let __t208 ← tsAdd S0h majh; let __div209 ← tsDivFloor t2lSum 4294967296; let __t210 ← tsAdd __t208 __div209
        let __u32211 ← tsU32 __t210; let t2h : Nat := __u32211
        let __t212 ← tsAdd dl t1l; let newElSum : Nat := __t212; let __t213 ← tsAdd t1l t2l; let newAlSum : Nat := __t213
        let hh := gh; let hl := gl; let gh := fh; let gl := fl; let fh := eh; let fl := el
        let __u32214 ← tsU32 newElSum; let el := __u32214
        let __t215 ← tsAdd dh t1h; let __div216 ← tsDivFloor newElSum 4294967296; let __t217 ← tsAdd __t215 __div216
        let __u32218 ← tsU32 __t217; let eh := __u32218
        let dh := ch; let dl := cl; let ch := bh; let cl := bl; let bh := ah; let bl := al
        let __u32219 ← tsU32 newAlSum; let al := __u32219
        let __t220 ← tsAdd t1h t2h; let __div221 ← tsDivFloor newAlSum 4294967296; let __t222 ← tsAdd __t220 __div221
        let __u32223 ← tsU32 __t222; let ah := __u32223
        pure (hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah)) =
      .ok (toTup (roundK 80)) := by
    let pStep (_ : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) (t : Nat) := toTup (roundK (t + 1))
    have hfold : ∀ k, (List.range k).foldl pStep (toTup initR) = toTup (roundK k) := by
      intro k; cases k with
      | zero => rfl
      | succ k => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← hfold 80]
    refine tsForRange_eq_foldl _ pStep 80 _ (by unfold MAX_SAFE_INT; omega) ?_
    intro t s ht hs; rw [hfold t] at hs
    generalize hrk : roundK t = prev at hs
    rcases prev with ⟨a, b, c, d, e, f, g, h⟩; subst hs
    dsimp only
    rw [sha512_round_step_ok w hw_len a b c d e f g h t ht]
    simp [pStep, roundK, List.range_succ, List.foldl_append, hrk, toTup]
  dsimp only [toTup, initR, w] at hrounds
  rw [hrounds, bind_ok]
  -- Step 5: final 8 additions
  dsimp only
  unfold SHA512.compress; dsimp only
  generalize hfin : roundK 80 = fin
  rcases fin with ⟨a, b, c, d, e, f, g, h⟩
  have hfin' : List.foldl (SHA512.round (SHA512.schedule block)) (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!) (List.range 80) =
      (a, b, c, d, e, f, g, h) := hfin
  rw [hfin']
  let addW : List SHA512.Word := [a, b, c, d, e, f, g, h]
  let resW : List SHA512.Word := [st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d, st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h]
  have haddLoop : tsForRange 8 ([], []) (fun (outLo, outHi) i => do
      let __el224 ← tsArrGet (st.map fun x => (lo32 x).toNat) i
      let __el225 ← tsArrGet (addW.map fun x => (lo32 x).toNat) i
      let __t226 ← tsAdd __el224 __el225; let s : Nat := __t226
      let __u32227 ← tsU32 s; let outLo := outLo ++ [__u32227]
      let __el228 ← tsArrGet (st.map fun x => (hi32 x).toNat) i
      let __el229 ← tsArrGet (addW.map fun x => (hi32 x).toNat) i
      let __t230 ← tsAdd __el228 __el229; let __div231 ← tsDivFloor s 4294967296
      let __t232 ← tsAdd __t230 __div231; let __u32233 ← tsU32 __t232
      let outHi := outHi ++ [__u32233]; pure (outLo, outHi)) =
      .ok (resW.map fun x => (lo32 x).toNat, resW.map fun x => (hi32 x).toNat) := by
    let pAdd (acc : List Nat × List Nat) (i : Nat) :=
      (acc.1 ++ [(lo32 (st[i]! + addW[i]!)).toNat], acc.2 ++ [(hi32 (st[i]! + addW[i]!)).toNat])
    have hfold : ∀ k, (List.range k).foldl pAdd ([], []) =
        ((List.range k).map fun i => (lo32 (st[i]! + addW[i]!)).toNat,
         (List.range k).map fun i => (hi32 (st[i]! + addW[i]!)).toNat) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; simp [pAdd]
    have hres : (resW.map fun x => (lo32 x).toNat, resW.map fun x => (hi32 x).toNat) = (List.range 8).foldl pAdd ([], []) := by
      rw [hfold 8]; rfl
    rw [hres]
    apply tsForRange_eq_foldl _ pAdd 8 _ (by unfold MAX_SAFE_INT; omega)
    intro i acc hi _
    rcases acc with ⟨oL, oH⟩
    dsimp only
    have hl1 := (lo32 st[i]!).isLt; have hl2 := (lo32 addW[i]!).isLt
    have hh1 := (hi32 st[i]!).isLt; have hh2 := (hi32 addW[i]!).isLt
    rw [tsArrGet_map_lo st i (by omega), bind_ok, tsArrGet_map_lo addW i (by simp [addW]; omega), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
        tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add2_lo,
        tsArrGet_map_hi st i (by omega), bind_ok, tsArrGet_map_hi addW i (by simp [addW]; omega), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
        tsDivFloor_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok,
        tsAdd_ok (by unfold MAX_SAFE_INT; omega), bind_ok,
        tsU32_ok (by unfold MAX_SAFE_INT; omega), bind_ok, u64_add2_hi, pure_eq_ok]
  erw [haddLoop]; rw [bind_ok, pure_eq_ok]

private theorem sha512_pad_len_mod (msg : Spec.Bytes) :
    (SHA512.pad msg).length % 128 = 0 ∧ (SHA512.pad msg).length ≤ msg.length + 144 := by
  unfold SHA512.pad
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, Spec.toByte, List.length_map, List.length_range]
  omega

private theorem sha512_compress_len (st : List SHA512.Word) (b : Spec.Bytes) : (SHA512.compress st b).length = 8 := by
  simp only [SHA512.compress]; generalize List.foldl (SHA512.round _) _ _ = r; rcases r with ⟨a, b, c, d, e, f, g, h⟩; rfl

theorem sha512Core_correct (msg : Spec.Bytes) (hmsg : msg.length ≤ 2 ^ 49) :
    sha512Core msg = .ok (Spec.sha512 msg) := by
  unfold sha512Core SHA512.sha512
  rw [sha512Pad_correct msg hmsg, bind_ok]; dsimp only
  generalize hp_eq : SHA512.pad msg = p
  have ⟨hp_mod, hp_le⟩ := hp_eq ▸ sha512_pad_len_mod msg
  have hp_safe : p.length ≤ MAX_SAFE_INT := by unfold MAX_SAFE_INT; omega
  rw [tsBytesLen_ok hp_safe, bind_ok, tsDivFloor_ok hp_safe (by unfold MAX_SAFE_INT; omega) (by decide), bind_ok]
  let specFold (k : Nat) := (List.range k).foldl (fun st j => SHA512.compress st (SHA512.blockAt p j)) SHA512.H0
  have hfold_len : ∀ k, (specFold k).length = 8 := by
    intro k; induction k with
    | zero => rfl
    | succ k _ => simp only [specFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact sha512_compress_len _ _
  have hloop : tsForRange (p.length / 128) (H512_HI, H512_LO) (fun (stHi, stLo) k => do
      let __t4 ← tsMul 128 k; let __t5 ← tsMul 128 k; let __t6 ← tsAdd __t5 128
      let __r7 ← tsBytesSlice p __t4 __t6; let __r8 ← sha512Compress stHi stLo __r7
      let nxt : U64State := __r8; pure (nxt.hi, nxt.lo)) =
      .ok ((specFold (p.length / 128)).map fun x => (hi32 x).toNat, (specFold (p.length / 128)).map fun x => (lo32 x).toNat) := by
    rw [H512_HI_eq, H512_LO_eq]
    let pStep (_ : List Nat × List Nat) (k : Nat) :=
      ((specFold (k + 1)).map fun x => (hi32 x).toNat, (specFold (k + 1)).map fun x => (lo32 x).toNat)
    have hfold : ∀ k, (List.range k).foldl pStep
        (SHA512.H0.map fun x => (hi32 x).toNat, SHA512.H0.map fun x => (lo32 x).toNat) =
        ((specFold k).map fun x => (hi32 x).toNat, (specFold k).map fun x => (lo32 x).toNat) := by
      intro k; cases k with
      | zero => rfl
      | succ k => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← hfold (p.length / 128)]
    refine tsForRange_eq_foldl _ pStep (p.length / 128) _ (by unfold MAX_SAFE_INT; omega) ?_
    intro k s hk hs; rw [hfold k] at hs; subst hs
    have hmul : tsMul 128 k = .ok (128 * k) := tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega)
    have hadd : tsAdd (128 * k) 128 = .ok (128 * k + 128) := tsAdd_ok (by unfold MAX_SAFE_INT; omega)
    have hslice : tsBytesSlice p (128 * k) (128 * k + 128) = .ok (SHA512.blockAt p k) := by
      unfold tsBytesSlice SHA512.blockAt
      simp [show 128 * k ≤ 128 * k + 128 ∧ 128 * k + 128 ≤ p.length ∧ 128 * k + 128 ≤ MAX_SAFE_INT by unfold MAX_SAFE_INT; omega]
    have hbl_len : (SHA512.blockAt p k).length = 128 := by simp [SHA512.blockAt]; omega
    dsimp only
    rw [hmul, bind_ok, bind_ok, hadd, bind_ok, hslice, bind_ok,
        sha512Compress_correct (specFold k) (SHA512.blockAt p k) (hfold_len k) hbl_len, bind_ok, pure_eq_ok]
    simp [pStep, specFold, List.range_succ, List.foldl_append]
  erw [hloop]; rw [bind_ok]
  let finSt := specFold (p.length / 128)
  have hfin_len : finSt.length = 8 := hfold_len _
  rw [tsMapRange_eq_map _ (fun i => Spec.toByte (finSt[i]!).toNat 8) 8 (by unfold MAX_SAFE_INT; omega)]
  · rw [bind_ok]; simp only [tsBytesConcat]; congr 1
    have hrange8 : finSt = (List.range 8).map (fun i => finSt[i]!) := by
      apply List.ext_getElem
      · simp [hfin_len]
      · intro i hi1 _; simp only [List.getElem_map, List.getElem_range]; rw [getElem!_pos finSt i hi1]
    have h1 : finSt.flatMap (fun w => Spec.toByte w.toNat 8) = ((List.range 8).map (fun i => finSt[i]!)).flatMap (fun w => Spec.toByte w.toNat 8) :=
      congrArg (List.flatMap _) hrange8
    rw [h1]; simp [List.flatMap, List.map_map]; rfl
  · intro i hi
    rw [tsArrGet_map_hi finSt i (by omega), bind_ok, tsArrGet_map_lo finSt i (by omega), bind_ok]
    let x := finSt[i]!
    have hh := (hi32 x).isLt; have hl := (lo32 x).isLt
    have shr_lt : ∀ (v : BitVec 32) (s : Nat), v.toNat >>> s < U32_LIMIT := fun v s => by
      have := v.isLt; have := Nat.div_le_self v.toNat (2 ^ s); rw [Nat.shiftRight_eq_div_pow]; unfold U32_LIMIT; omega
    rw [tsUshr32_ok (u32_lt _) (by decide), bind_ok, tsBitAnd32_ok (shr_lt _ 24) (by unfold U32_LIMIT; omega), bind_ok,
        tsUshr32_ok (u32_lt _) (by decide), bind_ok, tsBitAnd32_ok (shr_lt _ 16) (by unfold U32_LIMIT; omega), bind_ok,
        tsUshr32_ok (u32_lt _) (by decide), bind_ok, tsBitAnd32_ok (shr_lt _ 8) (by unfold U32_LIMIT; omega), bind_ok,
        tsBitAnd32_ok (u32_lt _) (by unfold U32_LIMIT; omega), bind_ok,
        tsUshr32_ok (u32_lt _) (by decide), bind_ok, tsBitAnd32_ok (shr_lt _ 24) (by unfold U32_LIMIT; omega), bind_ok,
        tsUshr32_ok (u32_lt _) (by decide), bind_ok, tsBitAnd32_ok (shr_lt _ 16) (by unfold U32_LIMIT; omega), bind_ok,
        tsUshr32_ok (u32_lt _) (by decide), bind_ok, tsBitAnd32_ok (shr_lt _ 8) (by unfold U32_LIMIT; omega), bind_ok,
        tsBitAnd32_ok (u32_lt _) (by unfold U32_LIMIT; omega), bind_ok]
    have hbyte : ∀ z, z &&& 255 < 256 := fun z => by rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; exact Nat.mod_lt _ (by decide)
    simp only [tsBytesFromNums, List.all_cons, List.all_nil, Bool.and_true,
               decide_eq_true (hbyte _), ↓reduceIte, List.map_cons, List.map_nil]
    exact congrArg Except.ok (word64_to_bytes x)

theorem hmacSha512Core_correct (key msg : Spec.Bytes) (hk : key.length ≤ 2 ^ 48) (hm : msg.length ≤ 2 ^ 48) :
    hmacSha512Core key msg = .ok (Spec.hmacSha512 key msg) := by
  unfold hmacSha512Core Spec.hmacSha512
  rw [tsBytesLen_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
  have hbody : ∀ (k : Spec.Bytes), k.length ≤ 128 →
      (do
        let ipadNums ← tsMapRange 128 (fun i => do
          let __len4 ← tsBytesLen k
          let __ite6 ← if (i < __len4) then (do let __el5 ← tsBytesGet k i; pure __el5) else (pure 0)
          let b : Nat := __ite6; let __t7 ← tsBitXor32 b 54; pure __t7)
        let __r8 ← tsBytesFromNums ipadNums; let __r9 ← tsBytesConcat [__r8, msg]
        let __r10 ← sha512Core __r9; let inner : CoreTS.Bytes := __r10
        let opadNums ← tsMapRange 128 (fun i => do
          let __len11 ← tsBytesLen k
          let __ite13 ← if (i < __len11) then (do let __el12 ← tsBytesGet k i; pure __el12) else (pure 0)
          let b : Nat := __ite13; let __t14 ← tsBitXor32 b 92; pure __t14)
        let __r15 ← tsBytesFromNums opadNums; let __r16 ← tsBytesConcat [__r15, inner]
        let __r17 ← sha512Core __r16; pure __r17) =
      .ok (let k0 := k ++ List.replicate (128 - k.length) 0#8
           Spec.sha512 (k0.map (· ^^^ 0x5c#8) ++ Spec.sha512 (k0.map (· ^^^ 0x36#8) ++ msg))) := by
    intro k hk_le
    have hmk : ∀ (c : Nat), c < 256 →
        tsMapRange 128 (fun i => do
          let __len ← tsBytesLen k
          let __ite ← if (i < __len) then (do let __el ← tsBytesGet k i; pure __el) else (pure 0)
          let b : Nat := __ite; let __t ← tsBitXor32 b c; pure __t) =
        .ok ((List.range 128).map fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c) := by
      intro c hc; apply tsMapRange_eq_map _ _ 128 (by unfold MAX_SAFE_INT; omega); intro i _
      rw [tsBytesLen_ok (by unfold MAX_SAFE_INT; omega), bind_ok]; dsimp only
      by_cases hlt : i < k.length
      · simp only [hlt, ↓reduceIte, tsBytesGet_ok hlt, bind_ok]; rw [getElem!_pos k i hlt]
        exact tsBitXor32_ok (by have := (k[i]'hlt).isLt; unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega)
      · simp only [hlt, ↓reduceIte, pure_eq_ok, bind_ok]
        exact tsBitXor32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega)
    have hfrom : ∀ (c : BitVec 8),
        tsBytesFromNums ((List.range 128).map fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c.toNat) =
        .ok ((k ++ List.replicate (128 - k.length) 0#8).map (· ^^^ c)) := by
      intro c
      have hall : ((List.range 128).map fun i => (if i < k.length then (k[i]!).toNat else 0) ^^^ c.toNat).all (· < 256) = true := by
        rw [List.all_eq_true]; intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩
        apply decide_eq_true
        by_cases hlt : i < k.length
        · simp only [hlt, ite_true]; have := (k[i]! ^^^ c).isLt; simp only [BitVec.toNat_xor] at this; exact this
        · simp only [hlt, ite_false, Nat.zero_xor]; exact c.isLt
      simp only [tsBytesFromNums, hall, ↓reduceIte, List.map_map]
      exact congrArg Except.ok (padXor_eq k 128 c hk_le)
    rw [hmk 54 (by decide), bind_ok, show (54 : Nat) = (0x36#8).toNat from rfl, hfrom 0x36#8, bind_ok]
    simp only [tsBytesConcat, List.flatten, List.append_eq, List.append_nil, bind_ok]
    rw [sha512Core_correct _ (by simp; omega), bind_ok]
    rw [hmk 92 (by decide), bind_ok, show (92 : Nat) = (0x5c#8).toNat from rfl, hfrom 0x5c#8, bind_ok]
    rw [sha512Core_correct _ (by simp [Proofs.Hashes.sha512_length]; omega)]; rfl
  dsimp only
  by_cases hgt : key.length > 128
  · simp only [hgt, ↓reduceIte, sha512Core_correct key (by omega), bind_ok]
    exact hbody (Spec.sha512 key) (by rw [Proofs.Hashes.sha512_length]; omega)
  · simp only [hgt, ↓reduceIte, pure_eq_ok, bind_ok]
    exact hbody key (by omega)

end Proofs.PrimSha512
