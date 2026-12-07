import Lean.Elab.Tactic
import CoreTS.Semantics
import CoreJS.Rules
import CoreJS.DistGlobals

namespace CoreJS.Tactics

open CoreTS
open CoreJS
open CoreJS.Rules
open CoreJS.DistGlobals

/-! ## Extra bridge lemmas -/

theorem evalU32_ushr0_ts {prog globals env e u r}
    (h : EvalU32 prog globals env e u) (hts : tsU32 u = .ok r) :
    EvalTo prog globals env (.binop .ushr e (.num 0)) (jsNumOfNat r) := by
  unfold tsU32 at hts; split at hts <;> cases hts
  rcases h with ⟨z, hz, hsafe, hu32, hlt⟩
  have hmod : u % U32_LIMIT = u := Nat.mod_eq_of_lt (by unfold U32_LIMIT U32_MOD at *; omega)
  rw [hmod]
  exact evalU32_ushr0 ⟨z, hz, hsafe, hu32, hlt⟩

theorem evalU32_of_nat_lt {prog globals env e u}
    (he : EvalTo prog globals env e (jsNumOfNat u)) (hu : u < U32_LIMIT) :
    EvalU32 prog globals env e u :=
  evalU32_of_nat he (by unfold U32_MOD U32_LIMIT at *; omega)

theorem u32_of_tsU32 {a r} (h : tsU32 a = .ok r) : r < U32_LIMIT := by
  unfold tsU32 at h; split at h <;> cases h; exact Nat.mod_lt _ (by decide)

theorem u32_of_tsUshr32 {a s r} (h : tsUshr32 a s = .ok r) : r < U32_LIMIT := by
  unfold tsUshr32 at h; split at h <;> cases h; rename_i ha
  exact Nat.lt_of_le_of_lt (Nat.shiftRight_le a s) ha.1

theorem u32_of_tsBytesGet {bs i b} (h : tsBytesGet bs i = .ok b) : b < U32_LIMIT := by
  unfold tsBytesGet at h; split at h <;> cases h
  have hlt := (bs[i]'(by assumption)).isLt; unfold U32_LIMIT; omega

theorem u32_of_tsBitAnd32 {a b r} (h : tsBitAnd32 a b = .ok r) : r < U32_LIMIT := by
  unfold tsBitAnd32 at h; split at h <;> cases h; rename_i hab
  have hle : (a &&& b) ≤ a := Nat.and_le_left; omega

theorem u32_of_tsBitXor32 {a b r} (h : tsBitXor32 a b = .ok r) : r < U32_LIMIT := by
  unfold tsBitXor32 at h; split at h <;> cases h; rename_i hab
  have ha : a < 2 ^ 32 := by unfold U32_LIMIT at *; omega
  have hb : b < 2 ^ 32 := by unfold U32_LIMIT at *; omega
  have hlt := Nat.xor_lt_two_pow ha hb; unfold U32_LIMIT; omega

theorem u32_of_tsU32BitOr {a b r} (h : tsU32BitOr a b = .ok r) : r < U32_LIMIT := by
  unfold tsU32BitOr at h; split at h <;> cases h; rename_i hab
  have ha : a < 2 ^ 32 := by unfold U32_LIMIT at *; omega
  have hb : b < 2 ^ 32 := by unfold U32_LIMIT at *; omega
  have hlt := Nat.or_lt_two_pow ha hb; unfold U32_LIMIT; omega

theorem u32_of_tsU32Shl {a s r} (h : tsU32Shl a s = .ok r) : r < U32_LIMIT := by
  unfold tsU32Shl at h; split at h <;> cases h; exact Nat.mod_lt _ (by decide)

theorem u32_of_tsU32BitNot {a r} (h : tsU32BitNot a = .ok r) : r < U32_LIMIT := by
  unfold tsU32BitNot at h; split at h <;> cases h; unfold U32_LIMIT at *; omega

theorem u32_left_of_tsUshr32 {a s r} (h : tsUshr32 a s = .ok r) : a < U32_LIMIT := by
  unfold tsUshr32 at h; split at h <;> cases h; rename_i hh; exact hh.1

theorem u32_left_of_tsU32Shl {a s r} (h : tsU32Shl a s = .ok r) : a < U32_LIMIT := by
  unfold tsU32Shl at h; split at h <;> cases h; rename_i hh; exact hh.1

theorem u32_left_of_tsBitXor32 {a b r} (h : tsBitXor32 a b = .ok r) : a < U32_LIMIT := by
  unfold tsBitXor32 at h; split at h <;> cases h; rename_i hh; exact hh.1

theorem u32_right_of_tsBitXor32 {a b r} (h : tsBitXor32 a b = .ok r) : b < U32_LIMIT := by
  unfold tsBitXor32 at h; split at h <;> cases h; rename_i hh; exact hh.2

theorem u32_left_of_tsBitAnd32 {a b r} (h : tsBitAnd32 a b = .ok r) : a < U32_LIMIT := by
  unfold tsBitAnd32 at h; split at h <;> cases h; rename_i hh; exact hh.1

theorem u32_right_of_tsBitAnd32 {a b r} (h : tsBitAnd32 a b = .ok r) : b < U32_LIMIT := by
  unfold tsBitAnd32 at h; split at h <;> cases h; rename_i hh; exact hh.2

theorem u32_left_of_tsU32BitOr {a b r} (h : tsU32BitOr a b = .ok r) : a < U32_LIMIT := by
  unfold tsU32BitOr at h; split at h <;> cases h; rename_i hh; exact hh.1

theorem u32_right_of_tsU32BitOr {a b r} (h : tsU32BitOr a b = .ok r) : b < U32_LIMIT := by
  unfold tsU32BitOr at h; split at h <;> cases h; rename_i hh; exact hh.2

theorem u32_of_tsU32BitNot_arg {a r} (h : tsU32BitNot a = .ok r) : a < U32_LIMIT := by
  unfold tsU32BitNot at h; split at h <;> cases h; assumption

theorem safe_of_tsAdd {a b r} (h : tsAdd a b = .ok r) : r ≤ MAX_SAFE := by
  unfold tsAdd at h; split at h <;> cases h; unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega

theorem safe_of_tsSub {a b r} (h : tsSub a b = .ok r) : r ≤ MAX_SAFE := by
  unfold tsSub at h; split at h <;> cases h; unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega

theorem safe_of_tsMul {a b r} (h : tsMul a b = .ok r) : r ≤ MAX_SAFE := by
  unfold tsMul at h; split at h <;> cases h; unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega

theorem safe_of_tsMod {a b r} (h : tsMod a b = .ok r) : r ≤ MAX_SAFE := by
  unfold tsMod at h; split at h <;> cases h; rename_i hab
  have hlt : a % b < b := Nat.mod_lt a (by omega)
  unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega

theorem safe_of_tsDivFloor {a b r} (h : tsDivFloor a b = .ok r) : r ≤ MAX_SAFE := by
  unfold tsDivFloor at h; split at h <;> cases h; rename_i hab
  have hle : a / b ≤ a := Nat.div_le_self a b
  unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega

theorem safe_of_tsBytesLen {bs r} (h : tsBytesLen bs = .ok r) : r ≤ MAX_SAFE := by
  unfold tsBytesLen at h; split at h <;> cases h; unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega

theorem safe_of_tsU32 {a r} (h : tsU32 a = .ok r) : r ≤ MAX_SAFE := by
  have := u32_of_tsU32 h; unfold MAX_SAFE U32_LIMIT at *; omega

theorem safe_of_lt_10000 {a n : Nat} (h : a < n) (hn : n ≤ 10000 := by decide) : a ≤ MAX_SAFE := by
  have : 10000 ≤ MAX_SAFE := by unfold MAX_SAFE; omega
  omega

theorem safe_of_le_10000 {a : Nat} (ha : a ≤ 10000 := by decide) : a ≤ MAX_SAFE := by
  have : 10000 ≤ MAX_SAFE := by unfold MAX_SAFE; omega
  omega

theorem safe_of_lt_safe {a n : Nat} (h : a < n) (hn : n ≤ MAX_SAFE) : a ≤ MAX_SAFE :=
  Nat.le_trans (Nat.le_of_lt h) hn

theorem safe_of_lt_tsDivFloor {a x y n : Nat} (h : a < n) (hn : tsDivFloor x y = .ok n) : a ≤ MAX_SAFE :=
  safe_of_lt_safe h (safe_of_tsDivFloor hn)
theorem safe_of_lt_tsBytesLen {a n : Nat} {bs : Bytes} (h : a < n) (hn : tsBytesLen bs = .ok n) : a ≤ MAX_SAFE :=
  safe_of_lt_safe h (safe_of_tsBytesLen hn)
theorem safe_of_lt_tsAdd {a x y n : Nat} (h : a < n) (hn : tsAdd x y = .ok n) : a ≤ MAX_SAFE :=
  safe_of_lt_safe h (safe_of_tsAdd hn)
theorem safe_of_lt_tsSub {a x y n : Nat} (h : a < n) (hn : tsSub x y = .ok n) : a ≤ MAX_SAFE :=
  safe_of_lt_safe h (safe_of_tsSub hn)
theorem safe_of_lt_tsMul {a x y n : Nat} (h : a < n) (hn : tsMul x y = .ok n) : a ≤ MAX_SAFE :=
  safe_of_lt_safe h (safe_of_tsMul hn)
theorem safe_of_lt_tsMod {a x y n : Nat} (h : a < n) (hn : tsMod x y = .ok n) : a ≤ MAX_SAFE :=
  safe_of_lt_safe h (safe_of_tsMod hn)
theorem eq_of_ok_eq {α : Type} {x : TSM α} {a b : α} (h1 : x = .ok a) (h2 : x = .ok b) : b = a := by
  rw [h1] at h2; cases h2; rfl

theorem i32_of_tsBitAnd32_right {a b c : Nat} (h : tsBitAnd32 a b = .ok c) (hb : b < I32_HALF) : c < I32_HALF := by
  unfold tsBitAnd32 at h; split at h <;> cases h
  have hle : (a &&& b) ≤ b := Nat.and_le_right
  omega

theorem i32_of_tsBitXor32_lt {a b c : Nat} (h : tsBitXor32 a b = .ok c) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) : c < I32_HALF := by
  unfold tsBitXor32 at h; split at h <;> cases h
  have hlt := Nat.xor_lt_two_pow ha hb
  unfold I32_HALF; omega


theorem i32_of_tsBitAnd32_left {a b c : Nat} (h : tsBitAnd32 a b = .ok c) (ha : a < I32_HALF) : c < I32_HALF := by
  unfold tsBitAnd32 at h; split at h <;> cases h
  exact Nat.lt_of_le_of_lt Nat.and_le_left ha

theorem i32_of_tsBitOr32 {a b c : Nat} (h : tsBitOr32 a b = .ok c) : c < I32_HALF := by
  unfold tsBitOr32 at h; split at h <;> cases h
  rename_i hb
  have h1 : a < 2 ^ 31 := by unfold CoreTS.I32_POS_LIMIT at *; omega
  have h2 : b < 2 ^ 31 := by unfold CoreTS.I32_POS_LIMIT at *; omega
  have := Nat.or_lt_two_pow h1 h2; unfold I32_HALF; omega

theorem i32_of_tsShl32 {a b c : Nat} (h : tsShl32 a b = .ok c) : c < I32_HALF := by
  unfold tsShl32 at h; split at h <;> cases h
  rename_i hb; unfold I32_HALF CoreTS.I32_POS_LIMIT at *; omega

theorem i32_of_tsUshr32_lt {a b c : Nat} (h : tsUshr32 a b = .ok c) (ha : a < I32_HALF) : c < I32_HALF := by
  unfold tsUshr32 at h; split at h <;> cases h
  exact Nat.lt_of_le_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) ha

theorem i32_of_tsUshr32_pos {a b c : Nat} (h : tsUshr32 a b = .ok c) (hb : 1 ≤ b) : c < I32_HALF := by
  unfold tsUshr32 at h; split at h <;> cases h
  rename_i hcond; rw [Nat.shiftRight_eq_div_pow]
  have h2 : 2 ≤ 2 ^ b := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  have hdiv : a / 2 ^ b ≤ a / 2 := Nat.div_le_div_left h2 (by decide)
  unfold I32_HALF CoreTS.U32_LIMIT at *; omega

theorem i32_of_tsBitXor32_i32 {a b c : Nat} (h : tsBitXor32 a b = .ok c) (ha : a < I32_HALF) (hb : b < I32_HALF) : c < I32_HALF := by
  unfold I32_HALF at ha hb; exact i32_of_tsBitXor32_lt h (by omega) (by omega)

theorem i32_of_arrGet_all {xs : List Nat} {i v : Nat} (h : tsArrGet xs i = .ok v) (hall : ∀ x ∈ xs, x < I32_HALF) : v < I32_HALF := by
  unfold tsArrGet at h; split at h <;> cases h
  exact hall _ (List.getElem_mem _)

theorem i32_of_bytesGet {bs : Bytes} {i v : Nat} (h : tsBytesGet bs i = .ok v) : v < I32_HALF := by
  unfold tsBytesGet at h; split at h <;> cases h
  have hlt := (bs[i]'(by assumption)).isLt; unfold I32_HALF; omega

theorem i32_of_all_push {xs : List Nat} {v : Nat} (hxs : ∀ x ∈ xs, x < I32_HALF) (hv : v < I32_HALF) :
    ∀ x ∈ xs ++ [v], x < I32_HALF := by
  intro x hx; rcases List.mem_append.mp hx with h1 | h2
  · exact hxs x h1
  · simp at h2; subst h2; exact hv

theorem lt_i32_of_const {a : Nat} (h : a < 2 ^ 31 := by decide) : a < I32_HALF := by
  unfold I32_HALF; omega

theorem lt_2p31_of_bytesGet {bs i b} (h : tsBytesGet bs i = .ok b) : b < 2 ^ 31 := by
  unfold tsBytesGet at h; split at h <;> cases h
  have := (bs[i]'(by assumption)).isLt; omega

theorem safe_of_u32 {a : Nat} (h : a < U32_LIMIT) : a ≤ MAX_SAFE := by
  unfold MAX_SAFE U32_LIMIT at *; omega

theorem eval_bytesFromNumbers_single {prog globals env e n out}
    (he : EvalTo prog globals env e (jsNumOfNat n))
    (hts : tsBytesFromNums [n] = .ok out) :
    EvalTo prog globals env (.call "bytesFromNumbers" [.arr [e]]) (.bytes out) :=
  eval_bytesFromNumbers_ts (nums := [n]) (eval_arr (evalList_cons he evalList_nil)) hts


theorem eval_bytesFromNumbers_4 {prog globals env e0 e1 e2 e3 n0 n1 n2 n3 out}
    (h0 : EvalTo prog globals env e0 (jsNumOfNat n0))
    (h1 : EvalTo prog globals env e1 (jsNumOfNat n1))
    (h2 : EvalTo prog globals env e2 (jsNumOfNat n2))
    (h3 : EvalTo prog globals env e3 (jsNumOfNat n3))
    (hts : tsBytesFromNums [n0, n1, n2, n3] = .ok out) :
    EvalTo prog globals env (.call "bytesFromNumbers" [.arr [e0, e1, e2, e3]]) (.bytes out) :=
  eval_bytesFromNumbers_ts (nums := [n0, n1, n2, n3])
    (eval_arr (evalList_cons h0 (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 evalList_nil))))) hts

theorem eval_bytesFromNumbers_8 {prog globals env e0 e1 e2 e3 e4 e5 e6 e7 n0 n1 n2 n3 n4 n5 n6 n7 out}
    (h0 : EvalTo prog globals env e0 (jsNumOfNat n0))
    (h1 : EvalTo prog globals env e1 (jsNumOfNat n1))
    (h2 : EvalTo prog globals env e2 (jsNumOfNat n2))
    (h3 : EvalTo prog globals env e3 (jsNumOfNat n3))
    (h4 : EvalTo prog globals env e4 (jsNumOfNat n4))
    (h5 : EvalTo prog globals env e5 (jsNumOfNat n5))
    (h6 : EvalTo prog globals env e6 (jsNumOfNat n6))
    (h7 : EvalTo prog globals env e7 (jsNumOfNat n7))
    (hts : tsBytesFromNums [n0, n1, n2, n3, n4, n5, n6, n7] = .ok out) :
    EvalTo prog globals env (.call "bytesFromNumbers" [.arr [e0, e1, e2, e3, e4, e5, e6, e7]]) (.bytes out) :=
  eval_bytesFromNumbers_ts (nums := [n0, n1, n2, n3, n4, n5, n6, n7])
    (eval_arr (evalList_cons h0 (evalList_cons h1 (evalList_cons h2 (evalList_cons h3
      (evalList_cons h4 (evalList_cons h5 (evalList_cons h6 (evalList_cons h7 evalList_nil))))))))) hts

theorem eval_concat_2 {prog globals env e0 e1 b0 b1 out}
    (h0 : EvalTo prog globals env e0 (.bytes b0))
    (h1 : EvalTo prog globals env e1 (.bytes b1))
    (hts : tsBytesConcat [b0, b1] = .ok out) :
    EvalTo prog globals env (.call "concat" [.arr [e0, e1]]) (.bytes out) :=
  eval_concat_ts (parts := [b0, b1]) (eval_arr (evalList_cons h0 (evalList_cons h1 evalList_nil))) hts

theorem eval_concat_3 {prog globals env e0 e1 e2 b0 b1 b2 out}
    (h0 : EvalTo prog globals env e0 (.bytes b0))
    (h1 : EvalTo prog globals env e1 (.bytes b1))
    (h2 : EvalTo prog globals env e2 (.bytes b2))
    (hts : tsBytesConcat [b0, b1, b2] = .ok out) :
    EvalTo prog globals env (.call "concat" [.arr [e0, e1, e2]]) (.bytes out) :=
  eval_concat_ts (parts := [b0, b1, b2]) (eval_arr (evalList_cons h0 (evalList_cons h1 (evalList_cons h2 evalList_nil)))) hts

theorem eval_concat_4 {prog globals env e0 e1 e2 e3 b0 b1 b2 b3 out}
    (h0 : EvalTo prog globals env e0 (.bytes b0))
    (h1 : EvalTo prog globals env e1 (.bytes b1))
    (h2 : EvalTo prog globals env e2 (.bytes b2))
    (h3 : EvalTo prog globals env e3 (.bytes b3))
    (hts : tsBytesConcat [b0, b1, b2, b3] = .ok out) :
    EvalTo prog globals env (.call "concat" [.arr [e0, e1, e2, e3]]) (.bytes out) :=
  eval_concat_ts (parts := [b0, b1, b2, b3])
    (eval_arr (evalList_cons h0 (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 evalList_nil))))) hts


theorem eval_prop_u64_hi {prog globals env e st}
    (he : EvalTo prog globals env e (encU64State st)) :
    EvalTo prog globals env (.prop e "hi") (.arr (st.hi.map jsNumOfNat)) :=
  eval_prop_obj he rfl

theorem eval_prop_u64_lo {prog globals env e st}
    (he : EvalTo prog globals env e (encU64State st)) :
    EvalTo prog globals env (.prop e "lo") (.arr (st.lo.map jsNumOfNat)) :=
  eval_prop_obj he rfl

theorem eval_prop_u64_l3 {prog globals env e st}
    (he : EvalTo prog globals env e (encU64Limbs st)) :
    EvalTo prog globals env (.prop e "l3") (.arr (st.l3.map jsNumOfNat)) :=
  eval_prop_obj he rfl

theorem eval_prop_u64_l2 {prog globals env e st}
    (he : EvalTo prog globals env e (encU64Limbs st)) :
    EvalTo prog globals env (.prop e "l2") (.arr (st.l2.map jsNumOfNat)) :=
  eval_prop_obj he rfl

theorem eval_prop_u64_l1 {prog globals env e st}
    (he : EvalTo prog globals env e (encU64Limbs st)) :
    EvalTo prog globals env (.prop e "l1") (.arr (st.l1.map jsNumOfNat)) :=
  eval_prop_obj he rfl

theorem eval_prop_u64_l0 {prog globals env e st}
    (he : EvalTo prog globals env e (encU64Limbs st)) :
    EvalTo prog globals env (.prop e "l0") (.arr (st.l0.map jsNumOfNat)) :=
  eval_prop_obj he rfl

theorem envLookup_decl_eq_val {env k v} :
    envLookup (envDecl env k v) k = some v := envLookup_decl_eq env k v

theorem envLookup_set_eq_val {env k v} :
    envLookup (envSet env k v) k = some v := envLookup_set_eq env k v

theorem envLookup_decl_ne_step {env k1 k2 v res} (hne : (k1 == k2) = false) (h : envLookup env k2 = res) :
    envLookup (envDecl env k1 v) k2 = res := by
  rw [envLookup_decl_ne env (by intro heq; subst heq; simp at hne), h]

theorem envLookup_set_ne_step {env k1 k2 v res} (hne : (k1 == k2) = false) (h : envLookup env k2 = res) :
    envLookup (envSet env k1 v) k2 = res := by
  rw [envLookup_set_ne env (by intro heq; subst heq; simp at hne), h]


theorem eval_concat_6 {prog globals env e0 e1 e2 e3 e4 e5 b0 b1 b2 b3 b4 b5 out}
    (h0 : EvalTo prog globals env e0 (.bytes b0))
    (h1 : EvalTo prog globals env e1 (.bytes b1))
    (h2 : EvalTo prog globals env e2 (.bytes b2))
    (h3 : EvalTo prog globals env e3 (.bytes b3))
    (h4 : EvalTo prog globals env e4 (.bytes b4))
    (h5 : EvalTo prog globals env e5 (.bytes b5))
    (hts : tsBytesConcat [b0, b1, b2, b3, b4, b5] = .ok out) :
    EvalTo prog globals env (.call "concat" [.arr [e0, e1, e2, e3, e4, e5]]) (.bytes out) :=
  eval_concat_ts (parts := [b0, b1, b2, b3, b4, b5])
    (eval_arr (evalList_cons h0 (evalList_cons h1 (evalList_cons h2
      (evalList_cons h3 (evalList_cons h4 (evalList_cons h5 evalList_nil))))))) hts

theorem eval_prop_params_family {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "family") (encFamily p.family) := eval_prop_obj he rfl
theorem eval_prop_params_n {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "n") (jsNumOfNat p.n) := eval_prop_obj he rfl
theorem eval_prop_params_h {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "h") (jsNumOfNat p.h) := eval_prop_obj he rfl
theorem eval_prop_params_d {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "d") (jsNumOfNat p.d) := eval_prop_obj he rfl
theorem eval_prop_params_hp {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "hp") (jsNumOfNat p.hp) := eval_prop_obj he rfl
theorem eval_prop_params_a {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "a") (jsNumOfNat p.a) := eval_prop_obj he rfl
theorem eval_prop_params_k {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "k") (jsNumOfNat p.k) := eval_prop_obj he rfl
theorem eval_prop_params_lgw {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "lgw") (jsNumOfNat p.lgw) := eval_prop_obj he rfl
theorem eval_prop_params_w {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "w") (jsNumOfNat p.w) := eval_prop_obj he rfl
theorem eval_prop_params_m {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "m") (jsNumOfNat p.m) := eval_prop_obj he rfl
theorem eval_prop_params_len1 {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "len1") (jsNumOfNat p.len1) := eval_prop_obj he rfl
theorem eval_prop_params_len2 {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "len2") (jsNumOfNat p.len2) := eval_prop_obj he rfl
theorem eval_prop_params_len {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "len") (jsNumOfNat p.len) := eval_prop_obj he rfl
theorem eval_prop_params_mdBytes {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "mdBytes") (jsNumOfNat p.mdBytes) := eval_prop_obj he rfl
theorem eval_prop_params_treeBytes {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "treeBytes") (jsNumOfNat p.treeBytes) := eval_prop_obj he rfl
theorem eval_prop_params_leafBytes {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "leafBytes") (jsNumOfNat p.leafBytes) := eval_prop_obj he rfl
theorem eval_prop_params_forsSignatureBytes {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "forsSignatureBytes") (jsNumOfNat p.forsSignatureBytes) := eval_prop_obj he rfl
theorem eval_prop_params_xmssSignatureBytes {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "xmssSignatureBytes") (jsNumOfNat p.xmssSignatureBytes) := eval_prop_obj he rfl
theorem eval_prop_params_signatureBytes {prog globals env e p} (he : EvalTo prog globals env e (encParams p)) :
    EvalTo prog globals env (.prop e "signatureBytes") (jsNumOfNat p.signatureBytes) := eval_prop_obj he rfl
theorem eval_prop_adrs_layer {prog globals env e a} (he : EvalTo prog globals env e (encAdrs a)) :
    EvalTo prog globals env (.prop e "layer") (jsNumOfNat a.layer) := eval_prop_obj he rfl
theorem eval_prop_adrs_tree {prog globals env e a} (he : EvalTo prog globals env e (encAdrs a)) :
    EvalTo prog globals env (.prop e "tree") (.big (Int.ofNat a.tree)) := eval_prop_obj he rfl
theorem eval_prop_adrs_typ {prog globals env e a} (he : EvalTo prog globals env e (encAdrs a)) :
    EvalTo prog globals env (.prop e "typ") (jsNumOfNat a.typ) := eval_prop_obj he rfl
theorem eval_prop_adrs_keypair {prog globals env e a} (he : EvalTo prog globals env e (encAdrs a)) :
    EvalTo prog globals env (.prop e "keypair") (jsNumOfNat a.keypair) := eval_prop_obj he rfl
theorem eval_prop_adrs_word2 {prog globals env e a} (he : EvalTo prog globals env e (encAdrs a)) :
    EvalTo prog globals env (.prop e "word2") (jsNumOfNat a.word2) := eval_prop_obj he rfl
theorem eval_prop_adrs_word3 {prog globals env e a} (he : EvalTo prog globals env e (encAdrs a)) :
    EvalTo prog globals env (.prop e "word3") (jsNumOfNat a.word3) := eval_prop_obj he rfl


theorem eval_arr_push_map {α : Type} (f : α → JSVal) (xs : List α) (x : α) :
    xs.map f ++ [f x] = (xs ++ [x]).map f := by simp

theorem exec_seq_forRange_tsForRange {α : Type} {prog globals env idxVar bound body rest r}
    {n : Nat} {init res : α} {step : α → Nat → TSM α}
    (Inv : α → Env → Prop)
    (hb : EvalTo prog globals env bound (jsNumOfNat n))
    (hts : tsForRange n init step = .ok res)
    (hinit : Inv init (envDecl env idxVar (jsNumOfNat 0)))
    (hbody : ∀ (i : Nat) (st st' : α) (e : Env), i < n → Inv st e → step st i = .ok st' →
      ∃ e', ExecTo prog globals (envSet e idxVar (jsNumOfNat i)) body (.cont e') ∧ Inv st' e')
    (hcont : ∀ eFin, Inv res eFin → ExecTo prog globals eFin rest r) :
    ExecTo prog globals env (.forRange idxVar bound body :: rest) r := by
  have ⟨eFin, hfor, hinv⟩ := exec_forRange_tsForRange Inv hb hts hinit hbody
  exact exec_seq hfor (hcont eFin hinv)

theorem exec_seq_forRange_tsMapRange {α : Type} {prog globals env idxVar bound body rest r}
    {n : Nat} {res : List α} {step : Nat → TSM α}
    (Inv : List α → Env → Prop)
    (hb : EvalTo prog globals env bound (jsNumOfNat n))
    (hts : tsMapRange n step = .ok res)
    (hinit : Inv [] (envDecl env idxVar (jsNumOfNat 0)))
    (hbody : ∀ (i : Nat) (acc : List α) (v : α) (e : Env), i < n → Inv acc e → step i = .ok v →
      ∃ e', ExecTo prog globals (envSet e idxVar (jsNumOfNat i)) body (.cont e') ∧ Inv (acc ++ [v]) e')
    (hcont : ∀ eFin, Inv res eFin → ExecTo prog globals eFin rest r) :
    ExecTo prog globals env (.forRange idxVar bound body :: rest) r := by
  have ⟨eFin, hfor, hinv⟩ := exec_forRange_tsMapRange Inv hb hts hinit hbody
  exact exec_seq hfor (hcont eFin hinv)

/-! ## Lookup and bound helpers -/

open Lean Elab Tactic Meta in
partial def solveEnvLookup : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, _) := tgt.eq? | throwError "js_lookup: not an equality"
  let lhs := lhs.consumeMData
  if lhs.getAppFn.isConstOf ``CoreJS.envLookup && lhs.getAppArgs.size == 2 then
    let env := (← instantiateMVars lhs.getAppArgs[0]!).consumeMData
    let key := (← instantiateMVars lhs.getAppArgs[1]!).consumeMData
    let envFn := env.getAppFn
    let envArgs := env.getAppArgs
    if envFn.isConstOf ``CoreJS.envDecl && envArgs.size == 3 then
      let k1 := (← instantiateMVars envArgs[1]!).consumeMData
      if k1 == key then
        -- Same key: envLookup (envDecl env k v) k = some v
        let c ← mkConstWithFreshMVarLevels ``envLookup_decl_eq_val
        let s ← saveState
        try
          let gs ← withReducible (g.apply c { newGoals := .nonDependentOnly })
          if gs.isEmpty then replaceMainGoal []; return
        catch _ => restoreState s
        let gs2 ← g.apply c { newGoals := .nonDependentOnly }
        if gs2.isEmpty then replaceMainGoal []; return
        throwError "js_lookup: value mismatch on decl {k1}"
      else
        let c ← mkConstWithFreshMVarLevels ``envLookup_decl_ne_step
        let gs ← withReducible (g.apply c { newGoals := .nonDependentOnly })
        replaceMainGoal gs
        focus (evalTactic (← `(tactic| exact rfl)))
        solveEnvLookup
        return
    if envFn.isConstOf ``CoreJS.envSet && envArgs.size == 3 then
      let k1 := (← instantiateMVars envArgs[1]!).consumeMData
      if k1 == key then
        let c ← mkConstWithFreshMVarLevels ``envLookup_set_eq_val
        let s ← saveState
        try
          let gs ← withReducible (g.apply c { newGoals := .nonDependentOnly })
          if gs.isEmpty then replaceMainGoal []; return
        catch _ => restoreState s
        let gs2 ← g.apply c { newGoals := .nonDependentOnly }
        if gs2.isEmpty then replaceMainGoal []; return
        throwError "js_lookup: value mismatch on set {k1}"
      else
        let c ← mkConstWithFreshMVarLevels ``envLookup_set_ne_step
        let gs ← withReducible (g.apply c { newGoals := .nonDependentOnly })
        replaceMainGoal gs
        focus (evalTactic (← `(tactic| exact rfl)))
        solveEnvLookup
        return
  -- Base case: try local hypothesis (withReducible first, then same-head envLookup), or literal rfl
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let s ← saveState
    if (← withReducible (isDefEq ldecl.type tgt)) then
      g.assign ldecl.toExpr; replaceMainGoal []; return
    restoreState s
    if let some (_, llhs, _) := (← instantiateMVars ldecl.type).eq? then
      if llhs.getAppFn.isConstOf ``CoreJS.envLookup then
        let s2 ← saveState
        if (← isDefEq ldecl.type tgt) then
          g.assign ldecl.toExpr; replaceMainGoal []; return
        restoreState s2
  -- Literal environment (e.g. zip/reverse of params or [])
  evalTactic (← `(tactic| solve | (dsimp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, Prod.fst, Prod.snd, envLookup]; exact rfl)))

open Lean Elab Tactic Meta in
elab "js_lookup" : tactic => solveEnvLookup

open Lean Elab Tactic Meta in
elab "js_lookup_none" : tactic => solveEnvLookup

macro "ts_step" h:ident x:ident hx:ident : tactic => `(tactic| (
  have _htmp := bind_ok_ts $h:ident
  clear $h:ident
  rcases _htmp with ⟨$x:ident, $hx:ident, $h:ident⟩))

macro "ts_unwrap" h:ident : tactic => `(tactic| (
  repeat (have _htmp := bind_ok_ts $h:ident; clear $h:ident; rcases _htmp with ⟨_, _, $h:ident⟩)
  try (dsimp only [pure, Except.pure] at $h:ident; cases $h:ident)))

macro "js_safe" : tactic => `(tactic| solve | (
  first
    | with_reducible assumption
    | exact safe_of_tsAdd (by with_reducible assumption)
    | exact safe_of_tsSub (by with_reducible assumption)
    | exact safe_of_tsMul (by with_reducible assumption)
    | exact safe_of_tsMod (by with_reducible assumption)
    | exact safe_of_tsDivFloor (by with_reducible assumption)
    | exact safe_of_tsBytesLen (by with_reducible assumption)
    | exact safe_of_tsU32 (by with_reducible assumption)
    | exact safe_of_u32 (by with_reducible assumption)
    | exact safe_of_lt_10000 (by with_reducible assumption)
    | exact safe_of_le_10000
    | exact safe_of_lt_tsDivFloor (by with_reducible assumption) (by with_reducible assumption)
    | exact safe_of_lt_tsBytesLen (by with_reducible assumption) (by with_reducible assumption)
    | exact safe_of_lt_tsAdd (by with_reducible assumption) (by with_reducible assumption)
    | exact safe_of_lt_tsSub (by with_reducible assumption) (by with_reducible assumption)
    | exact safe_of_lt_tsMul (by with_reducible assumption) (by with_reducible assumption)
    | exact safe_of_lt_tsMod (by with_reducible assumption) (by with_reducible assumption)
    | (unfold MAX_SAFE; omega)))

open Lean Elab Tactic Meta in
partial def solveI32Lt (depth : Nat := 24) : TacticM Unit := do
  if depth == 0 then throwError "js_i32_lt: max depth"
  withMainContext do
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    let tgt := tgt.consumeMData
    -- Expected: LT.lt v I32_HALF (args: [Nat, instLTNat, v, I32_HALF])
    let args := tgt.getAppArgs
    if args.size < 4 then
      evalTactic (← `(tactic| first | with_reducible assumption | (unfold I32_HALF; omega)))
      return
    let v := (← instantiateMVars args[2]!).consumeMData
    -- 1. Nat literal check
    if let some n := v.rawNatLit? then
      if n < 2147483648 then
        evalTactic (← `(tactic| unfold I32_HALF; omega))
        return
    if v.isAppOf ``OfNat.ofNat && v.getAppArgs.size >= 2 then
      if let some n := v.getAppArgs[1]!.rawNatLit? then
        if n < 2147483648 then
          evalTactic (← `(tactic| unfold I32_HALF; omega))
          return
    let lctx ← getLCtx
    -- 2. Direct assumption v < I32_HALF
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let ty := (← instantiateMVars ldecl.type).consumeMData
      if ty == tgt then
        g.assign (mkFVar ldecl.fvarId)
        return
    -- 3. Find defining hypothesis `op ... = Except.ok v`
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let ty := (← instantiateMVars ldecl.type).consumeMData
      if !ty.isAppOf ``Eq || ty.getAppArgs.size != 3 then continue
      let rhs := (← instantiateMVars ty.getAppArgs[2]!).consumeMData
      if !rhs.isAppOf ``Except.ok || rhs.getAppArgs.size != 3 then continue
      let rval := (← instantiateMVars rhs.getAppArgs[2]!).consumeMData
      if rval != v then continue
      let lhs := (← instantiateMVars ty.getAppArgs[1]!).consumeMData
      let fn := lhs.getAppFn
      let hExpr := mkFVar ldecl.fvarId
      if fn.isConstOf ``CoreTS.tsBitOr32 then
        g.assign (← mkAppM ``i32_of_tsBitOr32 #[hExpr]); return
      if fn.isConstOf ``CoreTS.tsShl32 then
        g.assign (← mkAppM ``i32_of_tsShl32 #[hExpr]); return
      if fn.isConstOf ``CoreTS.tsBytesGet then
        g.assign (← mkAppM ``i32_of_bytesGet #[hExpr]); return
      if fn.isConstOf ``CoreTS.tsArrGet && lhs.getAppArgs.size == 2 then
        let xs := (← instantiateMVars lhs.getAppArgs[0]!).consumeMData
        for ldecl2 in lctx do
          if ldecl2.isImplementationDetail then continue
          let ty2 := (← instantiateMVars ldecl2.type).consumeMData
          if !ty2.isForall then continue
          let b1 := ty2.bindingBody!.consumeMData
          if !b1.isForall then continue
          let memTy := b1.bindingDomain!.consumeMData
          if !memTy.isAppOf ``Membership.mem || memTy.getAppArgs.size < 4 then continue
          let listArg := (← instantiateMVars memTy.getAppArgs[3]!).consumeMData
          if listArg != xs then continue
          let s ← saveState
          try
            let pf ← mkAppM ``i32_of_arrGet_all #[hExpr, mkFVar ldecl2.fvarId]
            g.assign pf; return
          catch _ => restoreState s
      if fn.isConstOf ``CoreTS.tsBitAnd32 && lhs.getAppArgs.size == 2 then
        let s ← saveState
        try
          let gs ← g.apply (← mkAppM ``i32_of_tsBitAnd32_right #[hExpr])
          replaceMainGoal gs; solveI32Lt (depth - 1); return
        catch _ =>
          restoreState s
          let gs ← g.apply (← mkAppM ``i32_of_tsBitAnd32_left #[hExpr])
          replaceMainGoal gs; solveI32Lt (depth - 1); return
      if fn.isConstOf ``CoreTS.tsUshr32 && lhs.getAppArgs.size == 2 then
        let s ← saveState
        try
          let gs ← g.apply (← mkAppM ``i32_of_tsUshr32_pos #[hExpr])
          replaceMainGoal gs; evalTactic (← `(tactic| omega)); return
        catch _ =>
          restoreState s
          let gs ← g.apply (← mkAppM ``i32_of_tsUshr32_lt #[hExpr])
          replaceMainGoal gs; solveI32Lt (depth - 1); return
      if fn.isConstOf ``CoreTS.tsBitXor32 && lhs.getAppArgs.size == 2 then
        let gs ← g.apply (← mkAppM ``i32_of_tsBitXor32_i32 #[hExpr])
        replaceMainGoal gs
        focus (solveI32Lt (depth - 1))
        focus (solveI32Lt (depth - 1))
        return
    -- 4. Fallback
    evalTactic (← `(tactic| first | with_reducible assumption | (unfold I32_HALF; omega)))

open Lean Elab Tactic Meta in
elab "js_i32_lt" : tactic => solveI32Lt

macro "js_u32_lt" : tactic => `(tactic| solve | (
  first
    | exact u32_of_tsU32 (by with_reducible assumption)
    | exact u32_of_tsUshr32 (by with_reducible assumption)
    | exact u32_of_tsBytesGet (by with_reducible assumption)
    | exact u32_of_tsBitAnd32 (by with_reducible assumption)
    | exact u32_of_tsBitXor32 (by with_reducible assumption)
    | exact u32_of_tsU32BitOr (by with_reducible assumption)
    | exact u32_of_tsU32Shl (by with_reducible assumption)
    | exact u32_of_tsU32BitNot (by with_reducible assumption)
    | exact u32_left_of_tsUshr32 (by with_reducible assumption)
    | exact u32_left_of_tsU32Shl (by with_reducible assumption)
    | exact u32_left_of_tsBitXor32 (by with_reducible assumption)
    | exact u32_right_of_tsBitXor32 (by with_reducible assumption)
    | exact u32_left_of_tsBitAnd32 (by with_reducible assumption)
    | exact u32_right_of_tsBitAnd32 (by with_reducible assumption)
    | exact u32_left_of_tsU32BitOr (by with_reducible assumption)
    | exact u32_right_of_tsU32BitOr (by with_reducible assumption)
    | exact u32_of_tsU32BitNot_arg (by with_reducible assumption)
    | (unfold U32_LIMIT; omega)))

/-! ## O(N) Syntax-Directed MetaM Expression & Statement Prover -/

open Lean Elab Tactic Meta in
def applyNonDepN (thm : Name) : TacticM Nat := do
  let g ← getMainGoal
  let c ← mkConstWithFreshMVarLevels thm
  let gs ← withReducible (g.apply c { newGoals := .nonDependentOnly })
  replaceMainGoal gs
  return gs.length

open Lean Elab Tactic Meta in
def applyNonDep (thm : Name) : TacticM Unit := do
  let _ ← applyNonDepN thm

open Lean Elab Tactic Meta in
def trySolveHyp : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let tgtLhsFn? : Option Name := match tgt.eq? with
    | some (_, lhs, _) => lhs.getAppFn.constName?
    | none => none
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let s ← saveState
    let ok ← withReducible (isDefEq ldecl.type tgt)
    if ok then
      g.assign ldecl.toExpr
      replaceMainGoal []
      return true
    restoreState s
    if let some tf := tgtLhsFn? then
      if let some (_, llhs, _) := (← instantiateMVars ldecl.type).eq? then
        if llhs.getAppFn.constName? == some tf then
          let s2 ← saveState
          if (← isDefEq ldecl.type tgt) then
            g.assign ldecl.toExpr
            replaceMainGoal []
            return true
          restoreState s2
  return false

open Lean Elab Tactic Meta in
def getStringLit? (e : Lean.Expr) : Option String :=
  match e with
  | .lit (.strVal s) => some s
  | _ => none

open Lean Elab Tactic Meta in
def getNatLit? (e : Lean.Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | _ => none

open Lean Elab Tactic Meta in
partial def solveJsExpr (extraCalls : List (String × Name)) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  if ← trySolveHyp then return
  let fn := tgt.getAppFn
  let args := tgt.getAppArgs
  -- 1. EvalU32 prog globals env e u
  if fn.isConstOf ``CoreJS.Rules.EvalU32 && args.size == 5 then
    let e := (← instantiateMVars args[3]!).consumeMData
    let eFn := e.getAppFn
    let eArgs := e.getAppArgs
    if eFn.isConstOf ``CoreJS.Expr.binop && eArgs.size == 3 then
      let op := eArgs[0]!.getAppFn
      if op.isConstOf ``CoreJS.BinOp.bitXor then
        applyNonDep ``evalU32_bitXor
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.bitOr then
        applyNonDep ``evalU32_bitOr
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.bitAnd then
        applyNonDep ``evalU32_bitAnd
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.shl then
        applyNonDep ``evalU32_shl
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.ushr then
        let rhs := eArgs[2]!
        let isZero := rhs.getAppFn.isConstOf ``CoreJS.Expr.num && getNatLit? rhs.getAppArgs[0]! == some 0
        if isZero then
          applyNonDep ``evalU32_of_nat_lt
          focus (solveJsExpr extraCalls)
          focus (evalTactic (← `(tactic| js_u32_lt)))
          return
        else
          applyNonDep ``evalU32_ushr
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
    if eFn.isConstOf ``CoreJS.Expr.unop && eArgs.size == 2 then
      let op := eArgs[0]!.getAppFn
      if op.isConstOf ``CoreJS.UnOp.bitNot then
        applyNonDep ``evalU32_bitNot
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
    if eFn.isConstOf ``CoreJS.Expr.call && eArgs.size == 2 then
      if let some fname := getStringLit? eArgs[0]! then
        if let some (_, thmName) := extraCalls.find? (fun p => p.1 == fname) then
          let n ← applyNonDepN thmName
          for _ in List.range n do
            focus (solveJsExpr extraCalls)
          return
    -- Leaf of EvalU32: lift from EvalTo + u < U32_LIMIT
    applyNonDep ``evalU32_of_nat_lt
    focus (solveJsExpr extraCalls)
    focus (evalTactic (← `(tactic| js_u32_lt)))
    return
  -- 2. EvalTo prog globals env e v
  if fn.isConstOf ``CoreJS.EvalTo && args.size == 5 then
    let e := (← instantiateMVars args[3]!).consumeMData
    let eFn := e.getAppFn
    let eArgs := e.getAppArgs
    if eFn.isConstOf ``CoreJS.Expr.num then
      applyNonDep ``eval_num; return
    if eFn.isConstOf ``CoreJS.Expr.big then
      applyNonDep ``eval_big; return
    if eFn.isConstOf ``CoreJS.Expr.str then
      applyNonDep ``eval_str; return
    if eFn.isConstOf ``CoreJS.Expr.bool then
      applyNonDep ``eval_bool; return
    if eFn.isConstOf ``CoreJS.Expr.null then
      applyNonDep ``eval_null; return
    if eFn.isConstOf ``CoreJS.Expr.var then
      let s ← saveState
      try
        applyNonDep ``eval_var_local
        focus (evalTactic (← `(tactic| js_lookup)))
        return
      catch _ =>
        restoreState s
        applyNonDep ``eval_var_global
        focus (evalTactic (← `(tactic| js_lookup_none)))
        let gThm? : Option Name := match getStringLit? eArgs[0]! with
          | some "K256_HI" => some ``distGlobals_K256_HI
          | some "K256_LO" => some ``distGlobals_K256_LO
          | some "H256_HI" => some ``distGlobals_H256_HI
          | some "H256_LO" => some ``distGlobals_H256_LO
          | some "K512_3" => some ``distGlobals_K512_3
          | some "K512_2" => some ``distGlobals_K512_2
          | some "K512_1" => some ``distGlobals_K512_1
          | some "K512_0" => some ``distGlobals_K512_0
          | some "H512_3" => some ``distGlobals_H512_3
          | some "H512_2" => some ``distGlobals_H512_2
          | some "H512_1" => some ``distGlobals_H512_1
          | some "H512_0" => some ``distGlobals_H512_0
          | some "KECCAK_ROT_Q" => some ``distGlobals_KECCAK_ROT_Q
          | some "KECCAK_ROT_S" => some ``distGlobals_KECCAK_ROT_S
          | some "KECCAK_ROT_RS" => some ``distGlobals_KECCAK_ROT_RS
          | some "KECCAK_ROT_MASK" => some ``distGlobals_KECCAK_ROT_MASK
          | some "KECCAK_RC_3" => some ``distGlobals_KECCAK_RC_3
          | some "KECCAK_RC_2" => some ``distGlobals_KECCAK_RC_2
          | some "KECCAK_RC_1" => some ``distGlobals_KECCAK_RC_1
          | some "KECCAK_RC_0" => some ``distGlobals_KECCAK_RC_0
          | some "VERIFIED_PRIMITIVES" => some ``distGlobals_VERIFIED_PRIMITIVES
          | some "WOTS_HASH" => some ``distGlobals_WOTS_HASH
          | some "WOTS_PK" => some ``distGlobals_WOTS_PK
          | some "TREE" => some ``distGlobals_TREE
          | some "FORS_TREE" => some ``distGlobals_FORS_TREE
          | some "FORS_ROOTS" => some ``distGlobals_FORS_ROOTS
          | some "WOTS_PRF" => some ``distGlobals_WOTS_PRF
          | some "FORS_PRF" => some ``distGlobals_FORS_PRF
          | _ => none
        if let some thm := gThm? then
          focus (applyNonDep thm)
        else
          focus (evalTactic (← `(tactic| first | exact rfl | assumption)))
        return
    if eFn.isConstOf ``CoreJS.Expr.prop && eArgs.size == 2 then
      if getStringLit? eArgs[1]! == some "length" then
        let s ← saveState
        try
          applyNonDep ``eval_bytesLen_ts
          focus (solveJsExpr extraCalls)
          focus (solveJsExpr extraCalls)
          return
        catch _ => restoreState s
      let propThm? : Option Name := match getStringLit? eArgs[1]! with
        | some "hi" => some ``eval_prop_u64_hi
        | some "lo" => some ``eval_prop_u64_lo
        | some "l3" => some ``eval_prop_u64_l3
        | some "l2" => some ``eval_prop_u64_l2
        | some "l1" => some ``eval_prop_u64_l1
        | some "l0" => some ``eval_prop_u64_l0
        | some "family" => some ``eval_prop_params_family
        | some "n" => some ``eval_prop_params_n
        | some "h" => some ``eval_prop_params_h
        | some "d" => some ``eval_prop_params_d
        | some "hp" => some ``eval_prop_params_hp
        | some "a" => some ``eval_prop_params_a
        | some "k" => some ``eval_prop_params_k
        | some "lgw" => some ``eval_prop_params_lgw
        | some "w" => some ``eval_prop_params_w
        | some "m" => some ``eval_prop_params_m
        | some "len1" => some ``eval_prop_params_len1
        | some "len2" => some ``eval_prop_params_len2
        | some "len" => some ``eval_prop_params_len
        | some "mdBytes" => some ``eval_prop_params_mdBytes
        | some "treeBytes" => some ``eval_prop_params_treeBytes
        | some "leafBytes" => some ``eval_prop_params_leafBytes
        | some "forsSignatureBytes" => some ``eval_prop_params_forsSignatureBytes
        | some "xmssSignatureBytes" => some ``eval_prop_params_xmssSignatureBytes
        | some "signatureBytes" => some ``eval_prop_params_signatureBytes
        | some "layer" => some ``eval_prop_adrs_layer
        | some "tree" => some ``eval_prop_adrs_tree
        | some "typ" => some ``eval_prop_adrs_typ
        | some "keypair" => some ``eval_prop_adrs_keypair
        | some "word2" => some ``eval_prop_adrs_word2
        | some "word3" => some ``eval_prop_adrs_word3
        | _ => none
      if let some thm := propThm? then
        applyNonDep thm; focus (solveJsExpr extraCalls); return

      applyNonDep ``eval_prop_obj
      focus (solveJsExpr extraCalls)
      focus (evalTactic (← `(tactic| exact rfl)))
      return
    if eFn.isConstOf ``CoreJS.Expr.index && eArgs.size == 2 then
      let s ← saveState
      try
        applyNonDep ``eval_bytesGet_ts
        focus (solveJsExpr extraCalls)
        focus (solveJsExpr extraCalls)
        focus (evalTactic (← `(tactic| js_safe)))
        focus (solveJsExpr extraCalls)
        return
      catch _ =>
        restoreState s
        applyNonDep ``eval_arrGet_ts
        focus (solveJsExpr extraCalls)
        focus (solveJsExpr extraCalls)
        focus (evalTactic (← `(tactic| js_safe)))
        focus (solveJsExpr extraCalls)
        return
    if eFn.isConstOf ``CoreJS.Expr.unop && eArgs.size == 2 then
      if eArgs[0]!.getAppFn.isConstOf ``CoreJS.UnOp.logNot then
        applyNonDep ``eval_logNot
        focus (solveJsExpr extraCalls); return
    if eFn.isConstOf ``CoreJS.Expr.binop && eArgs.size == 3 then
      let op := eArgs[0]!.getAppFn
      let lhs := eArgs[1]!
      let rhs := eArgs[2]!
      if op.isConstOf ``CoreJS.BinOp.ushr then
        -- Check if rhs is .num 0 (>>> 0)
        let isZero := rhs.getAppFn.isConstOf ``CoreJS.Expr.num && getNatLit? rhs.getAppArgs[0]! == some 0
        if isZero then
          let lhsFn := lhs.getAppFn
          let isArith := lhsFn.isConstOf ``CoreJS.Expr.var ||
            (lhsFn.isConstOf ``CoreJS.Expr.binop && lhs.getAppArgs[0]!.getAppFn.isConstOf ``CoreJS.BinOp.add)
          if isArith then
            applyNonDep ``eval_u32_of_nat_ushr0
            focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
          else
            applyNonDep ``evalU32_ushr0_ts
            focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
        else
          applyNonDep ``eval_ushr32_ts
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.add then
        applyNonDep ``eval_add_ts
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.sub then
        let s ← saveState
        try
          applyNonDep ``eval_sub_ts
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
        catch _ =>
          restoreState s
          applyNonDep ``eval_bigSub_ts
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.mul then
        applyNonDep ``eval_mul_ts
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.mod then
        applyNonDep ``eval_mod_ts
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.shr then
        applyNonDep ``eval_bigShr_ts
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.shl then
        let s ← saveState
        try
          applyNonDep ``eval_bigShl_ts
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
        catch _ =>
          restoreState s
          applyNonDep ``eval_shl32_ts
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.bitAnd then
        let s ← saveState
        try
          applyNonDep ``eval_bigBitAnd_ts
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
        catch _ =>
          restoreState s
          applyNonDep ``eval_bitAnd_nat_ts
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (evalTactic (← `(tactic| js_i32_lt))); return
      if op.isConstOf ``CoreJS.BinOp.bitOr then
        let s ← saveState
        try
          applyNonDep ``eval_bigBitOr_ts
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
        catch _ =>
          restoreState s
          applyNonDep ``eval_bitOr_nat_ts
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if op.isConstOf ``CoreJS.BinOp.bitXor then
        applyNonDep ``eval_bitXor_nat_ts
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (evalTactic (← `(tactic| js_i32_lt))); return
      if op.isConstOf ``CoreJS.BinOp.eq then
        let s ← saveState
        try
          applyNonDep ``eval_eq_str
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
        catch _ =>
          restoreState s
          applyNonDep ``eval_eq_nat
          focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls)
          focus (evalTactic (← `(tactic| js_safe))); focus (evalTactic (← `(tactic| js_safe))); return
      if op.isConstOf ``CoreJS.BinOp.neq then
        applyNonDep ``eval_neq_nat
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls)
        focus (evalTactic (← `(tactic| js_safe))); focus (evalTactic (← `(tactic| js_safe))); return
      if op.isConstOf ``CoreJS.BinOp.lt then
        applyNonDep ``eval_lt_nat
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls)
        focus (evalTactic (← `(tactic| js_safe))); focus (evalTactic (← `(tactic| js_safe))); return
      if op.isConstOf ``CoreJS.BinOp.gt then
        applyNonDep ``eval_gt_nat
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls)
        focus (evalTactic (← `(tactic| js_safe))); focus (evalTactic (← `(tactic| js_safe))); return
    if eFn.isConstOf ``CoreJS.Expr.mcall && eArgs.size == 3 then
      if getStringLit? eArgs[1]! == some "floor" then
        applyNonDep ``eval_divFloor_ts
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if getStringLit? eArgs[1]! == some "clz32" then
        applyNonDep ``eval_clz32_ts
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      if let some mname := getStringLit? eArgs[1]! then
        if let some (_, thmName) := extraCalls.find? (fun p => p.1 == mname) then
          let n ← applyNonDepN thmName
          for _ in List.range n do focus (solveJsExpr extraCalls)
          return
    if eFn.isConstOf ``CoreJS.Expr.call && eArgs.size == 2 then
      match getStringLit? eArgs[0]! with
      | some "BigInt" =>
        applyNonDep ``eval_bigOfNum_ts
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      | some "Number" =>
        applyNonDep ``eval_numOfBig_ts
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      | some "zeroBytes" =>
        applyNonDep ``eval_zeroBytes_ts
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      | some "sliceBytes" =>
        applyNonDep ``eval_sliceBytes_ts
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      | some "concat" =>
        for thm in [``eval_concat_2, ``eval_concat_3, ``eval_concat_4, ``eval_concat_6, ``eval_concat_ts] do
          let s ← saveState
          try
            let n ← applyNonDepN thm
            for _ in List.range n do focus (solveJsExpr extraCalls)
            return
          catch _ => restoreState s
      | some "concatNums" =>
        applyNonDep ``eval_concatNums
        focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
      | some "bytesFromNumbers" =>
        for thm in [``eval_bytesFromNumbers_single, ``eval_bytesFromNumbers_4, ``eval_bytesFromNumbers_8, ``eval_bytesFromNumbers_ts] do
          let s ← saveState
          try
            let n ← applyNonDepN thm
            for _ in List.range n do focus (solveJsExpr extraCalls)
            return
          catch _ => restoreState s
      | some fname =>
        if let some (_, thmName) := extraCalls.find? (fun p => p.1 == fname) then
          let n ← applyNonDepN thmName
          for _ in List.range n do
            focus (solveJsExpr extraCalls)
          return
      | none => pure ()
    if eFn.isConstOf ``CoreJS.Expr.arr then
      applyNonDep ``eval_arr
      focus (solveJsExpr extraCalls); return
    if eFn.isConstOf ``CoreJS.Expr.obj then
      applyNonDep ``eval_obj
      focus (solveJsExpr extraCalls); return
  -- 3. EvalListTo / EvalFieldsTo
  if fn.isConstOf ``CoreJS.Rules.EvalListTo && args.size == 5 then
    let es ← instantiateMVars args[3]!
    if es.getAppFn.isConstOf ``List.nil then
      try evalTactic (← `(tactic| dsimp only [List.map])) catch _ => pure ()
      applyNonDep ``evalList_nil; return
    if es.getAppFn.isConstOf ``List.cons then
      try evalTactic (← `(tactic| dsimp only [List.map])) catch _ => pure ()
      applyNonDep ``evalList_cons
      focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
  if fn.isConstOf ``CoreJS.Rules.EvalFieldsTo && args.size == 5 then
    let fs ← instantiateMVars args[3]!
    if fs.getAppFn.isConstOf ``List.nil then
      applyNonDep ``evalFields_nil; return
    if fs.getAppFn.isConstOf ``List.cons then
      applyNonDep ``evalFields_cons
      focus (solveJsExpr extraCalls); focus (solveJsExpr extraCalls); return
  throwError "js_eval could not solve goal:\n{tgt}"

open Lean Elab Tactic Meta in
elab "js_eval" : tactic => solveJsExpr []

open Lean Elab Tactic Meta in
elab "js_eval_with" "[" ids:ident,* "]" : tactic => do
  let pairs ← ids.getElems.toList.mapM fun (id : TSyntax `ident) => do
    let n ← resolveGlobalConstNoOverload id
    let short := n.getString!
    let fname := if short.startsWith "eval_" then (short.drop 5).toString else short
    return (fname, n)
  solveJsExpr pairs


open Lean Elab Tactic Meta in
partial def dedupTsHyps : TacticM Unit := do
  let mut keepGoing := true
  while keepGoing do
    keepGoing := false
    let matched? ← withMainContext do
      let lctx ← getLCtx
      let mut seen : Array (Lean.Expr × FVarId × FVarId) := #[]
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        let some (_, lhs, rhs) := ty.eq? | continue
        if rhs.getAppFn.isConstOf ``Except.ok && rhs.getAppArgs.size == 3 then
          let val := rhs.getAppArgs[2]!
          if val.isFVar then
            for (prevLhs, prevHyp, _) in seen do
              if prevLhs == lhs then
                return some (prevHyp, ldecl.fvarId)
            seen := seen.push (lhs, ldecl.fvarId, val.fvarId!)
      return none
    if let some (prevHyp, dupHyp) := matched? then
      withMainContext do
        let g ← getMainGoal
        let eqProof ← mkAppM ``eq_of_ok_eq #[mkFVar prevHyp, mkFVar dupHyp]
        let eqType ← inferType eqProof
        let (eqFVar, g1) ← (← g.assert `_hdedup eqType eqProof).intro1P
        let g2 ← g1.clear dupHyp
        let g3 ← Lean.Meta.subst g2 eqFVar
        replaceMainGoal [g3]
      keepGoing := true

open Lean Elab Tactic Meta in
elab "ts_dedup" : tactic => dedupTsHyps

open Lean Elab Tactic Meta in
partial def stepJsStraight (extraCalls : List (String × Name)) : TacticM Unit := do
  let mut keepGoing := true
  while keepGoing do
    keepGoing := false
    if (← getGoals).isEmpty then return
    let tgt ← withMainContext do pure (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
    if !tgt.getAppFn.isConstOf ``CoreJS.ExecTo || tgt.getAppArgs.size != 5 then return
    let stmts := (← instantiateMVars tgt.getAppArgs[3]!).consumeMData
    if stmts.getAppFn.isConstOf ``List.nil then
      applyNonDep ``exec_nil; return
    if stmts.getAppFn.isConstOf ``List.cons && stmts.getAppArgs.size == 3 then
      let hd := (← instantiateMVars stmts.getAppArgs[1]!).consumeMData
      let hdFn := hd.getAppFn
      if hdFn.isConstOf ``CoreJS.Stmt.decl then
        applyNonDep ``exec_seq
        focus (do applyNonDep ``exec_decl; solveJsExpr extraCalls)
        keepGoing := true
      else if hdFn.isConstOf ``CoreJS.Stmt.assign then
        applyNonDep ``exec_seq
        focus (do applyNonDep ``exec_assign; solveJsExpr extraCalls)
        keepGoing := true
      else if hdFn.isConstOf ``CoreJS.Stmt.push then
        applyNonDep ``exec_seq
        focus (do applyNonDep ``exec_push; focus (solveJsExpr extraCalls); focus (evalTactic (← `(tactic| js_lookup))))
        keepGoing := true
      else if hdFn.isConstOf ``CoreJS.Stmt.ret then
        applyNonDep ``exec_seq_ret
        focus (do applyNonDep ``exec_ret; solveJsExpr extraCalls)
        return

open Lean Elab Tactic Meta in
elab "js_straight" : tactic => stepJsStraight []

open Lean Elab Tactic Meta in
elab "js_straight_with" "[" ids:ident,* "]" : tactic => do
  let pairs ← ids.getElems.toList.mapM fun (id : TSyntax `ident) => do
    let n ← resolveGlobalConstNoOverload id
    let short := n.getString!
    let fname := if short.startsWith "eval_" then (short.drop 5).toString else short
    return (fname, n)
  stepJsStraight pairs

end CoreJS.Tactics
