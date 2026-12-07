import CoreTS.Semantics
import CoreJS.Eval
import Generated.Params
import Generated.Primitives
import Generated.Core
import Generated.DistAst

/-!
# CoreJS Compositional Big-Step Rules, Encoders, and \`distGlobals\`

Provides fuel-free compositional rules for \`EvalTo\`, \`EvalU32\` (tracking signed Int32
intermediates under ECMA-262), \`ExecTo\`, and \`RunsTo\`, together with value encoders
bridging \`CoreTS\` values to \`CoreJS.JSVal\` and the kernel-checked proof that
\`evalConsts distProgram\` produces \`distGlobals\`.
-/

namespace CoreJS.Rules

open CoreTS CoreJS Generated.DistAst

/-! ## Environment lookup lemmas -/

theorem envLookup_decl_eq (env : Env) (k : String) (v : JSVal) :
    envLookup (envDecl env k v) k = some v := by
  simp [envDecl, envLookup]

theorem envLookup_decl_ne (env : Env) {k1 k2 : String} (hne : k1 ≠ k2) (v : JSVal) :
    envLookup (envDecl env k1 v) k2 = envLookup env k2 := by
  simp [envDecl, envLookup, beq_false_of_ne hne]

theorem envLookup_set_eq (env : Env) (k : String) (v : JSVal) :
    envLookup (envSet env k v) k = some v := by
  induction env with
  | nil => simp [envSet, envLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    by_cases h : k0 = k
    · subst h; simp [envSet, envLookup]
    · simp [envSet, envLookup, beq_false_of_ne h, ih]

theorem envLookup_set_ne (env : Env) {k1 k2 : String} (hne : k1 ≠ k2) (v : JSVal) :
    envLookup (envSet env k1 v) k2 = envLookup env k2 := by
  induction env with
  | nil => simp [envSet, envLookup, beq_false_of_ne hne]
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    by_cases h1 : k0 = k1
    · subst h1; simp [envSet, envLookup, beq_false_of_ne hne]
    · by_cases h2 : k0 = k2
      · subst h2; simp [envSet, envLookup, beq_false_of_ne h1]
      · simp [envSet, envLookup, beq_false_of_ne h1, beq_false_of_ne h2, ih]

/-! ## Fuel-free relational judgments for helper lists & loops -/

def EvalListTo (prog : Program) (globals env : Env) (es : List Expr) (vs : List JSVal) : Prop :=
  ∃ fuel, evalExprList prog globals fuel env es = .ok vs

def EvalFieldsTo (prog : Program) (globals env : Env) (fs : List (String × Expr)) (fvs : List (String × JSVal)) : Prop :=
  ∃ fuel, evalFieldList prog globals fuel env fs = .ok fvs

def ExecStmtTo (prog : Program) (globals env : Env) (s : Stmt) (r : StmtRes) : Prop :=
  ∃ fuel, execStmt prog globals fuel env s = .ok r

theorem evalExprList_mono {prog globals fuel fuel' env es vs} (hle : fuel ≤ fuel')
    (h : evalExprList prog globals fuel env es = .ok vs) :
    evalExprList prog globals fuel' env es = .ok vs :=
  (eval_mono_all prog globals fuel).2.1 env es vs fuel' hle h

theorem evalFieldList_mono {prog globals fuel fuel' env fs fvs} (hle : fuel ≤ fuel')
    (h : evalFieldList prog globals fuel env fs = .ok fvs) :
    evalFieldList prog globals fuel' env fs = .ok fvs :=
  (eval_mono_all prog globals fuel).2.2.1 env fs fvs fuel' hle h

theorem execStmt_mono {prog globals fuel fuel' env s r} (hle : fuel ≤ fuel')
    (h : execStmt prog globals fuel env s = .ok r) :
    execStmt prog globals fuel' env s = .ok r :=
  (eval_mono_all prog globals fuel).2.2.2.1 env s r fuel' hle h

theorem execForGo_mono {prog globals fuel fuel' env iv i n b r} (hle : fuel ≤ fuel')
    (h : execForGo prog globals fuel env iv i n b = .ok r) :
    execForGo prog globals fuel' env iv i n b = .ok r :=
  (eval_mono_all prog globals fuel).2.2.2.2.1 env iv i n b r fuel' hle h

theorem execWhileGo_mono {prog globals fuel fuel' env c b r} (hle : fuel ≤ fuel')
    (h : execWhileGo prog globals fuel env c b = .ok r) :
    execWhileGo prog globals fuel' env c b = .ok r :=
  (eval_mono_all prog globals fuel).2.2.2.2.2.1 env c b r fuel' hle h

/-! ## Compositional expression rules -/

theorem eval_num {prog globals env} (n : Nat) :
    EvalTo prog globals env (.num n) (jsNumOfNat n) := ⟨1, rfl⟩

theorem eval_big {prog globals env} (n : Nat) :
    EvalTo prog globals env (.big n) (.big (Int.ofNat n)) := ⟨1, rfl⟩

theorem eval_str {prog globals env} (s : String) :
    EvalTo prog globals env (.str s) (.str s) := ⟨1, rfl⟩

theorem eval_bool {prog globals env} (b : Bool) :
    EvalTo prog globals env (.bool b) (.bool b) := ⟨1, rfl⟩

theorem eval_null {prog globals env} :
    EvalTo prog globals env .null .null := ⟨1, rfl⟩

theorem eval_var_local {prog globals env name v} (h : envLookup env name = some v) :
    EvalTo prog globals env (.var name) v := ⟨1, by simp [evalExpr, h]⟩

theorem eval_var_global {prog globals env name v}
    (hloc : envLookup env name = none) (hglob : envLookup globals name = some v) :
    EvalTo prog globals env (.var name) v := ⟨1, by simp [evalExpr, hloc, hglob]⟩

theorem eval_var_fn {prog globals env name f}
    (hloc : envLookup env name = none) (hglob : envLookup globals name = none)
    (hfn : lookupFn prog.fns name = some f) :
    EvalTo prog globals env (.var name) (.fnRef name) := ⟨1, by simp [evalExpr, hloc, hglob, hfn]⟩

theorem evalList_nil {prog globals env} : EvalListTo prog globals env [] [] := ⟨1, rfl⟩

theorem evalList_cons {prog globals env e es v vs}
    (he : EvalTo prog globals env e v) (hes : EvalListTo prog globals env es vs) :
    EvalListTo prog globals env (e :: es) (v :: vs) := by
  rcases he with ⟨f1, h1⟩; rcases hes with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalExprList, evalExpr_mono (Nat.le_max_left f1 f2) h1,
             evalExprList_mono (Nat.le_max_right f1 f2) h2, bind, Except.bind]

theorem evalFields_nil {prog globals env} : EvalFieldsTo prog globals env [] [] := ⟨1, rfl⟩

theorem evalFields_cons {prog globals env k e rest v rvs}
    (he : EvalTo prog globals env e v) (hrest : EvalFieldsTo prog globals env rest rvs) :
    EvalFieldsTo prog globals env ((k, e) :: rest) ((k, v) :: rvs) := by
  rcases he with ⟨f1, h1⟩; rcases hrest with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalFieldList, evalExpr_mono (Nat.le_max_left f1 f2) h1,
             evalFieldList_mono (Nat.le_max_right f1 f2) h2, bind, Except.bind]

theorem eval_arr {prog globals env es vs} (h : EvalListTo prog globals env es vs) :
    EvalTo prog globals env (.arr es) (.arr vs) := by
  rcases h with ⟨f, hf⟩; exact ⟨f + 1, by simp [evalExpr, hf, bind, Except.bind]⟩

theorem eval_obj {prog globals env fs fvs} (h : EvalFieldsTo prog globals env fs fvs) :
    EvalTo prog globals env (.obj fs) (.obj fvs) := by
  rcases h with ⟨f, hf⟩; exact ⟨f + 1, by simp [evalExpr, hf, bind, Except.bind]⟩

theorem eval_prop_obj {prog globals env recv field fvs v}
    (hr : EvalTo prog globals env recv (.obj fvs)) (hg : objGet fvs field = some v) :
    EvalTo prog globals env (.prop recv field) v := by
  rcases hr with ⟨f, hf⟩; exact ⟨f + 1, by simp [evalExpr, hf, hg, bind, Except.bind]⟩

theorem eval_prop_bytes_len {prog globals env recv bs}
    (hr : EvalTo prog globals env recv (.bytes bs)) (hlen : bs.length ≤ MAX_SAFE) :
    EvalTo prog globals env (.prop recv "length") (jsNumOfNat bs.length) := by
  rcases hr with ⟨f, hf⟩; exact ⟨f + 1, by simp [evalExpr, hf, hlen, bind, Except.bind]⟩

theorem eval_prop_arr_len {prog globals env recv xs}
    (hr : EvalTo prog globals env recv (.arr xs)) (hlen : xs.length ≤ MAX_SAFE) :
    EvalTo prog globals env (.prop recv "length") (jsNumOfNat xs.length) := by
  rcases hr with ⟨f, hf⟩; exact ⟨f + 1, by simp [evalExpr, hf, hlen, bind, Except.bind]⟩

theorem asSafeInt_ofSafeInt {z : Int} (hz : z.natAbs ≤ MAX_SAFE) :
    asSafeInt (Float64.ofSafeInt z) = .ok z := by
  unfold asSafeInt
  rw [Float64.ofSafeInt_exact z (by unfold MAX_SAFE at hz; omega)]
  simp [hz]

theorem asSafeInt_ofNat {n : Nat} (hn : n ≤ MAX_SAFE) :
    asSafeInt (Float64.ofSafeInt (Int.ofNat n)) = .ok (Int.ofNat n) :=
  asSafeInt_ofSafeInt hn

theorem asSafeNat_ofNat {n : Nat} (hn : n ≤ MAX_SAFE) :
    asSafeNat (Float64.ofSafeInt (Int.ofNat n)) = .ok n := by
  unfold asSafeNat
  rw [asSafeInt_ofNat hn]; rfl

theorem eval_index_bytes {prog globals env recv idx bs i}
    (hr : EvalTo prog globals env recv (.bytes bs))
    (hi : EvalTo prog globals env idx (jsNumOfNat i))
    (hlt : i < bs.length) (hsafe : i ≤ MAX_SAFE) :
    EvalTo prog globals env (.index recv idx) (jsNumOfNat (bs[i]'hlt).toNat) := by
  rcases hr with ⟨f1, h1⟩; rcases hi with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) h1,
             evalExpr_mono (Nat.le_max_right f1 f2) h2, jsNumOfNat,
             asSafeNat_ofNat hsafe, hlt, ↓reduceDIte, bind, Except.bind]

theorem eval_index_arr {prog globals env recv idx xs i}
    (hr : EvalTo prog globals env recv (.arr xs))
    (hi : EvalTo prog globals env idx (jsNumOfNat i))
    (hlt : i < xs.length) (hsafe : i ≤ MAX_SAFE) :
    EvalTo prog globals env (.index recv idx) (xs[i]'hlt) := by
  rcases hr with ⟨f1, h1⟩; rcases hi with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) h1,
             evalExpr_mono (Nat.le_max_right f1 f2) h2, jsNumOfNat,
             asSafeNat_ofNat hsafe, hlt, ↓reduceDIte, bind, Except.bind]

theorem eval_unop {prog globals env op e v res}
    (he : EvalTo prog globals env e v) (hop : evalUnOp op v = .ok res) :
    EvalTo prog globals env (.unop op e) res := by
  rcases he with ⟨f, hf⟩; exact ⟨f + 1, by simp [evalExpr, hf, hop, bind, Except.bind]⟩

theorem eval_binop {prog globals env op e1 e2 v1 v2 res}
    (h1 : EvalTo prog globals env e1 v1) (h2 : EvalTo prog globals env e2 v2)
    (hop : evalBinOp op v1 v2 = .ok res) :
    EvalTo prog globals env (.binop op e1 e2) res := by
  rcases h1 with ⟨f1, hf1⟩; rcases h2 with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) hf1,
             evalExpr_mono (Nat.le_max_right f1 f2) hf2, hop, bind, Except.bind]

theorem eval_cond_true {prog globals env c t f v}
    (hc : EvalTo prog globals env c (.bool true)) (ht : EvalTo prog globals env t v) :
    EvalTo prog globals env (.cond c t f) v := by
  rcases hc with ⟨f1, h1⟩; rcases ht with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) h1,
             evalExpr_mono (Nat.le_max_right f1 f2) h2, bind, Except.bind]

theorem eval_cond_false {prog globals env c t f v}
    (hc : EvalTo prog globals env c (.bool false)) (hf_ev : EvalTo prog globals env f v) :
    EvalTo prog globals env (.cond c t f) v := by
  rcases hc with ⟨f1, h1⟩; rcases hf_ev with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalExpr, evalExpr_mono (Nat.le_max_left f1 f2) h1,
             evalExpr_mono (Nat.le_max_right f1 f2) h2, bind, Except.bind]

theorem eval_call_builtin {prog globals env fn args vs res}
    (hargs : EvalListTo prog globals env args vs) (hbi : evalBuiltinCall fn vs = some (.ok res)) :
    EvalTo prog globals env (.call fn args) res := by
  rcases hargs with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalExpr, hf, hbi, bind, Except.bind]⟩

theorem eval_call_fn {prog globals env fn args vs res}
    (hargs : EvalListTo prog globals env args vs) (hnb : evalBuiltinCall fn vs = none)
    (hrun : RunsTo prog globals fn vs res) :
    EvalTo prog globals env (.call fn args) res := by
  rcases hargs with ⟨f1, h1⟩; rcases hrun with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalExpr, evalExprList_mono (Nat.le_max_left f1 f2) h1, hnb,
             evalCall_mono (Nat.le_max_right f1 f2) h2, bind, Except.bind]

theorem eval_math_floor_div {prog globals env e1 e2 a b}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a))
    (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (ha : a ≤ MAX_SAFE) (hb0 : 0 < b) (hb : b ≤ MAX_SAFE) :
    EvalTo prog globals env (.mcall (.var "Math") "floor" [.binop .div e1 e2]) (jsNumOfNat (a / b)) := by
  have hdiv : EvalTo prog globals env (.binop .div e1 e2) (.num (Float64.divNat a b)) :=
    eval_binop h1 h2 (by simp only [evalBinOp, jsNumOfNat, asSafeNat_ofNat ha, asSafeNat_ofNat hb, hb0, ↓reduceIte, bind, Except.bind])
  rcases evalList_cons hdiv evalList_nil with ⟨f, hf⟩
  have hfl := Float64.floor_divNat_exact a b ha hb0 hb
  have hq : (Int.ofNat (a / b)).natAbs ≤ MAX_SAFE := Nat.le_trans (Nat.div_le_self a b) ha
  refine ⟨f + 1, ?_⟩
  simp only [evalExpr, hf, hfl, checkSafeInt, hq, ↓reduceIte, jsNumOfNat, bind, Except.bind]

theorem eval_math_clz32 {prog globals env e a}
    (h1 : EvalTo prog globals env e (jsNumOfNat a)) (ha : a ≤ MAX_SAFE) :
    EvalTo prog globals env (.mcall (.var "Math") "clz32" [e]) (jsNumOfNat (ecmaClz32 (Int.ofNat a))) := by
  rcases evalList_cons h1 evalList_nil with ⟨f, hf⟩
  refine ⟨f + 1, ?_⟩
  simp only [evalExpr, hf, jsNumOfNat, asSafeInt_ofNat ha, bind, Except.bind]

theorem eval_object_freeze {prog globals env e v}
    (h1 : EvalTo prog globals env e v) :
    EvalTo prog globals env (.mcall (.var "Object") "freeze" [e]) v := by
  rcases evalList_cons h1 evalList_nil with ⟨f, hf⟩
  exact ⟨f + 1, by simp only [evalExpr, hf, bind, Except.bind]⟩

theorem eval_mcall_var {prog globals env varName method args fvs fnName vs res}
    (hnm1 : varName ≠ "Math") (hnm2 : varName ≠ "Object")
    (hr : EvalTo prog globals env (.var varName) (.obj fvs))
    (hargs : EvalListTo prog globals env args vs)
    (hget : objGet fvs method = some (.fnRef fnName))
    (hrun : RunsTo prog globals fnName vs res) :
    EvalTo prog globals env (.mcall (.var varName) method args) res := by
  rcases hr with ⟨f1, h1⟩; rcases hargs with ⟨f2, h2⟩; rcases hrun with ⟨f3, h3⟩
  refine ⟨max (max f1 f2) f3 + 1, ?_⟩
  have h1' := evalExpr_mono (Nat.le_trans (Nat.le_max_left f1 f2) (Nat.le_max_left _ f3)) h1
  have h2' := evalExprList_mono (Nat.le_trans (Nat.le_max_right f1 f2) (Nat.le_max_left _ f3)) h2
  have h3' := evalCall_mono (Nat.le_max_right (max f1 f2) f3) h3
  dsimp only [evalExpr]
  split
  · simp_all
  · simp_all
  · simp_all
  · simp only [h1', h2', hget, h3', bind, Except.bind]

/-! ## Signed Int32 intermediate tracking (\`EvalU32\`) -/

/-- \`e\` evaluates to a JS \`number\` representing a safe integer \`z\` whose \`ToUint32(z) = u\`.
Handles negative signed-Int32 intermediates produced by \`&\`, \`|\`, \`^\`, \`~\`, \`<<\` in ECMA-262. -/
def EvalU32 (prog : Program) (globals env : Env) (e : Expr) (u : Nat) : Prop :=
  ∃ z : Int, EvalTo prog globals env e (jsNumOfInt z) ∧ z.natAbs ≤ MAX_SAFE ∧ ecmaToUint32 z = u ∧ u < U32_MOD

theorem evalU32_of_nat {prog globals env e u} (he : EvalTo prog globals env e (jsNumOfNat u))
    (hu : u < U32_MOD) : EvalU32 prog globals env e u :=
  ⟨Int.ofNat u, he, show u ≤ MAX_SAFE by unfold U32_MOD MAX_SAFE at *; omega, ecmaToUint32_ofNat u hu, hu⟩

theorem evalU32_ushr0 {prog globals env e u} (h : EvalU32 prog globals env e u) :
    EvalTo prog globals env (.binop .ushr e (.num 0)) (jsNumOfNat u) := by
  rcases h with ⟨z, hz, hsafe, hu32, _⟩
  refine eval_binop hz (eval_num 0) ?_
  simp only [evalBinOp, jsNumOfInt, jsNumOfNat, asSafeInt_ofSafeInt hsafe,
             show (Int.ofNat 0) = 0 from rfl,
             asSafeInt_ofSafeInt (show (0 : Int).natAbs ≤ MAX_SAFE by unfold MAX_SAFE; omega),
             ecmaUshr_zero, hu32, bind, Except.bind]

theorem eval_u32_of_nat_ushr0 {prog globals env e n r}
    (he : EvalTo prog globals env e (jsNumOfNat n)) (hts : tsU32 n = .ok r) :
    EvalTo prog globals env (.binop .ushr e (.num 0)) (jsNumOfNat r) := by
  unfold tsU32 at hts; split at hts <;> cases hts
  rename_i hn
  have hsafe : n ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  refine eval_binop he (eval_num 0) ?_
  simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat hsafe,
             show (Int.ofNat 0) = 0 from rfl,
             asSafeInt_ofSafeInt (show (0 : Int).natAbs ≤ MAX_SAFE by unfold MAX_SAFE; omega),
             ecmaUshr_zero, ecmaToUint32_ofNat_mod, bind, Except.bind]
  rfl

theorem evalU32_bitXor {prog globals env e1 e2 u1 u2 r}
    (h1 : EvalU32 prog globals env e1 u1) (h2 : EvalU32 prog globals env e2 u2)
    (hts : tsBitXor32 u1 u2 = .ok r) : EvalU32 prog globals env (.binop .bitXor e1 e2) r := by
  rcases h1 with ⟨z1, hz1, hs1, hu1, _⟩; rcases h2 with ⟨z2, hz2, hs2, hu2, _⟩
  unfold tsBitXor32 at hts; split at hts <;> cases hts
  refine ⟨ecmaBitXor z1 z2, eval_binop hz1 hz2 ?_, ?_, ?_, ?_⟩
  · simp [evalBinOp, jsNumOfInt, asSafeInt_ofSafeInt hs1, asSafeInt_ofSafeInt hs2, bind, Except.bind]
  · have ⟨hb1, hb2⟩ := ecmaToInt32_bounds (Int.ofNat (ecmaToUint32 z1 ^^^ ecmaToUint32 z2))
    unfold ecmaBitXor MAX_SAFE I32_HALF at *; omega
  · rw [ecmaBitXor_u32, hu1, hu2]
  · rw [← hu1, ← hu2, ← ecmaBitXor_u32]; exact ecmaToUint32_lt _

theorem evalU32_bitAnd {prog globals env e1 e2 u1 u2 r}
    (h1 : EvalU32 prog globals env e1 u1) (h2 : EvalU32 prog globals env e2 u2)
    (hts : tsBitAnd32 u1 u2 = .ok r) : EvalU32 prog globals env (.binop .bitAnd e1 e2) r := by
  rcases h1 with ⟨z1, hz1, hs1, hu1, _⟩; rcases h2 with ⟨z2, hz2, hs2, hu2, _⟩
  unfold tsBitAnd32 at hts; split at hts <;> cases hts
  refine ⟨ecmaBitAnd z1 z2, eval_binop hz1 hz2 ?_, ?_, ?_, ?_⟩
  · simp [evalBinOp, jsNumOfInt, asSafeInt_ofSafeInt hs1, asSafeInt_ofSafeInt hs2, bind, Except.bind]
  · have ⟨hb1, hb2⟩ := ecmaToInt32_bounds (Int.ofNat (ecmaToUint32 z1 &&& ecmaToUint32 z2))
    unfold ecmaBitAnd MAX_SAFE I32_HALF at *; omega
  · rw [ecmaBitAnd_u32, hu1, hu2]
  · rw [← hu1, ← hu2, ← ecmaBitAnd_u32]; exact ecmaToUint32_lt _

theorem evalU32_bitOr {prog globals env e1 e2 u1 u2 r}
    (h1 : EvalU32 prog globals env e1 u1) (h2 : EvalU32 prog globals env e2 u2)
    (hts : tsU32BitOr u1 u2 = .ok r) : EvalU32 prog globals env (.binop .bitOr e1 e2) r := by
  rcases h1 with ⟨z1, hz1, hs1, hu1, _⟩; rcases h2 with ⟨z2, hz2, hs2, hu2, _⟩
  unfold tsU32BitOr at hts; split at hts <;> cases hts
  refine ⟨ecmaBitOr z1 z2, eval_binop hz1 hz2 ?_, ?_, ?_, ?_⟩
  · simp [evalBinOp, jsNumOfInt, asSafeInt_ofSafeInt hs1, asSafeInt_ofSafeInt hs2, bind, Except.bind]
  · have ⟨hb1, hb2⟩ := ecmaToInt32_bounds (Int.ofNat (ecmaToUint32 z1 ||| ecmaToUint32 z2))
    unfold ecmaBitOr MAX_SAFE I32_HALF at *; omega
  · rw [ecmaBitOr_u32, hu1, hu2]
  · rw [← hu1, ← hu2, ← ecmaBitOr_u32]; exact ecmaToUint32_lt _

theorem evalU32_bitNot {prog globals env e1 u1 r}
    (h1 : EvalU32 prog globals env e1 u1) (hts : tsU32BitNot u1 = .ok r) :
    EvalU32 prog globals env (.unop .bitNot e1) r := by
  rcases h1 with ⟨z1, hz1, hs1, hu1, _⟩
  unfold tsU32BitNot at hts; split at hts <;> cases hts
  refine ⟨ecmaBitNot z1, eval_unop hz1 ?_, ?_, ?_, ?_⟩
  · simp [evalUnOp, jsNumOfInt, asSafeInt_ofSafeInt hs1, bind, Except.bind]
  · have ⟨hb1, hb2⟩ := ecmaToInt32_bounds (Int.ofNat (U32_MOD - 1 - ecmaToUint32 z1))
    unfold ecmaBitNot MAX_SAFE I32_HALF at *; omega
  · rw [ecmaBitNot_u32, hu1]; rfl
  · rw [← hu1, show CoreTS.U32_LIMIT = U32_MOD from rfl, ← ecmaBitNot_u32]; exact ecmaToUint32_lt _

theorem evalU32_shl {prog globals env e1 e2 u1 s r}
    (h1 : EvalU32 prog globals env e1 u1) (h2 : EvalTo prog globals env e2 (jsNumOfNat s))
    (hts : tsU32Shl u1 s = .ok r) : EvalU32 prog globals env (.binop .shl e1 e2) r := by
  rcases h1 with ⟨z1, hz1, hs1, hu1, _⟩
  unfold tsU32Shl at hts; split at hts <;> cases hts
  rename_i hb
  have hs_lt : s < 32 := hb.2
  have hs_safe : s ≤ MAX_SAFE := by unfold MAX_SAFE; omega
  refine ⟨ecmaShl z1 (Int.ofNat s), eval_binop hz1 h2 ?_, ?_, ?_, ?_⟩
  · simp only [evalBinOp, jsNumOfInt, jsNumOfNat, asSafeInt_ofSafeInt hs1, asSafeInt_ofNat hs_safe, bind, Except.bind]
  · have ⟨hb1, hb2⟩ := ecmaToInt32_bounds (Int.ofNat ((ecmaToUint32 z1 * 2 ^ (ecmaToUint32 (Int.ofNat s) % 32)) % U32_MOD))
    unfold ecmaShl MAX_SAFE I32_HALF at *; omega
  · rw [ecmaShl_u32, hu1, ecmaToUint32_ofNat s (by unfold U32_MOD; omega), Nat.mod_eq_of_lt hs_lt, Nat.shiftLeft_eq]; rfl
  · exact Nat.mod_lt _ (by unfold CoreTS.U32_LIMIT; omega)

theorem eval_ushr32_ts {prog globals env e1 e2 u1 s r}
    (h1 : EvalU32 prog globals env e1 u1) (h2 : EvalTo prog globals env e2 (jsNumOfNat s))
    (hts : tsUshr32 u1 s = .ok r) : EvalTo prog globals env (.binop .ushr e1 e2) (jsNumOfNat r) := by
  rcases h1 with ⟨z1, hz1, hs1, hu1, _⟩
  unfold tsUshr32 at hts; split at hts <;> cases hts
  rename_i hb
  have hs_safe : s ≤ MAX_SAFE := by unfold MAX_SAFE; omega
  refine eval_binop hz1 h2 ?_
  simp only [evalBinOp, jsNumOfInt, jsNumOfNat, asSafeInt_ofSafeInt hs1, asSafeInt_ofNat hs_safe,
             ecmaUshr, hu1, ecmaToUint32_ofNat s (by unfold U32_MOD; omega), Nat.mod_eq_of_lt hb.2, bind, Except.bind]

theorem evalU32_ushr {prog globals env e1 e2 u1 s r}
    (h1 : EvalU32 prog globals env e1 u1) (h2 : EvalTo prog globals env e2 (jsNumOfNat s))
    (hts : tsUshr32 u1 s = .ok r) : EvalU32 prog globals env (.binop .ushr e1 e2) r := by
  have he := eval_ushr32_ts h1 h2 hts
  unfold tsUshr32 at hts; split at hts <;> cases hts
  rename_i hb
  have hr_lt : u1 >>> s < U32_MOD := by
    rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self u1 (2 ^ s); unfold CoreTS.U32_LIMIT U32_MOD at *; omega
  exact evalU32_of_nat he hr_lt

/-! ## Direct \`CoreTS\` operator -> \`CoreJS.EvalTo\` rules -/

theorem eval_add_ts {prog globals env e1 e2 a b c}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a)) (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (hts : tsAdd a b = .ok c) : EvalTo prog globals env (.binop .add e1 e2) (jsNumOfNat c) := by
  unfold tsAdd at hts; split at hts <;> cases hts
  rename_i hb
  have ha : a ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  have hb' : b ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  have hsum : (Int.ofNat a + Int.ofNat b).natAbs ≤ MAX_SAFE :=
    show a + b ≤ MAX_SAFE by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat ha, asSafeInt_ofNat hb', checkSafeInt, hsum, ↓reduceIte, bind, Except.bind]
  rfl

theorem eval_sub_ts {prog globals env e1 e2 a b c}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a)) (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (hts : tsSub a b = .ok c) : EvalTo prog globals env (.binop .sub e1 e2) (jsNumOfNat c) := by
  unfold tsSub at hts; split at hts <;> cases hts
  rename_i hb
  have ha : a ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  have hb' : b ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  have hsub : Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := (Int.ofNat_sub hb.2.2).symm
  have hd : (Int.ofNat (a - b)).natAbs ≤ MAX_SAFE := show a - b ≤ MAX_SAFE by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat ha, asSafeInt_ofNat hb', checkSafeInt, hsub, hd, ↓reduceIte, bind, Except.bind]

theorem eval_mul_ts {prog globals env e1 e2 a b c}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a)) (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (hts : tsMul a b = .ok c) : EvalTo prog globals env (.binop .mul e1 e2) (jsNumOfNat c) := by
  unfold tsMul at hts; split at hts <;> cases hts
  rename_i hb
  have ha : a ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  have hb' : b ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  have hmul : Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl
  have hp : (Int.ofNat (a * b)).natAbs ≤ MAX_SAFE := show a * b ≤ MAX_SAFE by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat ha, asSafeInt_ofNat hb', checkSafeInt, hmul, hp, ↓reduceIte, bind, Except.bind]

theorem eval_divFloor_ts {prog globals env e1 e2 a b c}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a)) (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (hts : tsDivFloor a b = .ok c) :
    EvalTo prog globals env (.mcall (.var "Math") "floor" [.binop .div e1 e2]) (jsNumOfNat c) := by
  unfold tsDivFloor at hts; split at hts <;> cases hts
  rename_i hb
  exact eval_math_floor_div h1 h2 (by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega) hb.2.2 (by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega)

theorem eval_mod_ts {prog globals env e1 e2 a b c}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a)) (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (hts : tsMod a b = .ok c) : EvalTo prog globals env (.binop .mod e1 e2) (jsNumOfNat c) := by
  unfold tsMod at hts; split at hts <;> cases hts
  rename_i hb
  have ha : a ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  have hb' : b ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, asSafeNat_ofNat ha, asSafeNat_ofNat hb', hb.2.2, ↓reduceIte, bind, Except.bind]

theorem eval_shl32_ts {prog globals env e1 e2 a b c}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a)) (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (hts : tsShl32 a b = .ok c) : EvalTo prog globals env (.binop .shl e1 e2) (jsNumOfNat c) := by
  unfold tsShl32 at hts; split at hts <;> cases hts
  rename_i hb
  have ha_lt : a < U32_MOD := hb.1
  have hb_lt : b < 32 := hb.2.1
  have hprod_lt : a * 2 ^ b < I32_HALF := hb.2.2
  have ha_safe : a ≤ MAX_SAFE := by unfold MAX_SAFE U32_MOD at *; omega
  have hb_safe : b ≤ MAX_SAFE := by unfold MAX_SAFE; omega
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, jsNumOfInt, asSafeInt_ofNat ha_safe, asSafeInt_ofNat hb_safe,
             ecmaShl, ecmaToUint32_ofNat a ha_lt, ecmaToUint32_ofNat b (by unfold U32_MOD; omega),
             Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt (show a * 2 ^ b < U32_MOD by unfold U32_MOD I32_HALF at *; omega),
             ecmaToInt32_ofNat_lt _ hprod_lt, bind, Except.bind]
  rw [Nat.shiftLeft_eq]

theorem eval_bitAnd_nat_ts {prog globals env e1 e2 a b c}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a)) (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (hts : tsBitAnd32 a b = .ok c) (hc : c < I32_HALF) :
    EvalTo prog globals env (.binop .bitAnd e1 e2) (jsNumOfNat c) := by
  unfold tsBitAnd32 at hts; split at hts <;> cases hts
  rename_i hb
  have ha_safe : a ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.U32_LIMIT at *; omega
  have hb_safe : b ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.U32_LIMIT at *; omega
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, jsNumOfInt, asSafeInt_ofNat ha_safe, asSafeInt_ofNat hb_safe,
             ecmaBitAnd, ecmaToUint32_ofNat a hb.1, ecmaToUint32_ofNat b hb.2,
             ecmaToInt32_ofNat_lt _ hc, bind, Except.bind]

theorem eval_bitXor_nat_ts {prog globals env e1 e2 a b c}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a)) (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (hts : tsBitXor32 a b = .ok c) (hc : c < I32_HALF) :
    EvalTo prog globals env (.binop .bitXor e1 e2) (jsNumOfNat c) := by
  unfold tsBitXor32 at hts; split at hts <;> cases hts
  rename_i hb
  have ha_safe : a ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.U32_LIMIT at *; omega
  have hb_safe : b ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.U32_LIMIT at *; omega
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, jsNumOfInt, asSafeInt_ofNat ha_safe, asSafeInt_ofNat hb_safe,
             ecmaBitXor, ecmaToUint32_ofNat a hb.1, ecmaToUint32_ofNat b hb.2,
             ecmaToInt32_ofNat_lt _ hc, bind, Except.bind]


theorem eval_bitOr_nat_ts {prog globals env e1 e2 a b c}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a)) (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (hts : tsBitOr32 a b = .ok c) :
    EvalTo prog globals env (.binop .bitOr e1 e2) (jsNumOfNat c) := by
  unfold tsBitOr32 at hts; split at hts <;> cases hts
  rename_i hb
  have ha_safe : a ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.I32_POS_LIMIT at *; omega
  have hb_safe : b ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.I32_POS_LIMIT at *; omega
  have ha_u32 : a < U32_MOD := by unfold U32_MOD CoreTS.I32_POS_LIMIT at *; omega
  have hb_u32 : b < U32_MOD := by unfold U32_MOD CoreTS.I32_POS_LIMIT at *; omega
  have hc : (a ||| b) < I32_HALF := by
    have ha1 : a < 2 ^ 31 := by unfold CoreTS.I32_POS_LIMIT at *; omega
    have hb1 : b < 2 ^ 31 := by unfold CoreTS.I32_POS_LIMIT at *; omega
    have h : (a ||| b) < 2 ^ 31 := Nat.or_lt_two_pow ha1 hb1
    unfold I32_HALF; omega
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, jsNumOfInt, asSafeInt_ofNat ha_safe, asSafeInt_ofNat hb_safe,
             ecmaBitOr, ecmaToUint32_ofNat a ha_u32, ecmaToUint32_ofNat b hb_u32,
             ecmaToInt32_ofNat_lt _ hc, bind, Except.bind]

/-! ## Statement & loop compositional rules -/

theorem exec_nil {prog globals env} : ExecTo prog globals env [] (.cont env) := ⟨1, rfl⟩

theorem exec_seq {prog globals env s ss env' r}
    (hs : ExecStmtTo prog globals env s (.cont env'))
    (hss : ExecTo prog globals env' ss r) :
    ExecTo prog globals env (s :: ss) r := by
  rcases hs with ⟨f1, h1⟩; rcases hss with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [execStmts, execStmt_mono (Nat.le_max_left f1 f2) h1,
             execStmts_mono (Nat.le_max_right f1 f2) h2, bind, Except.bind]

theorem exec_seq_ret {prog globals env s ss v}
    (hs : ExecStmtTo prog globals env s (.returned v)) :
    ExecTo prog globals env (s :: ss) (.returned v) := by
  rcases hs with ⟨f, h⟩
  exact ⟨f + 1, by simp [execStmts, h, bind, Except.bind]⟩

theorem exec_decl {prog globals env name init v}
    (h : EvalTo prog globals env init v) :
    ExecStmtTo prog globals env (.decl name init) (.cont (envDecl env name v)) := by
  rcases h with ⟨f, hf⟩; exact ⟨f + 1, by simp [execStmt, hf, bind, Except.bind]⟩

theorem exec_assign {prog globals env name rhs v}
    (h : EvalTo prog globals env rhs v) :
    ExecStmtTo prog globals env (.assign name rhs) (.cont (envSet env name v)) := by
  rcases h with ⟨f, hf⟩; exact ⟨f + 1, by simp [execStmt, hf, bind, Except.bind]⟩

theorem exec_push {prog globals env arrName elem xs v}
    (he : EvalTo prog globals env elem v) (hlook : envLookup env arrName = some (.arr xs)) :
    ExecStmtTo prog globals env (.push arrName elem) (.cont (envSet env arrName (.arr (xs ++ [v])))) := by
  rcases he with ⟨f, hf⟩; exact ⟨f + 1, by simp [execStmt, hf, hlook, bind, Except.bind]⟩

theorem exec_ret {prog globals env e v}
    (h : EvalTo prog globals env e v) :
    ExecStmtTo prog globals env (.ret e) (.returned v) := by
  rcases h with ⟨f, hf⟩; exact ⟨f + 1, by simp [execStmt, hf, bind, Except.bind]⟩

theorem exec_if_true {prog globals env cond thenB elseB r}
    (hc : EvalTo prog globals env cond (.bool true)) (ht : ExecTo prog globals env thenB r) :
    ExecStmtTo prog globals env (.ifStmt cond thenB elseB) r := by
  rcases hc with ⟨f1, h1⟩; rcases ht with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [execStmt, evalExpr_mono (Nat.le_max_left f1 f2) h1,
             execStmts_mono (Nat.le_max_right f1 f2) h2, bind, Except.bind]

theorem exec_if_false {prog globals env cond thenB elseB r}
    (hc : EvalTo prog globals env cond (.bool false)) (he : ExecTo prog globals env elseB r) :
    ExecStmtTo prog globals env (.ifStmt cond thenB elseB) r := by
  rcases hc with ⟨f1, h1⟩; rcases he with ⟨f2, h2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [execStmt, evalExpr_mono (Nat.le_max_left f1 f2) h1,
             execStmts_mono (Nat.le_max_right f1 f2) h2, bind, Except.bind]

/-- General compositional bridge from \`CoreTS.tsForRange\` to \`CoreJS\` \`for (let idxVar = 0; idxVar < bound; idxVar++)\`! -/
theorem exec_forRange_tsForRange {α : Type} {prog globals env idxVar bound body}
    {n : Nat} {init res : α} {step : α → Nat → TSM α}
    (Inv : α → Env → Prop)
    (hb : EvalTo prog globals env bound (jsNumOfNat n))
    (hts : tsForRange n init step = .ok res)
    (hinit : Inv init (envDecl env idxVar (jsNumOfNat 0)))
    (hbody : ∀ (i : Nat) (st st' : α) (e : Env), i < n → Inv st e → step st i = .ok st' →
      ∃ e', ExecTo prog globals (envSet e idxVar (jsNumOfNat i)) body (.cont e') ∧ Inv st' e') :
    ∃ eFin, ExecStmtTo prog globals env (.forRange idxVar bound body) (.cont eFin) ∧ Inv res eFin := by
  unfold tsForRange at hts; split at hts
  · rename_i hsafe
    have hgo : ∀ (rem i : Nat) (st : α) (e : Env), i + rem = n → Inv st e →
        tsForRangeGo step i rem st = .ok res →
        ∃ eFin, (∃ fuel, execForGo prog globals fuel e idxVar i n body = .ok (.cont eFin)) ∧ Inv res eFin := by
      intro rem; induction rem with
      | zero =>
        intro i st e hi hinv hok
        simp only [tsForRangeGo] at hok; cases hok
        refine ⟨e, ⟨1, ?_⟩, hinv⟩
        simp [execForGo, show ¬(i < n) by omega]
      | succ rem ih =>
        intro i st e hi hinv hok
        simp only [tsForRangeGo, bind, Except.bind] at hok
        cases hs : step st i with
        | error _ => rw [hs] at hok; cases hok
        | ok st' =>
          rw [hs] at hok
          have ⟨e', ⟨f1, h1⟩, hinv'⟩ := hbody i st st' e (by omega) hinv hs
          have ⟨eFin, ⟨f2, h2⟩, hinvFin⟩ := ih (i + 1) st' e' (by omega) hinv' hok
          refine ⟨eFin, ⟨max f1 f2 + 1, ?_⟩, hinvFin⟩
          simp only [execForGo, show i < n by omega, ↓reduceIte,
                     execStmts_mono (Nat.le_max_left f1 f2) h1,
                     execForGo_mono (Nat.le_max_right f1 f2) h2, bind, Except.bind]
    have ⟨eFin, ⟨fFor, hFor⟩, hinvFin⟩ := hgo n 0 init (envDecl env idxVar (jsNumOfNat 0)) (Nat.zero_add n) hinit hts
    rcases hb with ⟨fB, hB⟩
    refine ⟨eFin, ⟨max fB fFor + 1, ?_⟩, hinvFin⟩
    simp only [execStmt, evalExpr_mono (Nat.le_max_left fB fFor) hB, jsNumOfNat,
               asSafeNat_ofNat (show n ≤ MAX_SAFE by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega),
               bind, Except.bind]
    exact execForGo_mono (Nat.le_max_right fB fFor) hFor
  · cases hts

/-- General compositional bridge from \`CoreTS.tsMapRange\` to \`CoreJS\` \`for (let idxVar = 0; idxVar < bound; idxVar++) { ... arr.push(v); }\`! -/
theorem exec_forRange_tsMapRange {α : Type} {prog globals env idxVar bound body}
    {n : Nat} {res : List α} {step : Nat → TSM α}
    (Inv : List α → Env → Prop)
    (hb : EvalTo prog globals env bound (jsNumOfNat n))
    (hts : tsMapRange n step = .ok res)
    (hinit : Inv [] (envDecl env idxVar (jsNumOfNat 0)))
    (hbody : ∀ (i : Nat) (acc : List α) (v : α) (e : Env), i < n → Inv acc e → step i = .ok v →
      ∃ e', ExecTo prog globals (envSet e idxVar (jsNumOfNat i)) body (.cont e') ∧ Inv (acc ++ [v]) e') :
    ∃ eFin, ExecStmtTo prog globals env (.forRange idxVar bound body) (.cont eFin) ∧ Inv res eFin := by
  unfold tsMapRange at hts; split at hts
  · rename_i hsafe
    have hgo : ∀ (rem i : Nat) (acc tail : List α) (e : Env), i + rem = n → Inv acc e →
        tsMapRangeGo step i rem = .ok tail →
        ∃ eFin, (∃ fuel, execForGo prog globals fuel e idxVar i n body = .ok (.cont eFin)) ∧ Inv (acc ++ tail) eFin := by
      intro rem; induction rem with
      | zero =>
        intro i acc tail e hi hinv hok
        simp only [tsMapRangeGo] at hok; cases hok
        refine ⟨e, ⟨1, ?_⟩, by simpa using hinv⟩
        simp [execForGo, show ¬(i < n) by omega]
      | succ rem ih =>
        intro i acc tail e hi hinv hok
        simp only [tsMapRangeGo, bind, Except.bind] at hok
        cases hs : step i with
        | error _ => rw [hs] at hok; cases hok
        | ok v =>
          rw [hs] at hok
          cases hrest : tsMapRangeGo step (i + 1) rem with
          | error _ => rw [hrest] at hok; cases hok
          | ok xs =>
            rw [hrest] at hok; cases hok
            have ⟨e', ⟨f1, h1⟩, hinv'⟩ := hbody i acc v e (by omega) hinv hs
            have ⟨eFin, ⟨f2, h2⟩, hinvFin⟩ := ih (i + 1) (acc ++ [v]) xs e' (by omega) hinv' hrest
            refine ⟨eFin, ⟨max f1 f2 + 1, ?_⟩, by simpa [List.append_assoc] using hinvFin⟩
            simp only [execForGo, show i < n by omega, ↓reduceIte,
                       execStmts_mono (Nat.le_max_left f1 f2) h1,
                       execForGo_mono (Nat.le_max_right f1 f2) h2, bind, Except.bind]
    have ⟨eFin, ⟨fFor, hFor⟩, hinvFin⟩ := hgo n 0 [] res (envDecl env idxVar (jsNumOfNat 0)) (Nat.zero_add n) hinit hts
    rcases hb with ⟨fB, hB⟩
    refine ⟨eFin, ⟨max fB fFor + 1, ?_⟩, by simpa using hinvFin⟩
    simp only [execStmt, evalExpr_mono (Nat.le_max_left fB fFor) hB, jsNumOfNat,
               asSafeNat_ofNat (show n ≤ MAX_SAFE by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega),
               bind, Except.bind]
    exact execForGo_mono (Nat.le_max_right fB fFor) hFor
  · cases hts

theorem runsTo_intro {prog globals fnName f args ret}
    (hlook : lookupFn prog.fns fnName = some f)
    (hlen : f.params.length = args.length)
    (hbody : ExecTo prog globals (f.params.zip args).reverse f.body (.returned ret)) :
    RunsTo prog globals fnName args ret := by
  rcases hbody with ⟨fuel, hf⟩
  exact ⟨fuel + 1, by simp [evalCall, hlook, hlen, hf]⟩


/-! ## Additional expression, comparison, BigInt, built-in, and loop rules -/

theorem eval_clz32_ts {prog globals env e a r}
    (he : EvalTo prog globals env e (jsNumOfNat a)) (hts : tsClz32 a = .ok r) :
    EvalTo prog globals env (.mcall (.var "Math") "clz32" [e]) (jsNumOfNat r) := by
  unfold tsClz32 at hts; split at hts <;> cases hts
  rename_i h
  have hsafe : a ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.U32_LIMIT at *; omega
  have hmsb : Float64.msbPos a = Nat.log2 a :=
    ((Nat.log2_eq_iff (by omega)).mpr
      ⟨Float64.two_pow_msbPos_le h.1, Float64.lt_two_pow_msbPos_succ h.1⟩).symm
  have hclz : ecmaClz32 (Int.ofNat a) = 31 - Nat.log2 a := by
    have hlt : a < U32_MOD := by unfold U32_MOD CoreTS.U32_LIMIT at *; omega
    have hne : (a == 0) = false := by cases a with | zero => omega | succ _ => rfl
    simp only [ecmaClz32, ecmaToUint32_ofNat a hlt, hne, Bool.false_eq_true, ↓reduceIte, hmsb]
  rw [← hclz]
  exact eval_math_clz32 he hsafe

theorem eval_eq_nat {prog globals env e1 e2 a b}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a))
    (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) :
    EvalTo prog globals env (.binop .eq e1 e2) (.bool (a == b)) := by
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat ha, asSafeInt_ofNat hb, bind, Except.bind]
  have hbeq : ((a : Int) == (b : Int)) = (a == b) := by
    by_cases h : a = b
    · subst h; simp
    · have h1 : ((a : Int) == (b : Int)) = false := beq_false_of_ne (by omega)
      have h2 : (a == b) = false := beq_false_of_ne h
      rw [h1, h2]
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, hbeq]

theorem eval_neq_nat {prog globals env e1 e2 a b}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a))
    (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) :
    EvalTo prog globals env (.binop .neq e1 e2) (.bool (a != b)) := by
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat ha, asSafeInt_ofNat hb, bind, Except.bind]
  have hbne : ((a : Int) != (b : Int)) = (a != b) := by
    by_cases h : a = b
    · subst h; simp
    · have h1 : ((a : Int) == (b : Int)) = false := beq_false_of_ne (by omega)
      have h2 : (a == b) = false := beq_false_of_ne h
      simp [bne, h1, h2]
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, hbne]

theorem eval_lt_nat {prog globals env e1 e2 a b}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a))
    (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) :
    EvalTo prog globals env (.binop .lt e1 e2) (.bool (decide (a < b))) := by
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat ha, asSafeInt_ofNat hb, bind, Except.bind]
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
  have hlt : decide ((a : Int) < (b : Int)) = decide (a < b) := by
    by_cases h : a < b
    · simp [h, Int.ofNat_lt.mpr h]
    · simp [h, show ¬((a : Int) < (b : Int)) by omega]
  rw [hlt]

theorem eval_gt_nat {prog globals env e1 e2 a b}
    (h1 : EvalTo prog globals env e1 (jsNumOfNat a))
    (h2 : EvalTo prog globals env e2 (jsNumOfNat b))
    (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) :
    EvalTo prog globals env (.binop .gt e1 e2) (.bool (decide (a > b))) := by
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat ha, asSafeInt_ofNat hb, bind, Except.bind]
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
  have hgt : decide ((a : Int) > (b : Int)) = decide (a > b) := by
    by_cases h : a > b
    · simp [h, show (a : Int) > (b : Int) by omega]
    · simp [h, show ¬((a : Int) > (b : Int)) by omega]
  rw [hgt]

theorem eval_eq_str {prog globals env e1 e2 s1 s2}
    (h1 : EvalTo prog globals env e1 (.str s1))
    (h2 : EvalTo prog globals env e2 (.str s2)) :
    EvalTo prog globals env (.binop .eq e1 e2) (.bool (s1 == s2)) :=
  eval_binop h1 h2 rfl

theorem eval_logNot {prog globals env e b}
    (h : EvalTo prog globals env e (.bool b)) :
    EvalTo prog globals env (.unop .logNot e) (.bool (!b)) :=
  eval_unop h rfl

theorem eval_bigOfNum_ts {prog globals env e a r}
    (he : EvalTo prog globals env e (jsNumOfNat a)) (hts : tsBigOfNum a = .ok r) :
    EvalTo prog globals env (.call "BigInt" [e]) (.big (Int.ofNat r)) := by
  unfold tsBigOfNum at hts; split at hts <;> cases hts
  rename_i ha
  have hsafe : a ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  exact eval_call_builtin (evalList_cons he evalList_nil) (by
    simp only [evalBuiltinCall, jsNumOfNat, asSafeInt_ofNat hsafe, bind, Except.bind])

theorem eval_numOfBig_ts {prog globals env e a r}
    (he : EvalTo prog globals env e (.big (Int.ofNat a))) (hts : tsNumOfBig a = .ok r) :
    EvalTo prog globals env (.call "Number" [e]) (jsNumOfNat r) := by
  unfold tsNumOfBig at hts; split at hts <;> cases hts
  rename_i ha
  have hsafe : a ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  exact eval_call_builtin (evalList_cons he evalList_nil) (by
    simp [evalBuiltinCall, checkSafeInt, hsafe, jsNumOfNat])

theorem eval_bigShl_ts {prog globals env e1 e2 a s r}
    (h1 : EvalTo prog globals env e1 (.big (Int.ofNat a)))
    (h2 : EvalTo prog globals env e2 (.big (Int.ofNat s)))
    (hts : tsBigShl a s = .ok r) :
    EvalTo prog globals env (.binop .shl e1 e2) (.big (Int.ofNat r)) := by
  unfold tsBigShl at hts; cases hts
  refine eval_binop h1 h2 ?_
  simp [evalBinOp]

theorem eval_bigShr_ts {prog globals env e1 e2 a s r}
    (h1 : EvalTo prog globals env e1 (.big (Int.ofNat a)))
    (h2 : EvalTo prog globals env e2 (.big (Int.ofNat s)))
    (hts : tsBigShr a s = .ok r) :
    EvalTo prog globals env (.binop .shr e1 e2) (.big (Int.ofNat r)) := by
  unfold tsBigShr at hts; cases hts
  refine eval_binop h1 h2 ?_
  simp [evalBinOp]

theorem eval_bigBitAnd_ts {prog globals env e1 e2 a b r}
    (h1 : EvalTo prog globals env e1 (.big (Int.ofNat a)))
    (h2 : EvalTo prog globals env e2 (.big (Int.ofNat b)))
    (hts : tsBigBitAnd a b = .ok r) :
    EvalTo prog globals env (.binop .bitAnd e1 e2) (.big (Int.ofNat r)) := by
  unfold tsBigBitAnd at hts; cases hts
  refine eval_binop h1 h2 ?_
  simp [evalBinOp]

theorem eval_bigBitOr_ts {prog globals env e1 e2 a b r}
    (h1 : EvalTo prog globals env e1 (.big (Int.ofNat a)))
    (h2 : EvalTo prog globals env e2 (.big (Int.ofNat b)))
    (hts : tsBigBitOr a b = .ok r) :
    EvalTo prog globals env (.binop .bitOr e1 e2) (.big (Int.ofNat r)) := by
  unfold tsBigBitOr at hts; cases hts
  refine eval_binop h1 h2 ?_
  simp [evalBinOp]

theorem eval_bigSub_ts {prog globals env e1 e2 a b r}
    (h1 : EvalTo prog globals env e1 (.big (Int.ofNat a)))
    (h2 : EvalTo prog globals env e2 (.big (Int.ofNat b)))
    (hts : tsBigSub a b = .ok r) :
    EvalTo prog globals env (.binop .sub e1 e2) (.big (Int.ofNat r)) := by
  unfold tsBigSub at hts; split at hts <;> cases hts
  rename_i hle
  refine eval_binop h1 h2 ?_
  simp only [evalBinOp, Int.ofNat_eq_natCast]
  have hsub : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
  rw [hsub]

theorem eval_zeroBytes_ts {prog globals env e n bs}
    (he : EvalTo prog globals env e (jsNumOfNat n)) (hts : tsZeroBytes n = .ok bs) :
    EvalTo prog globals env (.call "zeroBytes" [e]) (.bytes bs) := by
  unfold tsZeroBytes at hts; split at hts <;> cases hts
  rename_i hn
  have hsafe : n ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  exact eval_call_builtin (evalList_cons he evalList_nil) (by
    simp only [evalBuiltinCall, jsNumOfNat, asSafeNat_ofNat hsafe, bind, Except.bind]; rfl)

theorem eval_sliceBytes_ts {prog globals env eb elo ehi bs lo hi out}
    (hb : EvalTo prog globals env eb (.bytes bs))
    (hlo : EvalTo prog globals env elo (jsNumOfNat lo))
    (hhi : EvalTo prog globals env ehi (jsNumOfNat hi))
    (hts : tsBytesSlice bs lo hi = .ok out) :
    EvalTo prog globals env (.call "sliceBytes" [eb, elo, ehi]) (.bytes out) := by
  unfold tsBytesSlice at hts; split at hts <;> cases hts
  rename_i h
  have hloS : lo ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  have hhiS : hi ≤ MAX_SAFE := by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
  exact eval_call_builtin (evalList_cons hb (evalList_cons hlo (evalList_cons hhi evalList_nil))) (by
    simp only [evalBuiltinCall, jsNumOfNat, asSafeNat_ofNat hloS, asSafeNat_ofNat hhiS,
               h.1, h.2.1, and_self, ↓reduceIte, bind, Except.bind])

private theorem mapM_unbytes (parts : List (List (BitVec 8))) :
    (parts.map JSVal.bytes).mapM (fun v => match v with
      | .bytes bs => Except.ok bs
      | _ => Except.error (JSError.typeError "concat expects bytes")) = Except.ok parts := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mapM_cons, bind, Except.bind, pure, Except.pure]
    rw [ih]

theorem eval_concat_ts {prog globals env e parts out}
    (he : EvalTo prog globals env e (.arr (parts.map JSVal.bytes)))
    (hts : tsBytesConcat parts = .ok out) :
    EvalTo prog globals env (.call "concat" [e]) (.bytes out) := by
  unfold tsBytesConcat at hts; cases hts
  exact eval_call_builtin (evalList_cons he evalList_nil) (by
    change some (do
      let bsList ← (parts.map JSVal.bytes).mapM (fun v => match v with
        | .bytes bs => Except.ok bs
        | _ => Except.error (JSError.typeError "concat expects bytes"))
      Except.ok (JSVal.bytes bsList.flatten)) = some (Except.ok (JSVal.bytes parts.flatten))
    rw [mapM_unbytes]; rfl)

private theorem mapM_byteOfNum (nums : List Nat) (hall : nums.all (· < 256) = true) :
    (nums.map jsNumOfNat).mapM (fun v => match v with
      | .num f => do
          let n ← asSafeNat f
          if n < 256 then Except.ok (BitVec.ofNat 8 n) else Except.error (JSError.rangeError "byte out of range")
      | _ => Except.error (JSError.typeError "bytesFromNumbers expects numbers")) =
    Except.ok (nums.map (BitVec.ofNat 8)) := by
  induction nums with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hnS : n ≤ MAX_SAFE := by unfold MAX_SAFE; omega
    simp only [List.map_cons, List.mapM_cons, jsNumOfNat, asSafeNat_ofNat hnS,
               hall.1, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    have hrest := ih hall.2
    simp only [bind, Except.bind] at hrest
    rw [hrest]

theorem eval_bytesFromNumbers_ts {prog globals env e nums out}
    (he : EvalTo prog globals env e (.arr (nums.map jsNumOfNat)))
    (hts : tsBytesFromNums nums = .ok out) :
    EvalTo prog globals env (.call "bytesFromNumbers" [e]) (.bytes out) := by
  unfold tsBytesFromNums at hts; split at hts <;> cases hts
  rename_i hall
  exact eval_call_builtin (evalList_cons he evalList_nil) (by
    change some (do
      let bs ← (nums.map jsNumOfNat).mapM (fun v => match v with
        | .num f => do
            let n ← asSafeNat f
            if n < 256 then Except.ok (BitVec.ofNat 8 n) else Except.error (JSError.rangeError "byte out of range")
        | _ => Except.error (JSError.typeError "bytesFromNumbers expects numbers"))
      Except.ok (JSVal.bytes bs)) = some (Except.ok (JSVal.bytes (nums.map (BitVec.ofNat 8))))
    rw [mapM_byteOfNum nums hall]; rfl)

theorem eval_concatNums {prog globals env e1 e2 xs ys}
    (h1 : EvalTo prog globals env e1 (.arr xs))
    (h2 : EvalTo prog globals env e2 (.arr ys)) :
    EvalTo prog globals env (.call "concatNums" [e1, e2]) (.arr (xs ++ ys)) :=
  eval_call_builtin (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl

theorem eval_bytesLen_ts {prog globals env e bs n}
    (he : EvalTo prog globals env e (.bytes bs)) (hts : tsBytesLen bs = .ok n) :
    EvalTo prog globals env (.prop e "length") (jsNumOfNat n) := by
  unfold tsBytesLen at hts; split at hts <;> cases hts
  rename_i hlen
  exact eval_prop_bytes_len he (by unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega)

theorem eval_bytesGet_ts {prog globals env eb ei bs i b}
    (hb : EvalTo prog globals env eb (.bytes bs))
    (hi : EvalTo prog globals env ei (jsNumOfNat i))
    (his : i ≤ MAX_SAFE) (hts : tsBytesGet bs i = .ok b) :
    EvalTo prog globals env (.index eb ei) (jsNumOfNat b) := by
  unfold tsBytesGet at hts; split at hts <;> cases hts
  rename_i hlt
  exact eval_index_bytes hb hi hlt his

theorem eval_arrGet_ts {prog globals env ea ei xs i v}
    (ha : EvalTo prog globals env ea (.arr (xs.map jsNumOfNat)))
    (hi : EvalTo prog globals env ei (jsNumOfNat i))
    (his : i ≤ MAX_SAFE) (hts : tsArrGet xs i = .ok v) :
    EvalTo prog globals env (.index ea ei) (jsNumOfNat v) := by
  unfold tsArrGet at hts; split at hts <;> cases hts
  rename_i hlt
  have hlt' : i < (xs.map jsNumOfNat).length := by simpa using hlt
  have heq : (xs.map jsNumOfNat)[i]'hlt' = jsNumOfNat (xs[i]'hlt) := by simp
  rw [← heq]
  exact eval_index_arr ha hi hlt' his

/-- General bridge for base2b while (bits < b) loop (CoreTS.tsWhileFill). -/
theorem exec_while_tsWhileFill {prog globals env bytes b inp bits total inp' bits' total'}
    (hbSafe : b ≤ MAX_SAFE)
    (hinpS : inp ≤ MAX_SAFE) (hbitsS : bits ≤ MAX_SAFE)
    (hbytes : envLookup env "bytes" = some (.bytes bytes))
    (hbVar : envLookup env "b" = some (jsNumOfNat b))
    (hinp : envLookup env "inp" = some (jsNumOfNat inp))
    (hbits : envLookup env "bits" = some (jsNumOfNat bits))
    (htotal : envLookup env "total" = some (jsNumOfNat total))
    (hts : tsWhileFill bytes b inp bits total = .ok (inp', bits', total')) :
    ∃ eFin,
      ExecStmtTo prog globals env
        (.whileStmt (.binop .lt (.var "bits") (.var "b"))
          [ .assign "total" (.binop .add (.binop .shl (.var "total") (.num 8)) (.index (.var "bytes") (.var "inp"))),
            .assign "inp" (.binop .add (.var "inp") (.num 1)),
            .assign "bits" (.binop .add (.var "bits") (.num 8)) ])
        (.cont eFin) ∧
      envLookup eFin "inp" = some (jsNumOfNat inp') ∧
      envLookup eFin "bits" = some (jsNumOfNat bits') ∧
      envLookup eFin "total" = some (jsNumOfNat total') ∧
      (∀ k, k ≠ "inp" → k ≠ "bits" → k ≠ "total" → envLookup eFin k = envLookup env k) := by
  suffices hgo : ∀ (k : Nat) (env : Env) (inp bits total : Nat),
      b - bits ≤ k →
      inp ≤ MAX_SAFE → bits ≤ MAX_SAFE →
      envLookup env "bytes" = some (.bytes bytes) →
      envLookup env "b" = some (jsNumOfNat b) →
      envLookup env "inp" = some (jsNumOfNat inp) →
      envLookup env "bits" = some (jsNumOfNat bits) →
      envLookup env "total" = some (jsNumOfNat total) →
      tsWhileFill bytes b inp bits total = .ok (inp', bits', total') →
      ∃ eFin,
        (∃ fuel, execWhileGo prog globals fuel env (.binop .lt (.var "bits") (.var "b"))
          [ .assign "total" (.binop .add (.binop .shl (.var "total") (.num 8)) (.index (.var "bytes") (.var "inp"))),
            .assign "inp" (.binop .add (.var "inp") (.num 1)),
            .assign "bits" (.binop .add (.var "bits") (.num 8)) ] = .ok (.cont eFin)) ∧
        envLookup eFin "inp" = some (jsNumOfNat inp') ∧
        envLookup eFin "bits" = some (jsNumOfNat bits') ∧
        envLookup eFin "total" = some (jsNumOfNat total') ∧
        (∀ name, name ≠ "inp" → name ≠ "bits" → name ≠ "total" → envLookup eFin name = envLookup env name) by
    rcases hgo (b - bits) env inp bits total (Nat.le_refl _) hinpS hbitsS hbytes hbVar hinp hbits htotal hts with
      ⟨eFin, ⟨fuel, hf⟩, h1, h2, h3, hpres⟩
    exact ⟨eFin, ⟨fuel + 1, by simp [execStmt, hf]⟩, h1, h2, h3, hpres⟩
  intro k; induction k with
  | zero =>
    intro env inp bits total hk _ hbitsS _ hbVar hinp hbits htotal hts
    have hge : ¬(bits < b) := by omega
    rw [tsWhileFill] at hts
    simp only [hge, ↓reduceIte] at hts
    cases hts
    have hcond : EvalTo prog globals env (.binop .lt (.var "bits") (.var "b")) (.bool false) := by
      have hc := @eval_lt_nat prog globals env _ _ _ _ (eval_var_local hbits) (eval_var_local hbVar) hbitsS hbSafe
      simpa [hge] using hc
    rcases hcond with ⟨fc, hfc⟩
    exact ⟨env, ⟨fc + 1, by simp [execWhileGo, hfc, bind, Except.bind]⟩, hinp, hbits, htotal, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    intro env inp bits total hk hinpS hbitsS hbytes hbVar hinp hbits htotal hts
    by_cases hlt : bits < b
    · rw [tsWhileFill] at hts
      simp only [hlt, ↓reduceIte] at hts
      cases hshl : tsShl32 total 8 with
      | error _ => rw [hshl] at hts; cases hts
      | ok shifted =>
        rw [hshl] at hts; dsimp only at hts
        cases hget : tsBytesGet bytes inp with
        | error _ => rw [hget] at hts; cases hts
        | ok byte =>
          rw [hget] at hts; dsimp only at hts
          cases htot' : tsAdd shifted byte with
          | error _ => rw [htot'] at hts; cases hts
          | ok total1 =>
            rw [htot'] at hts; dsimp only at hts
            cases hinp' : tsAdd inp 1 with
            | error _ => rw [hinp'] at hts; cases hts
            | ok inp1 =>
              rw [hinp'] at hts; dsimp only at hts
              cases hbits' : tsAdd bits 8 with
              | error _ => rw [hbits'] at hts; cases hts
              | ok bits1 =>
                rw [hbits'] at hts; dsimp only at hts
                have hcond : EvalTo prog globals env (.binop .lt (.var "bits") (.var "b")) (.bool true) := by
                  have hc := @eval_lt_nat prog globals env _ _ _ _ (eval_var_local hbits) (eval_var_local hbVar) hbitsS hbSafe
                  simpa [hlt] using hc
                have htotal_ev : EvalTo prog globals env
                    (.binop .add (.binop .shl (.var "total") (.num 8)) (.index (.var "bytes") (.var "inp")))
                    (jsNumOfNat total1) :=
                  eval_add_ts (eval_shl32_ts (eval_var_local htotal) (eval_num 8) hshl)
                              (eval_bytesGet_ts (eval_var_local hbytes) (eval_var_local hinp) hinpS hget)
                              htot'
                let env1 := envSet env "total" (jsNumOfNat total1)
                have hinp_ev : EvalTo prog globals env1 (.binop .add (.var "inp") (.num 1)) (jsNumOfNat inp1) :=
                  eval_add_ts (eval_var_local (by rw [envLookup_set_ne env (by decide), hinp])) (eval_num 1) hinp'
                let env2 := envSet env1 "inp" (jsNumOfNat inp1)
                have hbits_ev : EvalTo prog globals env2 (.binop .add (.var "bits") (.num 8)) (jsNumOfNat bits1) :=
                  eval_add_ts (eval_var_local (by rw [envLookup_set_ne env1 (by decide), envLookup_set_ne env (by decide), hbits])) (eval_num 8) hbits'
                let env3 := envSet env2 "bits" (jsNumOfNat bits1)
                have hbody : ExecTo prog globals env
                    [ .assign "total" (.binop .add (.binop .shl (.var "total") (.num 8)) (.index (.var "bytes") (.var "inp"))),
                      .assign "inp" (.binop .add (.var "inp") (.num 1)),
                      .assign "bits" (.binop .add (.var "bits") (.num 8)) ] (.cont env3) :=
                  exec_seq (exec_assign htotal_ev)
                    (exec_seq (exec_assign hinp_ev)
                      (exec_seq (exec_assign hbits_ev) exec_nil))
                have hinp1S : inp1 ≤ MAX_SAFE := by
                  unfold tsAdd at hinp'; split at hinp' <;> cases hinp'
                  unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
                have hbits1S : bits1 ≤ MAX_SAFE := by
                  unfold tsAdd at hbits'; split at hbits' <;> cases hbits'
                  unfold MAX_SAFE CoreTS.MAX_SAFE_INT at *; omega
                have hbits1_eq : bits1 = bits + 8 := by
                  unfold tsAdd at hbits'; split at hbits' <;> cases hbits'; rfl
                have hbytes3 : envLookup env3 "bytes" = some (.bytes bytes) := by
                  simp [env3, env2, env1, envLookup_set_ne, hbytes]
                have hbVar3 : envLookup env3 "b" = some (jsNumOfNat b) := by
                  simp [env3, env2, env1, envLookup_set_ne, hbVar]
                have hinp3 : envLookup env3 "inp" = some (jsNumOfNat inp1) := by
                  simp [env3, env2, envLookup_set_ne, envLookup_set_eq]
                have hbits3 : envLookup env3 "bits" = some (jsNumOfNat bits1) := by
                  simp [env3, envLookup_set_eq]
                have htot3 : envLookup env3 "total" = some (jsNumOfNat total1) := by
                  simp [env3, env2, env1, envLookup_set_ne, envLookup_set_eq]
                rcases ih env3 inp1 bits1 total1 (by omega) hinp1S hbits1S hbytes3 hbVar3 hinp3 hbits3 htot3 hts with
                  ⟨eFin, ⟨fRest, hRest⟩, hf1, hf2, hf3, hfPres⟩
                rcases hcond with ⟨fc, hfc⟩
                rcases hbody with ⟨fb, hfb⟩
                refine ⟨eFin, ⟨max (max fc fb) fRest + 1, ?_⟩, hf1, hf2, hf3, ?_⟩
                · simp only [execWhileGo,
                             evalExpr_mono (Nat.le_trans (Nat.le_max_left fc fb) (Nat.le_max_left _ fRest)) hfc,
                             execStmts_mono (Nat.le_trans (Nat.le_max_right fc fb) (Nat.le_max_left _ fRest)) hfb,
                             execWhileGo_mono (Nat.le_max_right (max fc fb) fRest) hRest, bind, Except.bind]
                · intro name hn1 hn2 hn3
                  rw [hfPres name hn1 hn2 hn3]
                  rw [envLookup_set_ne env2 hn2.symm, envLookup_set_ne env1 hn1.symm, envLookup_set_ne env hn3.symm]
    · rw [tsWhileFill] at hts
      simp only [hlt, ↓reduceIte] at hts
      cases hts
      have hcond : EvalTo prog globals env (.binop .lt (.var "bits") (.var "b")) (.bool false) := by
        have hc := @eval_lt_nat prog globals env _ _ _ _ (eval_var_local hbits) (eval_var_local hbVar) hbitsS hbSafe
        simpa [hlt] using hc
      rcases hcond with ⟨fc, hfc⟩
      exact ⟨env, ⟨fc + 1, by simp [execWhileGo, hfc, bind, Except.bind]⟩, hinp, hbits, htotal, fun _ _ _ _ => rfl⟩

end CoreJS.Rules
