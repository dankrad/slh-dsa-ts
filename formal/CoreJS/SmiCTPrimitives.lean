import CoreJS.SmiCTProofs
import CoreJS.DistGlobals
import CoreJS.BridgePrimitives
import Proofs.Primitives

namespace CoreJS.SmiCT

open CoreTS
open CoreJS
open CoreJS.Rules
open CoreJS.DistGlobals
open Generated.DistAst

/-! ## Dist-Specialized Symbolic Smi+CT Hoare Logic (EnvOK) -/

def NoGlob (env : Env) : Prop :=
  ∀ x, envLookup distGlobals x ≠ none → envLookup env x = none

def EnvOK (env : Env) (aenv : AbsEnv) : Prop :=
  NoGlob env ∧ ∀ x av, absLookup aenv x = some av → ∃ v, envLookup env x = some v ∧ ValMatches v av

inductive StmtOK : StmtRes → AbsStmtRes → Prop where
  | cont {env aenv} : EnvOK env aenv → StmtOK (.cont env) (.cont aenv)
  | returned {v av} : ValMatches v av → StmtOK (.returned v) (.returned av)

private theorem noGlob_decl {env x v} (hg : NoGlob env) (hx : envLookup distGlobals x = none) :
    NoGlob (envDecl env x v) := by
  intro y hy; simp only [envDecl, envLookup]
  by_cases hxy : (x == y) = true
  · have : x = y := beq_iff_eq.mp hxy; subst this; exact absurd hx hy
  · simp only [hxy, Bool.false_eq_true, ↓reduceIte]; exact hg y hy

private theorem noGlob_set {env x v} (hg : NoGlob env) (hx : envLookup distGlobals x = none) :
    NoGlob (envSet env x v) := by
  intro y hy
  have hgo : ∀ e, envLookup e y = none → envLookup (envSet e x v) y = none := by
    intro e; induction e with
    | nil =>
      intro _; simp only [envSet, envLookup]
      by_cases hxy : (x == y) = true
      · have : x = y := beq_iff_eq.mp hxy; subst this; exact absurd hx hy
      · simp [hxy]
    | cons p rest ih =>
      intro he; simp only [envLookup] at he
      by_cases hpy : (p.1 == y) = true
      · simp only [hpy, ↓reduceIte] at he; cases he
      · simp only [hpy, Bool.false_eq_true, ↓reduceIte] at he
        simp only [envSet]
        by_cases hpx : (p.1 == x) = true
        · simp only [hpx, ↓reduceIte, envLookup]
          by_cases hxy : (x == y) = true
          · have : x = y := beq_iff_eq.mp hxy; subst this; exact absurd hx hy
          · have hpeq : p.1 = x := beq_iff_eq.mp hpx; simp only [hpeq, hxy, Bool.false_eq_true, ↓reduceIte]; exact he
        · simp only [hpx, Bool.false_eq_true, ↓reduceIte, envLookup, hpy]; exact ih he
  exact hgo env (hg y hy)

private theorem envOK_decl {env aenv x v av} (h : EnvOK env aenv) (hx : envLookup distGlobals x = none)
    (hmv : ValMatches v av) : EnvOK (envDecl env x v) (absDecl aenv x av) := by
  refine ⟨noGlob_decl h.1 hx, fun y ay hy => ?_⟩
  simp only [absDecl, absLookup] at hy; simp only [envDecl, envLookup]
  by_cases hxy : (x == y) = true
  · simp only [hxy, ↓reduceIte, Option.some.injEq] at hy; subst hy; exact ⟨v, by simp [hxy], hmv⟩
  · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact h.2 y ay hy

private theorem envOK_set {env aenv x v av} (h : EnvOK env aenv) (hx : envLookup distGlobals x = none)
    (hmv : ValMatches v av) : EnvOK (envSet env x v) (absSet aenv x av) := by
  have h1 := noGlob_set (v := v) h.1 hx
  have hlookup_set_eq : ∀ e : Env, envLookup (envSet e x v) x = some v := by
    intro e; induction e with
    | nil => simp [envSet, envLookup]
    | cons p rest ih =>
      simp only [envSet]
      by_cases hpx : (p.1 == x) = true
      · simp [hpx, envLookup]
      · simp [hpx, envLookup, ih]
  have hlookup_set_ne : ∀ (e : Env) y, (x == y) = false → envLookup (envSet e x v) y = envLookup e y := by
    intro e y hne; induction e with
    | nil => simp [envSet, envLookup, hne]
    | cons p rest ih =>
      simp only [envSet]
      by_cases hpx : (p.1 == x) = true
      · have hpy : (p.1 == y) = false := by
          have : p.1 = x := beq_iff_eq.mp hpx; rw [this]; exact hne
        simp [hpx, envLookup, hpy]
      · simp only [hpx, Bool.false_eq_true, ↓reduceIte, envLookup]
        by_cases hpy : (p.1 == y) = true <;> simp [hpy, ih]
  have habs_set_eq : ∀ ae : AbsEnv, absLookup (absSet ae x av) x = some av := by
    intro ae; induction ae with
    | nil => simp [absSet, absLookup]
    | cons p rest ih =>
      simp only [absSet]
      by_cases hpx : (p.1 == x) = true
      · simp [hpx, absLookup]
      · simp [hpx, absLookup, ih]
  have habs_set_ne : ∀ (ae : AbsEnv) y, (x == y) = false → absLookup (absSet ae x av) y = absLookup ae y := by
    intro ae y hne; induction ae with
    | nil => simp [absSet, absLookup, hne]
    | cons p rest ih =>
      simp only [absSet]
      by_cases hpx : (p.1 == x) = true
      · have hpy : (p.1 == y) = false := by
          have : p.1 = x := beq_iff_eq.mp hpx; rw [this]; exact hne
        simp [hpx, absLookup, hpy]
      · simp only [hpx, Bool.false_eq_true, ↓reduceIte, absLookup]
        by_cases hpy : (p.1 == y) = true <;> simp [hpy, ih]
  refine ⟨h1, fun y ay hy => ?_⟩
  by_cases hxy : (x == y) = true
  · have : x = y := beq_iff_eq.mp hxy; subst this
    rw [habs_set_eq] at hy; cases hy; exact ⟨v, hlookup_set_eq env, hmv⟩
  · have hne : (x == y) = false := Bool.eq_false_iff.mpr hxy
    rw [habs_set_ne aenv y hne] at hy; rw [hlookup_set_ne env y hne]; exact h.2 y ay hy

private theorem envOK_zip_rev {ps : List String} {vs : List JSVal} {avs : List AbsVal}
    (hng : ∀ x ∈ ps, envLookup distGlobals x = none)
    (hm : All2 ValMatches vs avs) :
    EnvOK ((ps.zip vs).reverse) ((ps.zip avs).reverse) := by
  have hgo : ∀ (ps : List String) vs avs env aenv,
      (∀ x ∈ ps, envLookup distGlobals x = none) →
      All2 ValMatches vs avs → EnvOK env aenv →
      EnvOK ((ps.zip vs).reverse ++ env) ((ps.zip avs).reverse ++ aenv) := by
    intro ps; induction ps with
    | nil => intro _ _ _ _ _ _ he; simpa using he
    | cons p ps ih =>
      intro vs avs env aenv hng0 ha he
      cases ha with
      | nil => simpa using he
      | cons hv htl =>
        simp only [List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ih _ _ _ _ (fun x hx => hng0 x (by simp [hx])) htl (envOK_decl he (hng0 p (by simp)) hv)
  simpa using hgo ps vs avs [] [] hng hm ⟨fun _ _ => rfl, fun _ _ h => by cases h⟩

def EnvSub (aenv1 aenv2 : AbsEnv) : Prop :=
  ∀ x av2, absLookup aenv2 x = some av2 → ∃ av1, absLookup aenv1 x = some av1 ∧ AbsLe av1 av2

theorem envOK_sub {env aenv1 aenv2} (h : EnvOK env aenv1) (hsub : EnvSub aenv1 aenv2) :
    EnvOK env aenv2 := by
  refine ⟨h.1, fun x av2 hx => ?_⟩
  rcases hsub x av2 hx with ⟨av1, h1, hle⟩
  rcases h.2 x av1 h1 with ⟨v, hv, hmv⟩
  exact ⟨v, hv, valMatches_le hmv hle⟩

theorem envSub_nil (aenv : AbsEnv) : EnvSub aenv [] := fun _ _ h => by cases h

theorem envSub_cons {aenv1 aenv2 : AbsEnv} {x : String} {av1 av2 : AbsVal}
    (hlk : absLookup aenv1 x = some av1) (hle : AbsLe av1 av2) (hrest : EnvSub aenv1 aenv2) :
    EnvSub aenv1 ((x, av2) :: aenv2) := by
  intro y ay hy; simp only [absLookup] at hy
  by_cases hxy : (x == y) = true
  · simp only [hxy, ↓reduceIte, Option.some.injEq] at hy; subst hy
    have : x = y := beq_iff_eq.mp hxy; subst this
    exact ⟨av1, hlk, hle⟩
  · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hy; exact hrest y ay hy

/-! ### Core CT Judgments on distProgram / distGlobals -/

def CTExpr (aenv : AbsEnv) (e : Expr) (av : AbsVal) (t : List LeakEvent) : Prop :=
  ∀ env, EnvOK env aenv → ∃ v, EvalCT distProgram distGlobals env e v t ∧ ValMatches v av

def CTList (aenv : AbsEnv) (es : List Expr) (avs : List AbsVal) (t : List LeakEvent) : Prop :=
  ∀ env, EnvOK env aenv → ∃ vs, EvalListCT distProgram distGlobals env es vs t ∧ All2 ValMatches vs avs

def CTFields (aenv : AbsEnv) (fs : List (String × Expr)) (afs : List (String × AbsVal)) (t : List LeakEvent) : Prop :=
  ∀ env, EnvOK env aenv → ∃ fvs, EvalFieldsCT distProgram distGlobals env fs fvs t ∧ FieldsMatch fvs afs

def CTStmt (aenv : AbsEnv) (s : Stmt) (ar : AbsStmtRes) (t : List LeakEvent) : Prop :=
  ∀ env, EnvOK env aenv → ∃ r, ExecStmtCT distProgram distGlobals env s r t ∧ StmtOK r ar

def CTStmts (aenv : AbsEnv) (ss : List Stmt) (ar : AbsStmtRes) (t : List LeakEvent) : Prop :=
  ∀ env, EnvOK env aenv → ∃ r, ExecCT distProgram distGlobals env ss r t ∧ StmtOK r ar

/-! ### Expression & Statement Rules -/

theorem ct_expr_weaken {aenv e av1 av2 t} (h : CTExpr aenv e av1 t) (hle : AbsLe av1 av2) :
    CTExpr aenv e av2 t :=
  fun env hm => let ⟨v, hv, hmv⟩ := h env hm; ⟨v, hv, valMatches_le hmv hle⟩

theorem ct_num {aenv} {n : Nat} (hlt : n < SMI_LIMIT) :
    CTExpr aenv (.num n) (.pubNum n) [] := by
  intro env _
  refine ⟨jsNumOfNat n, ⟨1, ?_⟩, .pubNum hlt⟩
  simp only [evalExprCT, jsNumOfNat, bind, Except.bind]
  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat n))) = .ok _ from checkSmiVal_nat hlt]; rfl

theorem ct_big {aenv} {n : Nat} : CTExpr aenv (.big n) (.pubBig (Int.ofNat n)) [] :=
  fun _ _ => ⟨.big (Int.ofNat n), ⟨1, rfl⟩, .pubBig (Int.ofNat n)⟩

theorem ct_bool {aenv} {b : Bool} : CTExpr aenv (.bool b) (.pubBool b) [] :=
  fun _ _ => ⟨.bool b, ⟨1, rfl⟩, .pubBool b⟩

theorem ct_var_local {aenv x av} (h : absLookup aenv x = some av) :
    CTExpr aenv (.var x) av [] := by
  intro env hm
  rcases hm.2 x av h with ⟨v, hv, hmv⟩
  exact ⟨v, ⟨1, by simp [evalExprCT, hv, valMatches_checkSmi hmv, bind, Except.bind]⟩, hmv⟩

theorem ct_var_global {aenv x v av} (hglob : envLookup distGlobals x = some v) (hmv : ValMatches v av) :
    CTExpr aenv (.var x) av [] := by
  intro env hm
  have hnone : envLookup env x = none := hm.1 x (by simp [hglob])
  exact ⟨v, ⟨1, by simp [evalExprCT, hnone, hglob, valMatches_checkSmi hmv, bind, Except.bind]⟩, hmv⟩

theorem ct_binop {aenv op e1 e2 av1 av2 av t1 t2}
    (h1 : CTExpr aenv e1 av1 t1) (h2 : CTExpr aenv e2 av2 t2)
    (hop : absBinOp op av1 av2 = some av) :
    CTExpr aenv (.binop op e1 e2) av (t1 ++ t2) := by
  intro env hm
  rcases h1 env hm with ⟨v1, ⟨f1, hv1⟩, hm1⟩
  rcases h2 env hm with ⟨v2, ⟨f2, hv2⟩, hm2⟩
  rcases absBinOp_sound hm1 hm2 hop with ⟨v, hbv, hcs, hmv⟩
  exact ⟨v, ⟨max f1 f2 + 1, by simp [evalExprCT, evalCT_mono (Nat.le_max_left f1 f2) hv1,
    evalCT_mono (Nat.le_max_right f1 f2) hv2, hbv, hcs, bind, Except.bind]⟩, hmv⟩

theorem ct_bitXor_byte {aenv e1 e2 h1 b t1 t2}
    (he1 : CTExpr aenv e1 (.secNum h1) t1) (he2 : CTExpr aenv e2 (.pubNum b) t2)
    (hh1 : h1 < 256) (hb : b < 256) :
    CTExpr aenv (.binop .bitXor e1 e2) (.secNum 255) (t1 ++ t2) := by
  intro env hm
  rcases he1 env hm with ⟨v1, ⟨f1, hv1⟩, hm1⟩
  rcases he2 env hm with ⟨v2, ⟨f2, hv2⟩, hm2⟩
  cases hm1 with | @secNum n1 _ hle1 _ => cases hm2 with | pubNum _ =>
  have h1u : n1 < 2 ^ 32 := by omega
  have h2u : b < 2 ^ 32 := by omega
  have hxor_lt : (n1 ^^^ b) < 256 := by
    have hbv : (BitVec.ofNat 8 n1 ^^^ BitVec.ofNat 8 b).toNat = n1 ^^^ b := by
      simp [BitVec.toNat_xor, Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 8), Nat.mod_eq_of_lt (by omega : b < 2 ^ 8)]
    rw [← hbv]; exact (BitVec.ofNat 8 n1 ^^^ BitVec.ofNat 8 b).isLt
  have hsmi : n1 ^^^ b < SMI_LIMIT := by unfold SMI_LIMIT; omega
  have hbv_eval : evalBinOp .bitXor (jsNumOfNat n1) (jsNumOfNat b) = .ok (jsNumOfNat (n1 ^^^ b)) := by
    simp only [evalBinOp, jsNumOfNat, jsNumOfInt, asSafeInt_ofNat (smi_lt_maxSafe (by unfold SMI_LIMIT; omega : n1 < SMI_LIMIT)),
      asSafeInt_ofNat (smi_lt_maxSafe (by unfold SMI_LIMIT; omega : b < SMI_LIMIT)), ecmaBitXor,
      ecmaToUint32_ofNat n1 h1u, ecmaToUint32_ofNat b h2u,
      ecmaToInt32_ofNat_lt _ (by omega : n1 ^^^ b < 2 ^ 31), bind, Except.bind]
  refine ⟨jsNumOfNat (n1 ^^^ b), ⟨max f1 f2 + 1, ?_⟩, .secNum (by omega) (by unfold SMI_LIMIT; omega)⟩
  simp only [evalExprCT, evalCT_mono (Nat.le_max_left f1 f2) hv1,
    evalCT_mono (Nat.le_max_right f1 f2) hv2, hbv_eval, checkSmiVal_nat hsmi, bind, Except.bind]

theorem ct_index_secBytes {aenv ea ei len idx ta ti}
    (ha : CTExpr aenv ea (.secBytes len) ta) (hi : CTExpr aenv ei (.pubNum idx) ti)
    (hlt : idx < len) (hidx : idx < SMI_LIMIT) :
    CTExpr aenv (.index ea ei) (.secNum 255) (ta ++ ti ++ [.byteIdx idx]) := by
  intro env hm
  rcases ha env hm with ⟨va, ⟨fa, hva⟩, hma⟩
  rcases hi env hm with ⟨vi, ⟨fi, hvi⟩, hmi⟩
  cases hma with | @secBytes bs _ hlen => cases hmi with | pubNum _ =>
  have hblt : idx < bs.length := by omega
  have hb255 : (bs[idx]'hblt).toNat ≤ 255 := by have := (bs[idx]'hblt).isLt; omega
  have hbsmi : (bs[idx]'hblt).toNat < SMI_LIMIT := by unfold SMI_LIMIT; omega
  have hsn : asSafeNat (Float64.ofSafeInt (Int.ofNat idx)) = .ok idx := asSafeNat_ofNat (smi_lt_maxSafe hidx)
  refine ⟨jsNumOfNat (bs[idx]'hblt).toNat, ⟨max fa fi + 1, ?_⟩, .secNum hb255 (by unfold SMI_LIMIT; omega)⟩
  simp only [evalExprCT, evalCT_mono (Nat.le_max_left fa fi) hva, evalCT_mono (Nat.le_max_right fa fi) hvi,
    jsNumOfNat, hsn, hblt, ↓reduceDIte, bind, Except.bind]
  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat (bs[idx]'hblt).toNat))) = .ok _ from checkSmiVal_nat hbsmi]; rfl

theorem ct_index_secArr {aenv ea ei len hi idx ta ti}
    (ha : CTExpr aenv ea (.secArr len hi) ta) (hi_e : CTExpr aenv ei (.pubNum idx) ti)
    (hlt : idx < len) (hidx : idx < SMI_LIMIT) (hhi : hi < SMI_LIMIT) :
    CTExpr aenv (.index ea ei) (.secNum hi) (ta ++ ti ++ [.arrIdx idx]) := by
  intro env hm
  rcases ha env hm with ⟨va, ⟨fa, hva⟩, hma⟩
  rcases hi_e env hm with ⟨vi, ⟨fi, hvi⟩, hmi⟩
  cases hma with | @secArr xs _ _ hlen _ hall => cases hmi with | pubNum _ =>
  have hxlt : idx < xs.length := by omega
  rcases hall (xs[idx]'hxlt) (List.getElem_mem hxlt) with ⟨n, hn, hle⟩
  have hsn : asSafeNat (Float64.ofSafeInt (Int.ofNat idx)) = .ok idx := asSafeNat_ofNat (smi_lt_maxSafe hidx)
  refine ⟨jsNumOfNat n, ⟨max fa fi + 1, ?_⟩, .secNum hle hhi⟩
  simp only [evalExprCT, evalCT_mono (Nat.le_max_left fa fi) hva, evalCT_mono (Nat.le_max_right fa fi) hvi,
    jsNumOfNat, hsn, hxlt, ↓reduceDIte, hn, bind, Except.bind]
  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat n))) = .ok _ from checkSmiVal_nat (by omega)]; rfl

theorem ct_index_pubArr {aenv ea ei ns idx ta ti}
    (ha : CTExpr aenv ea (.pubArr ns) ta) (hi_e : CTExpr aenv ei (.pubNum idx) ti)
    (hlt : idx < ns.length) (hidx : idx < SMI_LIMIT) (hval : ns[idx]'hlt < SMI_LIMIT) :
    CTExpr aenv (.index ea ei) (.pubNum (ns[idx]'hlt)) (ta ++ ti ++ [.arrIdx idx]) := by
  intro env hm
  rcases ha env hm with ⟨va, ⟨fa, hva⟩, hma⟩
  rcases hi_e env hm with ⟨vi, ⟨fi, hvi⟩, hmi⟩
  cases hma with | pubArr _ => cases hmi with | pubNum _ =>
  have hltm : idx < (ns.map jsNumOfNat).length := by simp [hlt]
  have hsn : asSafeNat (Float64.ofSafeInt (Int.ofNat idx)) = .ok idx := asSafeNat_ofNat (smi_lt_maxSafe hidx)
  refine ⟨jsNumOfNat (ns[idx]'hlt), ⟨max fa fi + 1, ?_⟩, .pubNum hval⟩
  simp only [evalExprCT, evalCT_mono (Nat.le_max_left fa fi) hva, evalCT_mono (Nat.le_max_right fa fi) hvi,
    jsNumOfNat, hsn, hltm, ↓reduceDIte, List.getElem_map, bind, Except.bind]
  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat (ns[idx]'hlt)))) = .ok _ from checkSmiVal_nat hval]; rfl

theorem ct_prop_length {aenv e len t} (he : CTExpr aenv e (.secBytes len) t) (hlt : len < SMI_LIMIT) :
    CTExpr aenv (.prop e "length") (.pubNum len) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  cases hmv with | @secBytes bs _ hlen =>
  exact ⟨jsNumOfNat len, ⟨f + 1, by simp only [evalExprCT, hv, hlen, hlt, ↓reduceIte, bind, Except.bind]⟩, .pubNum hlt⟩

theorem ct_prop_obj {aenv e afs field av t} (he : CTExpr aenv e (.obj afs) t) (hg : absObjGet afs field = some av) :
    CTExpr aenv (.prop e field) av t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  cases hmv with | obj hfm =>
  rcases objGet_matches hfm hg with ⟨fv, hfv, hmfv⟩
  exact ⟨fv, ⟨f + 1, by simp [evalExprCT, hv, hfv, valMatches_checkSmi hmfv, bind, Except.bind]⟩, hmfv⟩

theorem ct_list_nil {aenv} : CTList aenv [] [] [] := fun _ _ => ⟨[], ⟨1, rfl⟩, .nil⟩

theorem ct_list_cons {aenv e es av avs t ts} (h1 : CTExpr aenv e av t) (h2 : CTList aenv es avs ts) :
    CTList aenv (e :: es) (av :: avs) (t ++ ts) := by
  intro env hm
  rcases h1 env hm with ⟨v, ⟨f1, hv⟩, hmv⟩
  rcases h2 env hm with ⟨vs, ⟨f2, hvs⟩, hmvs⟩
  exact ⟨v :: vs, ⟨max f1 f2 + 1, by simp [evalExprListCT, evalCT_mono (Nat.le_max_left f1 f2) hv,
    evalListCT_mono (Nat.le_max_right f1 f2) hvs, bind, Except.bind]⟩, .cons hmv hmvs⟩

theorem ct_fields_nil {aenv} : CTFields aenv [] [] [] := fun _ _ => ⟨[], ⟨1, rfl⟩, .nil⟩

theorem ct_fields_cons {aenv k e fs av afs t ts} (h1 : CTExpr aenv e av t) (h2 : CTFields aenv fs afs ts) :
    CTFields aenv ((k, e) :: fs) ((k, av) :: afs) (t ++ ts) := by
  intro env hm
  rcases h1 env hm with ⟨v, ⟨f1, hv⟩, hmv⟩
  rcases h2 env hm with ⟨fvs, ⟨f2, hfvs⟩, hmfvs⟩
  exact ⟨(k, v) :: fvs, ⟨max f1 f2 + 1, by simp [evalFieldsCT, evalCT_mono (Nat.le_max_left f1 f2) hv,
    evalFieldsCT_mono (Nat.le_max_right f1 f2) hfvs, bind, Except.bind]⟩, .cons hmv hmfvs⟩

theorem ct_obj {aenv fs afs t} (h : CTFields aenv fs afs t) : CTExpr aenv (.obj fs) (.obj afs) t := by
  intro env hm; rcases h env hm with ⟨fvs, ⟨f, hfvs⟩, hmfvs⟩
  exact ⟨.obj fvs, ⟨f + 1, by simp [evalExprCT, hfvs, bind, Except.bind]⟩, .obj hmfvs⟩

theorem ct_arr_nil {aenv} : CTExpr aenv (.arr []) (.secArr 0 0) [] :=
  fun _ _ => ⟨.arr [], ⟨2, rfl⟩, .secArr rfl (by unfold SMI_LIMIT; omega) (fun _ h => by cases h)⟩

theorem ct_arr_secNum {aenv es avs maxHi t} (h : CTList aenv es avs t)
    (hall : avs.all absIsSmiNum = true) (hmax : avs.foldl (fun acc v => max acc (absNumBound v)) 0 = maxHi) :
    CTExpr aenv (.arr es) (.secArr avs.length maxHi) t := by
  intro env hm; rcases h env hm with ⟨vs, ⟨f, hvs⟩, hmvs⟩
  have hfold : ∀ (init : Nat) (l : List AbsVal), init < SMI_LIMIT → l.all absIsSmiNum = true →
      l.foldl (fun acc v => max acc (absNumBound v)) init < SMI_LIMIT ∧
      ∀ v ∈ l, absNumBound v ≤ l.foldl (fun acc v => max acc (absNumBound v)) init := by
    have hle_init : ∀ (xs : List AbsVal) m k, m ≤ k → m ≤ xs.foldl (fun acc v => max acc (absNumBound v)) k := by
      intro xs; induction xs with
      | nil => intro _ _ h; exact h
      | cons y ys ih => intro m k h; simp only [List.foldl_cons]; exact ih m _ (by omega)
    intro init l; induction l generalizing init with
    | nil => intro h0 _; exact ⟨h0, fun _ h => by cases h⟩
    | cons x rest ih =>
      intro h0 ha; simp only [List.all_cons, Bool.and_eq_true] at ha
      have hx : absNumBound x < SMI_LIMIT := by cases x <;> simp [absIsSmiNum, absNumBound] at ha ⊢; all_goals exact ha.1
      rcases ih (max init (absNumBound x)) (by omega) ha.2 with ⟨hf, haF⟩
      refine ⟨by simpa [List.foldl_cons] using hf, fun v hv => ?_⟩
      simp only [List.mem_cons] at hv; rcases hv with rfl | hmem
      · simp only [List.foldl_cons]; exact hle_init rest _ _ (by omega)
      · simpa [List.foldl_cons] using haF v hmem
  rcases hfold 0 avs (by unfold SMI_LIMIT; omega) hall with ⟨hmaxLt, hmaxGe⟩
  rw [hmax] at hmaxLt hmaxGe
  have hmem : ∀ v ∈ vs, ∃ n : Nat, v = jsNumOfNat n ∧ n ≤ maxHi := by
    have hgo : ∀ {vs avs}, All2 ValMatches vs avs →
        (∀ av ∈ avs, absNumBound av ≤ maxHi) → avs.all absIsSmiNum = true →
        ∀ v ∈ vs, ∃ n : Nat, v = jsNumOfNat n ∧ n ≤ maxHi := by
      intro vs avs ha2 hge ha; induction ha2 with
      | nil => intro _ hv; cases hv
      | @cons a0 b0 as0 bs0 hhd htl ih =>
        simp only [List.all_cons, Bool.and_eq_true] at ha
        intro v hv; simp only [List.mem_cons] at hv; rcases hv with rfl | hv
        · have hge0 := hge b0 (by simp)
          cases hhd with
          | @pubNum n _ => exact ⟨n, rfl, hge0⟩
          | @secNum n hi hle _ => exact ⟨n, rfl, Nat.le_trans hle hge0⟩
          | _ => simp [absIsSmiNum] at ha
        · exact ih (fun x hx => hge x (by simp [hx])) ha.2 v hv
    exact hgo hmvs hmaxGe hall
  exact ⟨.arr vs, ⟨f + 1, by simp [evalExprCT, hvs, bind, Except.bind]⟩, .secArr hmvs.length_eq hmaxLt hmem⟩

theorem ct_arr_secBytes {aenv es} {lens : List Nat} {t}
    (h : CTList aenv es (lens.map AbsVal.secBytes) t) :
    CTExpr aenv (.arr es) (.secBytesArr lens) t := by
  intro env hm; rcases h env hm with ⟨vs, ⟨f, hvs⟩, hmvs⟩
  have hgo : ∀ {lens : List Nat} {vs}, All2 ValMatches vs (lens.map AbsVal.secBytes) →
      ∀ (i : Nat) (h1 : i < vs.length) (h2 : i < lens.length),
        ∃ bs, vs[i]'h1 = .bytes bs ∧ bs.length = lens[i]'h2 := by
    intro lens; induction lens with
    | nil => intro _ _ i _ h2; simp at h2
    | cons l ls ih =>
      intro vs ha; cases ha with
      | cons hhd htl =>
        intro i h1 h2; cases i with
        | zero => cases hhd with | secBytes hlen => exact ⟨_, rfl, hlen⟩
        | succ j => exact ih htl j (by simp at h1; omega) (by simp at h2; omega)
  exact ⟨.arr vs, ⟨f + 1, by simp [evalExprCT, hvs, bind, Except.bind]⟩,
    .secBytesArr (by simpa using hmvs.length_eq) (hgo hmvs)⟩

theorem ct_builtin {aenv fname es avs av t} (hes : CTList aenv es avs t) (hbi : absBuiltin fname avs = some av) :
    CTExpr aenv (.call fname es) av t := by
  intro env hm; rcases hes env hm with ⟨vs, ⟨f, hvs⟩, hmvs⟩
  rcases absBuiltin_sound hmvs hbi with ⟨r, v, h1, h2, hcs, hmv⟩
  exact ⟨v, ⟨f + 1, by simp [evalExprCT, hvs, h1, h2, hcs, bind, Except.bind]⟩, hmv⟩

theorem ct_call_fn {aenv fname fn es avs av ta tb}
    (hnotbi : isBuiltinName fname = false) (hfn : lookupFn distProgram.fns fname = some fn)
    (har : fn.params.length = avs.length)
    (hng : ∀ x ∈ fn.params, envLookup distGlobals x = none)
    (hes : CTList aenv es avs ta)
    (hbody : CTStmts ((fn.params.zip avs).reverse) fn.body (.returned av) tb) :
    CTExpr aenv (.call fname es) av (ta ++ tb) := by
  intro env hm
  rcases hes env hm with ⟨vs, ⟨f1, hvs⟩, hmvs⟩
  rcases hbody ((fn.params.zip vs).reverse) (envOK_zip_rev hng hmvs) with ⟨r, ⟨f2, hr⟩, hmr⟩
  cases hmr with | returned hmv =>
  have hebi : evalBuiltinCall fname vs = none := evalBuiltinCall_none_of_not_builtin hnotbi
  have harv : (fn.params.length != vs.length) = false := by rw [hmvs.length_eq, har]; simp
  exact ⟨_, ⟨max f1 f2 + 1, by simp [evalExprCT, evalListCT_mono (Nat.le_max_left f1 f2) hvs,
    hebi, hfn, harv, execStmtsCT_mono (Nat.le_max_right f1 f2) hr, valMatches_checkSmi hmv, bind, Except.bind]⟩, hmv⟩

theorem ct_math_floor_div {aenv e1 e2 a b t1 t2}
    (h1 : CTExpr aenv e1 (.pubNum a) t1) (h2 : CTExpr aenv e2 (.pubNum b) t2)
    (hb : b > 0) (ha : a < SMI_LIMIT) (hblt : b < SMI_LIMIT) :
    CTExpr aenv (.mcall (.var "Math") "floor" [.binop .div e1 e2]) (.pubNum (a / b)) (t1 ++ t2) := by
  intro env hm
  rcases h1 env hm with ⟨v1, ⟨f1, hv1⟩, hm1⟩
  rcases h2 env hm with ⟨v2, ⟨f2, hv2⟩, hm2⟩
  cases hm1; cases hm2
  have hqlt : a / b < SMI_LIMIT := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hfl := Float64.floor_divNat_exact a b (by unfold MAX_SAFE SMI_LIMIT at *; omega) hb (by unfold MAX_SAFE SMI_LIMIT at *; omega)
  have hsn1 : asSafeNat (Float64.ofSafeInt (Int.ofNat a)) = .ok a := asSafeNat_ofNat (smi_lt_maxSafe ha)
  have hsn2 : asSafeNat (Float64.ofSafeInt (Int.ofNat b)) = .ok b := asSafeNat_ofNat (smi_lt_maxSafe hblt)
  have hcsq : checkSafeInt (Int.ofNat (a / b)) = .ok (jsNumOfNat (a / b)) := checkSafeInt_ofNat (smi_lt_maxSafe hqlt)
  refine ⟨jsNumOfNat (a / b), ⟨max f1 f2 + 1, ?_⟩, .pubNum hqlt⟩
  simp only [evalExprCT, evalCT_mono (Nat.le_max_left f1 f2) hv1, evalCT_mono (Nat.le_max_right f1 f2) hv2,
    jsNumOfNat, hsn1, hsn2, hb, ↓reduceIte, hfl, hcsq, bind, Except.bind]
  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat (a / b)))) = .ok _ from checkSmiVal_nat hqlt]; rfl

theorem ct_cond_pub {aenv c e1 e2 av tc} {b : Bool}
    (hc : CTExpr aenv c (.pubBool b) tc)
    (h1 : b = true → ∃ t, CTExpr aenv e1 av t)
    (h2 : b = false → ∃ t, CTExpr aenv e2 av t) :
    ∃ t, CTExpr aenv (.cond c e1 e2) av t := by
  cases b with
  | true =>
    rcases h1 rfl with ⟨t1, ht1⟩
    refine ⟨tc ++ [.branch true] ++ t1, fun env hm => ?_⟩
    rcases hc env hm with ⟨vc, ⟨f1, hvc⟩, hmc⟩; cases hmc
    rcases ht1 env hm with ⟨v1, ⟨f2, hv1⟩, hm1⟩
    exact ⟨v1, ⟨max f1 f2 + 1, by simp [evalExprCT, evalCT_mono (Nat.le_max_left f1 f2) hvc,
      evalCT_mono (Nat.le_max_right f1 f2) hv1, bind, Except.bind]⟩, hm1⟩
  | false =>
    rcases h2 rfl with ⟨t2, ht2⟩
    refine ⟨tc ++ [.branch false] ++ t2, fun env hm => ?_⟩
    rcases hc env hm with ⟨vc, ⟨f1, hvc⟩, hmc⟩; cases hmc
    rcases ht2 env hm with ⟨v2, ⟨f2, hv2⟩, hm2⟩
    exact ⟨v2, ⟨max f1 f2 + 1, by simp [evalExprCT, evalCT_mono (Nat.le_max_left f1 f2) hvc,
      evalCT_mono (Nat.le_max_right f1 f2) hv2, bind, Except.bind]⟩, hm2⟩

/-! ### Statement & Loop Rules -/

theorem ct_nil {aenv} : CTStmts aenv [] (.cont aenv) [] :=
  fun env hm => ⟨.cont env, ⟨1, rfl⟩, .cont hm⟩

theorem ct_weaken_post {aenv ss aenv1 aenv2 t} (hsub : EnvSub aenv1 aenv2) (h : CTStmts aenv ss (.cont aenv1) t) :
    CTStmts aenv ss (.cont aenv2) t := by
  intro env hm; rcases h env hm with ⟨r, hr, hmr⟩
  cases hmr with | cont hm1 => exact ⟨_, hr, .cont (envOK_sub hm1 hsub)⟩

theorem ct_seq {aenv aenv1 s rest ar t1 t2}
    (hs : CTStmt aenv s (.cont aenv1) t1) (hrest : CTStmts aenv1 rest ar t2) :
    CTStmts aenv (s :: rest) ar (t1 ++ t2) := by
  intro env hm
  rcases hs env hm with ⟨r1, ⟨f1, hr1⟩, hmr1⟩; cases hmr1 with | cont hm1 =>
  rcases hrest _ hm1 with ⟨r2, ⟨f2, hr2⟩, hmr2⟩
  exact ⟨r2, ⟨max f1 f2 + 1, by simp [execStmtsCT, execStmtCT_mono (Nat.le_max_left f1 f2) hr1,
    execStmtsCT_mono (Nat.le_max_right f1 f2) hr2, bind, Except.bind]⟩, hmr2⟩

theorem ct_seq_ret {aenv s rest av t} (hs : CTStmt aenv s (.returned av) t) :
    CTStmts aenv (s :: rest) (.returned av) t := by
  intro env hm; rcases hs env hm with ⟨r1, ⟨f1, hr1⟩, hmr1⟩
  cases hmr1 with | returned hmv => exact ⟨.returned _, ⟨f1 + 1, by simp [execStmtsCT, hr1]⟩, .returned hmv⟩

theorem ct_seq_ex {aenv aenv1 s rest ar}
    (hs : ∃ t1, CTStmt aenv s (.cont aenv1) t1) (hrest : ∃ t2, CTStmts aenv1 rest ar t2) :
    ∃ t, CTStmts aenv (s :: rest) ar t :=
  let ⟨_, h1⟩ := hs; let ⟨_, h2⟩ := hrest; ⟨_, ct_seq h1 h2⟩

theorem ct_decl {aenv x e av t} (hx : envLookup distGlobals x = none) (he : CTExpr aenv e av t) :
    CTStmt aenv (.decl x e) (.cont (absDecl aenv x av)) t := by
  intro env hm; rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  exact ⟨.cont (envDecl env x v), ⟨f + 1, by simp [execStmtCT, hv, bind, Except.bind]⟩, .cont (envOK_decl hm hx hmv)⟩

theorem ct_assign {aenv x e av t} (hx : envLookup distGlobals x = none) (he : CTExpr aenv e av t) :
    CTStmt aenv (.assign x e) (.cont (absSet aenv x av)) t := by
  intro env hm; rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  exact ⟨.cont (envSet env x v), ⟨f + 1, by simp [execStmtCT, hv, bind, Except.bind]⟩, .cont (envOK_set hm hx hmv)⟩

theorem ct_ret {aenv e av t} (he : CTExpr aenv e av t) : CTStmt aenv (.ret e) (.returned av) t := by
  intro env hm; rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  exact ⟨.returned v, ⟨f + 1, by simp [execStmtCT, hv, bind, Except.bind]⟩, .returned hmv⟩

theorem ct_push_secNum {aenv x e len hi h2 t}
    (hx : envLookup distGlobals x = none)
    (he : CTExpr aenv e (.secNum h2) t) (hlk : absLookup aenv x = some (.secArr len hi))
    (hhi : hi < SMI_LIMIT) (hh2 : h2 < SMI_LIMIT) :
    CTStmt aenv (.push x e) (.cont (absSet aenv x (.secArr (len + 1) (max hi h2)))) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  rcases hm.2 x _ hlk with ⟨vx, hvlk, hmx⟩
  cases hmx with | @secArr xs _ _ hlen _ hall => cases hmv with | @secNum m _ hle _ =>
  refine ⟨.cont (envSet env x (.arr (xs ++ [jsNumOfNat m]))),
    ⟨f + 1, by simp [execStmtCT, hv, hvlk, bind, Except.bind]⟩, .cont (envOK_set hm hx ?_)⟩
  refine .secArr (by simp [hlen]) (by omega) (fun u hu => ?_)
  simp only [List.mem_append, List.mem_singleton] at hu; rcases hu with hu | rfl
  · rcases hall u hu with ⟨k, rfl, hk⟩; exact ⟨k, rfl, by omega⟩
  · exact ⟨m, rfl, by omega⟩

theorem ct_push_pubNum {aenv x e len hi n t}
    (hx : envLookup distGlobals x = none)
    (he : CTExpr aenv e (.pubNum n) t) (hlk : absLookup aenv x = some (.secArr len hi))
    (hhi : hi < SMI_LIMIT) (hn : n < SMI_LIMIT) :
    CTStmt aenv (.push x e) (.cont (absSet aenv x (.secArr (len + 1) (max hi n)))) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  rcases hm.2 x _ hlk with ⟨vx, hvlk, hmx⟩
  cases hmx with | @secArr xs _ _ hlen _ hall => cases hmv with | pubNum _ =>
  refine ⟨.cont (envSet env x (.arr (xs ++ [jsNumOfNat n]))),
    ⟨f + 1, by simp [execStmtCT, hv, hvlk, bind, Except.bind]⟩, .cont (envOK_set hm hx ?_)⟩
  refine .secArr (by simp [hlen]) (by omega) (fun u hu => ?_)
  simp only [List.mem_append, List.mem_singleton] at hu; rcases hu with hu | rfl
  · rcases hall u hu with ⟨k, rfl, hk⟩; exact ⟨k, rfl, by omega⟩
  · exact ⟨n, rfl, by omega⟩

theorem ct_push_empty_secBytes {aenv x e hi blen t}
    (hx : envLookup distGlobals x = none)
    (he : CTExpr aenv e (.secBytes blen) t) (hlk : absLookup aenv x = some (.secArr 0 hi)) :
    CTStmt aenv (.push x e) (.cont (absSet aenv x (.secBytesArr [blen]))) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  rcases hm.2 x _ hlk with ⟨vx, hvlk, hmx⟩
  cases hmx with | @secArr xs _ _ hlen _ _ => cases hmv with | @secBytes bs _ hbl =>
  have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen
  refine ⟨.cont (envSet env x (.arr (xs ++ [.bytes bs]))),
    ⟨f + 1, by simp [execStmtCT, hv, hvlk, bind, Except.bind]⟩, .cont (envOK_set hm hx ?_)⟩
  rw [hxs]; exact .secBytesArr (by simp) (fun i h1 h2 => ⟨bs, by simp, by simp [hbl]⟩)

theorem ct_push_secBytesArr {aenv x e lens blen t}
    (hx : envLookup distGlobals x = none)
    (he : CTExpr aenv e (.secBytes blen) t) (hlk : absLookup aenv x = some (.secBytesArr lens)) :
    CTStmt aenv (.push x e) (.cont (absSet aenv x (.secBytesArr (lens ++ [blen])))) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  rcases hm.2 x _ hlk with ⟨vx, hvlk, hmx⟩
  cases hmx with | @secBytesArr xs _ hlen hall => cases hmv with | @secBytes bs _ hbl =>
  refine ⟨.cont (envSet env x (.arr (xs ++ [.bytes bs]))),
    ⟨f + 1, by simp [execStmtCT, hv, hvlk, bind, Except.bind]⟩, .cont (envOK_set hm hx ?_)⟩
  refine .secBytesArr (by simp [hlen]) (fun i h1 h2 => ?_)
  by_cases hlt : i < xs.length
  · rcases hall i hlt (by omega) with ⟨bs0, hbs0, hbl0⟩
    exact ⟨bs0, by rw [List.getElem_append_left hlt]; exact hbs0, by rw [List.getElem_append_left (by omega)]; exact hbl0⟩
  · have heq : i = xs.length := by simp at h1; omega
    subst heq; exact ⟨bs, by simp, by simp [hlen, hbl]⟩

theorem ct_if_pub {aenv c tb eb ar tc} {b : Bool}
    (hc : CTExpr aenv c (.pubBool b) tc)
    (ht : b = true → ∃ t, CTStmts aenv tb ar t)
    (he : b = false → ∃ t, CTStmts aenv eb ar t) :
    ∃ t, CTStmt aenv (.ifStmt c tb eb) ar t := by
  cases b with
  | true =>
    rcases ht rfl with ⟨t1, h1⟩
    refine ⟨tc ++ [.branch true] ++ t1, fun env hm => ?_⟩
    rcases hc env hm with ⟨vc, ⟨f1, hvc⟩, hmc⟩; cases hmc
    rcases h1 env hm with ⟨r, ⟨f2, hr⟩, hmr⟩
    exact ⟨r, ⟨max f1 f2 + 1, by simp [execStmtCT, evalCT_mono (Nat.le_max_left f1 f2) hvc,
      execStmtsCT_mono (Nat.le_max_right f1 f2) hr, bind, Except.bind]⟩, hmr⟩
  | false =>
    rcases he rfl with ⟨t2, h2⟩
    refine ⟨tc ++ [.branch false] ++ t2, fun env hm => ?_⟩
    rcases hc env hm with ⟨vc, ⟨f1, hvc⟩, hmc⟩; cases hmc
    rcases h2 env hm with ⟨r, ⟨f2, hr⟩, hmr⟩
    exact ⟨r, ⟨max f1 f2 + 1, by simp [execStmtCT, evalCT_mono (Nat.le_max_left f1 f2) hvc,
      execStmtsCT_mono (Nat.le_max_right f1 f2) hr, bind, Except.bind]⟩, hmr⟩

theorem ct_forRange_ex {aenv var ce n body tc}
    (inv : Nat → AbsEnv)
    (hvar : envLookup distGlobals var = none)
    (hc : CTExpr aenv ce (.pubNum n) tc)
    (hn : n < SMI_LIMIT)
    (hinit : EnvSub (absDecl aenv var (.pubNum 0)) (inv 0))
    (hstep : ∀ i < n, ∃ tb,
      CTStmts (absSet (inv i) var (.pubNum i)) body (.cont (inv (i + 1))) tb) :
    ∃ t, CTStmt aenv (.forRange var ce body) (.cont (inv n)) t := by
  let tbody : Nat → List LeakEvent := fun i =>
    if h : i < n then Classical.choose (hstep i h) else []
  have hstep' : ∀ i < n, CTStmts (absSet (inv i) var (.pubNum i)) body (.cont (inv (i + 1))) (tbody i) := by
    intro i hi; simp only [tbody, hi, ↓reduceDIte]; exact Classical.choose_spec (hstep i hi)
  have hgo : ∀ rem i, i + rem = n → ∀ env, EnvOK env (inv i) →
      ∃ env', ExecForCT distProgram distGlobals env var i rem body (.cont env')
        ((List.range rem).flatMap (fun k => .branch true :: tbody (i + k)) ++ [.branch false]) ∧
        EnvOK env' (inv n) := by
    intro rem; induction rem with
    | zero =>
      intro i hi env hm
      have hin : i = n := by omega
      subst hin
      exact ⟨env, ⟨1, rfl⟩, hm⟩
    | succ rem ih =>
      intro i hi env hm
      have hilt : i < n := by omega
      rcases hstep' i hilt (envSet env var (jsNumOfNat i)) (envOK_set hm hvar (.pubNum (by omega))) with ⟨r1, ⟨f1, hr1⟩, hmr1⟩
      cases hmr1 with | cont hm1 =>
      rcases ih (i + 1) (by omega) _ hm1 with ⟨env2, ⟨f2, hr2⟩, hm2⟩
      refine ⟨env2, ⟨max f1 f2 + 1, ?_⟩, hm2⟩
      simp only [execForRangeCT, execStmtsCT_mono (Nat.le_max_left f1 f2) hr1,
        execForCT_mono (Nat.le_max_right f1 f2) hr2, bind, Except.bind]
      congr 2; rw [List.range_succ_eq_map]; simp only [List.flatMap_cons, List.flatMap_map, List.cons_append, List.append_assoc, Nat.add_zero]
      have hmap : ((List.range rem).flatMap (fun k => LeakEvent.branch true :: tbody (i + 1 + k))) =
          ((List.range rem).flatMap (fun x => LeakEvent.branch true :: tbody (i + (x + 1)))) := by
        congr 1; funext k; simp only [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hmap, List.nil_append]
  refine ⟨tc ++ (List.range n).flatMap (fun i => .branch true :: tbody i) ++ [.branch false], fun env hm => ?_⟩
  rcases hc env hm with ⟨vc, ⟨f1, hvc⟩, hmc⟩; cases hmc
  have h0 : EnvOK (envDecl env var (jsNumOfNat 0)) (inv 0) :=
    envOK_sub (envOK_decl hm hvar (.pubNum (by unfold SMI_LIMIT; omega))) hinit
  rcases hgo n 0 (by omega) (envDecl env var (jsNumOfNat 0)) h0 with ⟨env', ⟨f2, hfr⟩, hm'⟩
  have hsn : asSafeNat (Float64.ofSafeInt (Int.ofNat n)) = .ok n := asSafeNat_ofNat (smi_lt_maxSafe hn)
  have htr : (List.range n).flatMap (fun k => LeakEvent.branch true :: tbody (0 + k)) =
      (List.range n).flatMap (fun i => LeakEvent.branch true :: tbody i) := by
    congr 1; funext k; simp
  refine ⟨.cont env', ⟨max f1 f2 + 1, ?_⟩, .cont hm'⟩
  rw [← htr]
  have hvc' := evalCT_mono (Nat.le_max_left f1 f2) hvc
  have hfr' := execForCT_mono (Nat.le_max_right f1 f2) hfr
  simp only [execStmtCT, hvc', bind, Except.bind]
  change (match jsNumOfNat n with | .num fn => (do let count ← asSafeNat fn; let (r, t) ← execForRangeCT distProgram distGlobals (max f1 f2) (envDecl env var (jsNumOfNat 0)) var 0 count body; .ok (r, tc ++ t)) | _ => .error (.typeError "forRange expects number")) = _
  dsimp only [jsNumOfNat] at hfr' ⊢
  rw [hsn]; simp only [bind, Except.bind, hfr', List.append_assoc]

theorem ct_to_runsCT {fname fn avs av trace}
    (hfn : lookupFn distProgram.fns fname = some fn)
    (har : fn.params.length = avs.length)
    (hng : ∀ x ∈ fn.params, envLookup distGlobals x = none)
    (hbody : CTStmts ((fn.params.zip avs).reverse) fn.body (.returned av) trace) :
    ∀ args, All2 ValMatches args avs →
      ∃ res, RunsCT distProgram distGlobals fname args res trace ∧ ValMatches res av := by
  intro args hma
  rcases hbody ((fn.params.zip args).reverse) (envOK_zip_rev hng hma) with ⟨r, ⟨f, hr⟩, hmr⟩
  cases hmr with | returned hmv =>
  have harv : (fn.params.length != args.length) = false := by rw [hma.length_eq, har]; simp
  refine ⟨_, ⟨f, ?_⟩, hmv⟩
  simp only [evalCallCT, hfn, harv, Bool.false_eq_true, ↓reduceIte, hr, valMatches_checkSmi hmv, bind, Except.bind]

/-! ## Global Constant Array Matches (distGlobals) -/

private theorem valMatches_const_secArr {ns : List Nat} (hlen : ns.length = k)
    (hle : ns.all (· ≤ 65535) = true) :
    ValMatches (.arr (ns.map jsNumOfNat)) (.secArr k 65535) := by
  refine .secArr (by simp [hlen]) (by unfold SMI_LIMIT; omega) (fun v hv => ?_)
  simp only [List.mem_map] at hv; rcases hv with ⟨n, hmem, rfl⟩
  have h1 := (List.all_eq_true.mp hle) n hmem
  exact ⟨n, rfl, by simpa using h1⟩

private theorem valMatches_const_pubArr {ns : List Nat}
    (hlt : ns.all (· < SMI_LIMIT) = true) :
    ValMatches (.arr (ns.map jsNumOfNat)) (.pubArr ns) :=
  .pubArr (fun n hmem => by simpa using (List.all_eq_true.mp hlt) n hmem)

private theorem glob_H256_HI : ValMatches (.arr (Generated.Primitives.H256_HI.map jsNumOfNat)) (.secArr 8 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_H256_LO : ValMatches (.arr (Generated.Primitives.H256_LO.map jsNumOfNat)) (.secArr 8 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_K256_HI : ValMatches (.arr (Generated.Primitives.K256_HI.map jsNumOfNat)) (.secArr 64 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_K256_LO : ValMatches (.arr (Generated.Primitives.K256_LO.map jsNumOfNat)) (.secArr 64 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_H512_3 : ValMatches (.arr (Generated.Primitives.H512_3.map jsNumOfNat)) (.secArr 8 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_H512_2 : ValMatches (.arr (Generated.Primitives.H512_2.map jsNumOfNat)) (.secArr 8 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_H512_1 : ValMatches (.arr (Generated.Primitives.H512_1.map jsNumOfNat)) (.secArr 8 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_H512_0 : ValMatches (.arr (Generated.Primitives.H512_0.map jsNumOfNat)) (.secArr 8 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_K512_3 : ValMatches (.arr (Generated.Primitives.K512_3.map jsNumOfNat)) (.secArr 80 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_K512_2 : ValMatches (.arr (Generated.Primitives.K512_2.map jsNumOfNat)) (.secArr 80 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_K512_1 : ValMatches (.arr (Generated.Primitives.K512_1.map jsNumOfNat)) (.secArr 80 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_K512_0 : ValMatches (.arr (Generated.Primitives.K512_0.map jsNumOfNat)) (.secArr 80 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_KECCAK_RC_3 : ValMatches (.arr (Generated.Primitives.KECCAK_RC_3.map jsNumOfNat)) (.secArr 24 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_KECCAK_RC_2 : ValMatches (.arr (Generated.Primitives.KECCAK_RC_2.map jsNumOfNat)) (.secArr 24 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_KECCAK_RC_1 : ValMatches (.arr (Generated.Primitives.KECCAK_RC_1.map jsNumOfNat)) (.secArr 24 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_KECCAK_RC_0 : ValMatches (.arr (Generated.Primitives.KECCAK_RC_0.map jsNumOfNat)) (.secArr 24 65535) := valMatches_const_secArr rfl (by decide)
private theorem glob_KECCAK_ROT_Q : ValMatches (.arr (Generated.Primitives.KECCAK_ROT_Q.map jsNumOfNat)) (.pubArr Generated.Primitives.KECCAK_ROT_Q) := valMatches_const_pubArr (by decide)
private theorem glob_KECCAK_ROT_S : ValMatches (.arr (Generated.Primitives.KECCAK_ROT_S.map jsNumOfNat)) (.pubArr Generated.Primitives.KECCAK_ROT_S) := valMatches_const_pubArr (by decide)
private theorem glob_KECCAK_ROT_RS : ValMatches (.arr (Generated.Primitives.KECCAK_ROT_RS.map jsNumOfNat)) (.pubArr Generated.Primitives.KECCAK_ROT_RS) := valMatches_const_pubArr (by decide)
private theorem glob_KECCAK_ROT_MASK : ValMatches (.arr (Generated.Primitives.KECCAK_ROT_MASK.map jsNumOfNat)) (.pubArr Generated.Primitives.KECCAK_ROT_MASK) := valMatches_const_pubArr (by decide)

private theorem ct_glob_H256_HI {aenv} : CTExpr aenv (.var "H256_HI") (.secArr 8 65535) [] := ct_var_global rfl glob_H256_HI
private theorem ct_glob_H256_LO {aenv} : CTExpr aenv (.var "H256_LO") (.secArr 8 65535) [] := ct_var_global rfl glob_H256_LO
private theorem ct_glob_K256_HI {aenv} : CTExpr aenv (.var "K256_HI") (.secArr 64 65535) [] := ct_var_global rfl glob_K256_HI
private theorem ct_glob_K256_LO {aenv} : CTExpr aenv (.var "K256_LO") (.secArr 64 65535) [] := ct_var_global rfl glob_K256_LO
private theorem ct_glob_H512_3 {aenv} : CTExpr aenv (.var "H512_3") (.secArr 8 65535) [] := ct_var_global rfl glob_H512_3
private theorem ct_glob_H512_2 {aenv} : CTExpr aenv (.var "H512_2") (.secArr 8 65535) [] := ct_var_global rfl glob_H512_2
private theorem ct_glob_H512_1 {aenv} : CTExpr aenv (.var "H512_1") (.secArr 8 65535) [] := ct_var_global rfl glob_H512_1
private theorem ct_glob_H512_0 {aenv} : CTExpr aenv (.var "H512_0") (.secArr 8 65535) [] := ct_var_global rfl glob_H512_0
private theorem ct_glob_K512_3 {aenv} : CTExpr aenv (.var "K512_3") (.secArr 80 65535) [] := ct_var_global rfl glob_K512_3
private theorem ct_glob_K512_2 {aenv} : CTExpr aenv (.var "K512_2") (.secArr 80 65535) [] := ct_var_global rfl glob_K512_2
private theorem ct_glob_K512_1 {aenv} : CTExpr aenv (.var "K512_1") (.secArr 80 65535) [] := ct_var_global rfl glob_K512_1
private theorem ct_glob_K512_0 {aenv} : CTExpr aenv (.var "K512_0") (.secArr 80 65535) [] := ct_var_global rfl glob_K512_0
private theorem ct_glob_KECCAK_RC_3 {aenv} : CTExpr aenv (.var "KECCAK_RC_3") (.secArr 24 65535) [] := ct_var_global rfl glob_KECCAK_RC_3
private theorem ct_glob_KECCAK_RC_2 {aenv} : CTExpr aenv (.var "KECCAK_RC_2") (.secArr 24 65535) [] := ct_var_global rfl glob_KECCAK_RC_2
private theorem ct_glob_KECCAK_RC_1 {aenv} : CTExpr aenv (.var "KECCAK_RC_1") (.secArr 24 65535) [] := ct_var_global rfl glob_KECCAK_RC_1
private theorem ct_glob_KECCAK_RC_0 {aenv} : CTExpr aenv (.var "KECCAK_RC_0") (.secArr 24 65535) [] := ct_var_global rfl glob_KECCAK_RC_0
private theorem ct_glob_KECCAK_ROT_Q {aenv} : CTExpr aenv (.var "KECCAK_ROT_Q") (.pubArr Generated.Primitives.KECCAK_ROT_Q) [] := ct_var_global rfl glob_KECCAK_ROT_Q
private theorem ct_glob_KECCAK_ROT_S {aenv} : CTExpr aenv (.var "KECCAK_ROT_S") (.pubArr Generated.Primitives.KECCAK_ROT_S) [] := ct_var_global rfl glob_KECCAK_ROT_S
private theorem ct_glob_KECCAK_ROT_RS {aenv} : CTExpr aenv (.var "KECCAK_ROT_RS") (.pubArr Generated.Primitives.KECCAK_ROT_RS) [] := ct_var_global rfl glob_KECCAK_ROT_RS
private theorem ct_glob_KECCAK_ROT_MASK {aenv} : CTExpr aenv (.var "KECCAK_ROT_MASK") (.pubArr Generated.Primitives.KECCAK_ROT_MASK) [] := ct_var_global rfl glob_KECCAK_ROT_MASK


private def distGlobalKeys : List String := [
  "FORS_PRF", "WOTS_PRF", "FORS_ROOTS", "FORS_TREE", "TREE", "WOTS_PK", "WOTS_HASH",
  "VERIFIED_PRIMITIVES",
  "KECCAK_RC_0", "KECCAK_RC_1", "KECCAK_RC_2", "KECCAK_RC_3",
  "KECCAK_ROT_MASK", "KECCAK_ROT_RS", "KECCAK_ROT_S", "KECCAK_ROT_Q",
  "H512_0", "H512_1", "H512_2", "H512_3",
  "K512_0", "K512_1", "K512_2", "K512_3",
  "H256_LO", "H256_HI", "K256_LO", "K256_HI",
  "SLH_DSA_SHAKE_256F", "SLH_DSA_SHAKE_256S", "SLH_DSA_SHAKE_192F", "SLH_DSA_SHAKE_192S",
  "SLH_DSA_SHAKE_128F", "SLH_DSA_SHAKE_128S", "SLH_DSA_SHA2_256F", "SLH_DSA_SHA2_256S",
  "SLH_DSA_SHA2_192F", "SLH_DSA_SHA2_192S", "SLH_DSA_SHA2_128F", "SLH_DSA_SHA2_128S"
]

private theorem distGlobals_map_fst : distGlobals.map Prod.fst = distGlobalKeys := rfl

private theorem envLookup_none_of_keys {e : Env} {x : String} (h : (e.map Prod.fst).contains x = false) :
    envLookup e x = none := by
  induction e with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at h
    have hne : (p.1 == x) = false := by
      cases hc : (p.1 == x)
      · rfl
      · have : x = p.1 := (beq_iff_eq.mp hc).symm; subst this; simp at h
    simp only [envLookup, hne, Bool.false_eq_true, ↓reduceIte]; exact ih h.2

private theorem not_distGlobal {x : String} (h : distGlobalKeys.contains x = false) :
    envLookup distGlobals x = none :=
  envLookup_none_of_keys (by rw [distGlobals_map_fst]; exact h)

private theorem not_distGlobal_all {xs : List String} (h : xs.all (fun x => !distGlobalKeys.contains x) = true) :
    ∀ x ∈ xs, envLookup distGlobals x = none := by
  intro x hx
  have h1 := (List.all_eq_true.mp h) x hx
  exact not_distGlobal (by cases hc : distGlobalKeys.contains x <;> simp_all)

syntax "ct_ng" : tactic
macro_rules | `(tactic| ct_ng) => `(tactic| (exact not_distGlobal rfl))

/-! ## Syntax-Directed Tactics (ct_eval, ct_straight, ct_sub) -/

syntax "ct_omega" : tactic
macro_rules | `(tactic| ct_omega) => `(tactic| (unfold SMI_LIMIT; omega))

syntax "ct_lk" : tactic
macro_rules | `(tactic| ct_lk) => `(tactic| (
    simp only [absLookup, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]; try rfl
  ))

syntax "ct_objget" : tactic
macro_rules | `(tactic| ct_objget) => `(tactic| (
    simp only [absObjGet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]; try rfl
  ))

syntax "ct_binop_ok" : tactic
macro_rules | `(tactic| ct_binop_ok) => `(tactic| (
    dsimp only [absBinOp]
    first | rfl | (rw [ite_eq_left_iff.mpr (fun h => absurd (by ct_omega) h)]; try rfl)
  ))

syntax "ct_builtin_ok" : tactic
macro_rules | `(tactic| ct_builtin_ok) => `(tactic| (
    simp only [absBuiltin]
    first | rfl | (rw [ite_eq_left_iff.mpr (fun h => absurd (by ct_omega) h)]; try rfl)
  ))

syntax "ct_eval" : tactic
syntax "ct_list" : tactic
syntax "ct_fields" : tactic

macro_rules
  | `(tactic| ct_eval) => `(tactic| (
      first
      | (apply ct_num; (focus ct_omega))
      | exact ct_big
      | exact ct_bool
      | exact ct_glob_H256_HI | exact ct_glob_H256_LO | exact ct_glob_K256_HI | exact ct_glob_K256_LO
      | exact ct_glob_H512_3 | exact ct_glob_H512_2 | exact ct_glob_H512_1 | exact ct_glob_H512_0
      | exact ct_glob_K512_3 | exact ct_glob_K512_2 | exact ct_glob_K512_1 | exact ct_glob_K512_0
      | exact ct_glob_KECCAK_RC_3 | exact ct_glob_KECCAK_RC_2 | exact ct_glob_KECCAK_RC_1 | exact ct_glob_KECCAK_RC_0
      | exact ct_glob_KECCAK_ROT_Q | exact ct_glob_KECCAK_ROT_S | exact ct_glob_KECCAK_ROT_RS | exact ct_glob_KECCAK_ROT_MASK
      | (apply ct_var_local; (focus ct_lk))
      | exact ct_arr_nil
      | (apply ct_binop; (focus ct_eval); (focus ct_eval); (focus ct_binop_ok))
      | (apply ct_index_secArr; (focus ct_eval); (focus ct_eval); (focus omega); (focus ct_omega); (focus ct_omega))
      | (apply ct_index_secBytes; (focus ct_eval); (focus ct_eval); (focus omega); (focus ct_omega))
      | (apply ct_index_pubArr; (focus ct_eval); (focus ct_eval); (focus omega); (focus ct_omega); (focus ct_omega))
      | (apply ct_prop_length; (focus ct_eval); (focus ct_omega))
      | (apply ct_prop_obj; (focus ct_eval); (focus ct_objget))
      | (apply ct_math_floor_div; (focus ct_eval); (focus ct_eval); (focus omega); (focus ct_omega); (focus ct_omega))
      | (apply ct_obj; (focus ct_fields))
      | (apply ct_arr_secNum; (focus ct_list); (focus rfl); (focus rfl))
      | (apply ct_builtin; (focus ct_list); (focus ct_builtin_ok))
    ))
  | `(tactic| ct_list) => `(tactic| (
      first
      | exact ct_list_nil
      | (apply ct_list_cons; (focus ct_eval); (focus ct_list))
    ))
  | `(tactic| ct_fields) => `(tactic| (
      first
      | exact ct_fields_nil
      | (apply ct_fields_cons; (focus ct_eval); (focus ct_fields))
    ))

syntax "ct_stmt_one" : tactic
macro_rules | `(tactic| ct_stmt_one) => `(tactic| (
    first
    | (apply ct_decl; (focus ct_ng); (focus ct_eval))
    | (apply ct_assign; (focus ct_ng); (focus ct_eval))
    | (apply ct_push_secNum; (focus ct_ng); (focus ct_eval); (focus ct_lk); (focus ct_omega); (focus ct_omega))
    | (apply ct_push_pubNum; (focus ct_ng); (focus ct_eval); (focus ct_lk); (focus ct_omega); (focus ct_omega))
    | (apply ct_ret; (focus ct_eval))
  ))

syntax "ct_straight" : tactic
macro_rules | `(tactic| ct_straight) => `(tactic| (
    repeat (
      first
      | (apply ct_seq; (focus ct_stmt_one); simp only [absDecl, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.max_self, Nat.zero_max, Nat.max_zero])
      | (apply ct_seq_ret; (focus ct_stmt_one))
    )
    try exact ct_nil
  ))

syntax "ct_absle" : tactic
macro_rules | `(tactic| ct_absle) => `(tactic| (
    first
    | exact AbsLe.refl _
    | (rw [show ∀ a b : Nat, a + b + 1 = a + (b + 1) from fun _ _ => Nat.add_assoc _ _ _]; exact AbsLe.refl _)
    | (apply AbsLe.secWiden; (focus omega); (focus ct_omega))
    | (apply AbsLe.secArrWiden; (focus omega); (focus ct_omega))
    | (rw [show ∀ a b : Nat, a + b + 1 = a + (b + 1) from fun _ _ => Nat.add_assoc _ _ _]; apply AbsLe.secArrWiden; (focus omega); (focus ct_omega))
    | (apply AbsLe.pubToSec; (focus omega); (focus ct_omega))
    | exact AbsLe.pubBoolToSec _
  ))

syntax "ct_sub" : tactic
macro_rules | `(tactic| ct_sub) => `(tactic| (
    repeat (apply envSub_cons; (focus ct_lk); (focus ct_absle))
    exact envSub_nil _
  ))

theorem ct_decl_ex {aenv x e av} (hx : envLookup distGlobals x = none) (he : ∃ t, CTExpr aenv e av t) :
    ∃ t, CTStmt aenv (.decl x e) (.cont (absDecl aenv x av)) t :=
  let ⟨_, h⟩ := he; ⟨_, ct_decl hx h⟩

theorem ct_arr_nil_bytes {aenv} : CTExpr aenv (.arr []) (.secBytesArr []) [] :=
  fun _ _ => ⟨.arr [], ⟨2, rfl⟩, .secBytesArr rfl (fun _ h _ => by simp at h)⟩

private theorem foldl_add_replicate (n k : Nat) :
    List.foldl (fun x1 x2 => x1 + x2) 0 (List.replicate n k) = n * k := by
  have hgo : ∀ (acc m : Nat), List.foldl (fun x1 x2 => x1 + x2) acc (List.replicate m k) = acc + m * k := by
    intro acc m; induction m generalizing acc with
    | zero => simp
    | succ m ih => simp only [List.replicate_succ, List.foldl_cons, ih, Nat.succ_mul]; omega
  simpa using hgo 0 n

private theorem replicate_append_one {α : Type} (n : Nat) (x : α) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-! ## 1. primToByteBig, sha256Pad, sha256Compress, sha256Core -/

theorem primToByteBig_ct {val : Int} (hval : 0 ≤ val) {n : Nat} (hn : n < 2 ^ 20) :
    ∃ t, CTStmts [("len", .pubNum n), ("value", .pubBig val)]
      fn_primToByteBig.body (.returned (.secBytes n)) t := by
  dsimp only [fn_primToByteBig]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_
  dsimp only [absDecl]
  refine ct_seq_ex (aenv1 := [("out", .secArr n 255), ("len", .pubNum n), ("value", .pubBig val)]) ?_ ?_
  · apply ct_forRange_ex (n := n) (inv := fun i => [("out", .secArr i 255), ("len", .pubNum n), ("value", .pubBig val)])
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl]; ct_sub
    · intro i hi
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have hlt255 : ((val.toNat >>> ((n - 1 - i) * 8)) &&& 255) ≤ 255 := Nat.and_le_right
      have hmask : 0 ≤ Int.ofNat ((val.toNat >>> ((n - 1 - i) * 8)) &&& 255) ∧
          Int.ofNat ((val.toNat >>> ((n - 1 - i) * 8)) &&& 255) < Int.ofNat SMI_LIMIT :=
        ⟨Int.natCast_nonneg _, by simp only [Int.ofNat_eq_natCast]; exact Int.ofNat_lt.mpr (by unfold SMI_LIMIT; omega)⟩
      have hshift : ∃ ts, CTExpr [("out", .secArr i 255), ("len", .pubNum n), ("value", .pubBig val), ("i", .pubNum i)]
          (.call "BigInt" [.binop .mul (.binop .sub (.binop .sub (.var "len") (.num 1)) (.var "i")) (.num 8)])
          (.pubBig (Int.ofNat ((n - 1 - i) * 8))) ts := ⟨_, by ct_eval⟩
      rcases hshift with ⟨ts, hshift⟩
      refine ct_seq_ex ⟨ts, ct_decl (by ct_ng) hshift⟩ ?_
      dsimp only [absDecl]
      have hshr : ∃ t1, CTExpr [("shift", .pubBig (Int.ofNat ((n - 1 - i) * 8))), ("out", .secArr i 255),
            ("len", .pubNum n), ("value", .pubBig val), ("i", .pubNum i)]
          (.binop .shr (.var "value") (.var "shift"))
          (.pubBig (Int.ofNat (val.toNat >>> ((n - 1 - i) * 8)))) t1 := by
        apply Exists.intro; apply ct_binop (av1 := .pubBig val) (av2 := .pubBig (Int.ofNat ((n - 1 - i) * 8)))
        · ct_eval
        · ct_eval
        · dsimp only [absBinOp]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hval, Int.natCast_nonneg _⟩ h)]; rfl
      rcases hshr with ⟨t1, hshr⟩
      have hand : ∃ t2, CTExpr [("shift", .pubBig (Int.ofNat ((n - 1 - i) * 8))), ("out", .secArr i 255),
            ("len", .pubNum n), ("value", .pubBig val), ("i", .pubNum i)]
          (.binop .bitAnd (.binop .shr (.var "value") (.var "shift")) (.big 255))
          (.pubBig (Int.ofNat ((val.toNat >>> ((n - 1 - i) * 8)) &&& 255))) t2 := by
        apply Exists.intro; apply ct_binop (av1 := .pubBig (Int.ofNat (val.toNat >>> ((n - 1 - i) * 8)))) (av2 := .pubBig (Int.ofNat 255))
        · exact hshr
        · ct_eval
        · dsimp only [absBinOp]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨Int.natCast_nonneg _, by decide⟩ h)]; rfl
      rcases hand with ⟨t2, hand⟩
      have hnum : ∃ t3, CTExpr [("shift", .pubBig (Int.ofNat ((n - 1 - i) * 8))), ("out", .secArr i 255),
            ("len", .pubNum n), ("value", .pubBig val), ("i", .pubNum i)]
          (.call "Number" [.binop .bitAnd (.binop .shr (.var "value") (.var "shift")) (.big 255)])
          (.pubNum ((val.toNat >>> ((n - 1 - i) * 8)) &&& 255)) t3 := by
        apply Exists.intro; apply ct_builtin (avs := [.pubBig (Int.ofNat ((val.toNat >>> ((n - 1 - i) * 8)) &&& 255))])
        · exact ct_list_cons hand ct_list_nil
        · simp only [absBuiltin]; rw [ite_eq_left_iff.mpr (fun h => absurd hmask h)]; rfl
      rcases hnum with ⟨t3, hnum⟩
      refine ⟨t3 ++ [], ct_weaken_post ?_ (ct_seq (ct_push_pubNum (by ct_ng) hnum (by ct_lk) (by ct_omega) (by ct_omega)) ct_nil)⟩
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]; ct_sub
  · exact ⟨_, by ct_straight⟩

theorem sha256Pad_ct {len : Nat} (hlen : len < 2 ^ 27) :
    ∃ t, CTStmts [("msg", .secBytes len)] fn_sha256Pad.body
      (.returned (.secBytes (len + 1 + (119 - len % 64) % 64 + 8))) t := by
  dsimp only [fn_sha256Pad]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_
  dsimp only [absDecl]
  have hbit : ∃ tb, CTExpr [("padZero", .pubNum ((119 - len % 64) % 64)), ("msg", .secBytes len)]
      (.binop .shl (.call "BigInt" [.prop (.var "msg") "length"]) (.big 3))
      (.pubBig (Int.ofNat (len <<< 3))) tb := by
    apply Exists.intro; apply ct_binop (av1 := .pubBig (Int.ofNat len)) (av2 := .pubBig (Int.ofNat 3))
    · ct_eval
    · ct_eval
    · dsimp only [absBinOp]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨Int.natCast_nonneg _, by decide⟩ h)]; rfl
  rcases hbit with ⟨tb, hbit⟩
  refine ct_seq_ex ⟨tb, ct_decl (by ct_ng) hbit⟩ ?_
  dsimp only [absDecl]
  rcases primToByteBig_ct (val := Int.ofNat (len <<< 3)) (Int.natCast_nonneg _) (n := 8) (by omega) with ⟨tp, htp⟩
  apply Exists.intro; apply ct_seq_ret; apply ct_ret; apply ct_builtin
  · apply ct_list_cons
    · apply ct_arr_secBytes (lens := [len, 1, (119 - len % 64) % 64, 8])
      apply ct_list_cons; · ct_eval
      apply ct_list_cons; · ct_eval
      apply ct_list_cons; · ct_eval
      apply ct_list_cons
      · apply ct_call_fn (avs := [.pubBig (Int.ofNat (len <<< 3)), .pubNum 8]) rfl rfl rfl (not_distGlobal_all rfl)
        · ct_list
        · exact htp
      · exact ct_list_nil
    · exact ct_list_nil
  · simp [absBuiltin]

theorem sha256Compress_ct :
    ∃ t, CTStmts [("block", .secBytes 64), ("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535)]
      fn_sha256Compress.body (.returned (.obj [("hi", .secArr 8 65535), ("lo", .secArr 8 65535)])) t := by
  dsimp only [fn_sha256Compress]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_
  dsimp only [absDecl]
  refine ct_seq_ex (aenv1 := [("wLo", .secArr 16 65535), ("wHi", .secArr 16 65535),
      ("block", .secBytes 64), ("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535)]) ?_ ?_
  · apply ct_forRange_ex (n := 16) (inv := fun i => [("wLo", .secArr i 65535), ("wHi", .secArr i 65535),
        ("block", .secBytes 64), ("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535)])
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl]; ct_sub
    · intro i hi
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  refine ct_seq_ex (aenv1 := [("wLo", .secArr 64 65535), ("wHi", .secArr 64 65535),
      ("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535)]) ?_ ?_
  · apply ct_forRange_ex (n := 48) (inv := fun t => [("wLo", .secArr (16 + t) 65535), ("wHi", .secArr (16 + t) 65535),
        ("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535)])
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl]; ct_sub
    · intro t ht
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
  let inv3 : Nat → AbsEnv := fun _ => [
    ("hl", .secNum 65535), ("hh", .secNum 65535), ("gl", .secNum 65535), ("gh", .secNum 65535),
    ("fl", .secNum 65535), ("fh", .secNum 65535), ("el", .secNum 65535), ("eh", .secNum 65535),
    ("dl", .secNum 65535), ("dh", .secNum 65535), ("cl", .secNum 65535), ("ch", .secNum 65535),
    ("bl", .secNum 65535), ("bh", .secNum 65535), ("al", .secNum 65535), ("ah", .secNum 65535),
    ("wLo", .secArr 64 65535), ("wHi", .secArr 64 65535),
    ("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535)]
  refine ct_seq_ex (aenv1 := inv3 64) ?_ ?_
  · apply ct_forRange_ex (n := 64) (inv := inv3)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, inv3]; ct_sub
    · intro t ht
      simp only [inv3, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  dsimp only [inv3]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
  let inv4 : Nat → AbsEnv := fun i => [("outLo", .secArr i 65535), ("outHi", .secArr i 65535),
    ("addL", .secArr 8 65535), ("addH", .secArr 8 65535), ("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535)]
  refine ct_seq_ex (aenv1 := inv4 8) ?_ ?_
  · apply ct_forRange_ex (n := 8) (inv := inv4)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, inv4]; ct_sub
    · intro i hi
      simp only [inv4, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  · dsimp only [inv4]; exact ⟨_, by ct_straight⟩

theorem sha256Core_ct {len : Nat} (hlen : len < 2 ^ 27) :
    ∃ t, CTStmts [("msg", .secBytes len)] fn_sha256Core.body (.returned (.secBytes 32)) t := by
  dsimp only [fn_sha256Core]
  rcases sha256Pad_ct hlen with ⟨tpad, hpad⟩
  rcases sha256Compress_ct with ⟨tcmp, hcmp⟩
  let plen := len + 1 + (119 - len % 64) % 64 + 8
  have hplen_mod : plen % 64 = 0 := by dsimp only [plen]; omega
  have hplen_lt : plen < 2 ^ 28 := by dsimp only [plen]; omega
  have hpad_call : ∃ t, CTExpr [("msg", .secBytes len)] (.call "sha256Pad" [.var "msg"]) (.secBytes plen) t := by
    apply Exists.intro; apply ct_call_fn (avs := [.secBytes len]) rfl rfl rfl (not_distGlobal_all rfl)
    · ct_list
    · exact hpad
  rcases hpad_call with ⟨tp, hpc⟩
  refine ct_seq_ex ⟨tp, ct_decl (by ct_ng) hpc⟩ ?_; dsimp only [absDecl]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
  let invB : Nat → AbsEnv := fun _ => [("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535),
    ("blocks", .pubNum (plen / 64)), ("p", .secBytes plen)]
  refine ct_seq_ex (aenv1 := invB (plen / 64)) ?_ ?_
  · apply ct_forRange_ex (n := plen / 64) (inv := invB)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invB]; ct_sub
    · intro k hk
      simp only [invB, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have hbl_end : 64 * k + 64 ≤ plen := by omega
      have hnxt : ∃ t, CTExpr [("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535),
          ("blocks", .pubNum (plen / 64)), ("p", .secBytes plen), ("k", .pubNum k)]
          (.call "sha256Compress" [.var "stHi", .var "stLo",
            .call "sliceBytes" [.var "p", .binop .mul (.num 64) (.var "k"),
              .binop .add (.binop .mul (.num 64) (.var "k")) (.num 64)]])
          (.obj [("hi", .secArr 8 65535), ("lo", .secArr 8 65535)]) t := by
        apply Exists.intro; apply ct_call_fn (avs := [.secArr 8 65535, .secArr 8 65535, .secBytes 64]) rfl rfl rfl (not_distGlobal_all rfl)
        · apply ct_list_cons; · ct_eval
          apply ct_list_cons; · ct_eval
          apply ct_list_cons
          · apply ct_builtin (avs := [.secBytes plen, .pubNum (64 * k), .pubNum (64 * k + 64)])
            · ct_list
            · simp only [absBuiltin]
              rw [ite_eq_left_iff.mpr (fun h => absurd (by ct_omega) h)]
              have : 64 * k + 64 - 64 * k = 64 := by omega
              rw [this]
          · exact ct_list_nil
        · exact hcmp
      rcases hnxt with ⟨tnxt, hnxt⟩
      refine ct_seq_ex ⟨tnxt, ct_decl (by ct_ng) hnxt⟩ ?_; dsimp only [absDecl]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  dsimp only [invB]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil_bytes⟩ ?_; dsimp only [absDecl]
  let invO : Nat → AbsEnv := fun i => [("chunks", .secBytesArr (List.replicate i 4)),
    ("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535)]
  refine ct_seq_ex (aenv1 := invO 8) ?_ ?_
  · apply ct_forRange_ex (n := 8) (inv := invO)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invO]; ct_sub
    · intro i hi
      simp only [invO, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl]
      refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl]
      have hpush : ∃ t, CTStmt [("l", .secNum 65535), ("h", .secNum 65535), ("chunks", .secBytesArr (List.replicate i 4)),
            ("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535), ("i", .pubNum i)]
          (.push "chunks" (.call "bytesFromNumbers" [.arr [
            .binop .bitAnd (.binop .ushr (.var "h") (.num 8)) (.num 255),
            .binop .bitAnd (.var "h") (.num 255),
            .binop .bitAnd (.binop .ushr (.var "l") (.num 8)) (.num 255),
            .binop .bitAnd (.var "l") (.num 255)]]))
          (.cont (absSet [("l", .secNum 65535), ("h", .secNum 65535), ("chunks", .secBytesArr (List.replicate i 4)),
            ("stLo", .secArr 8 65535), ("stHi", .secArr 8 65535), ("i", .pubNum i)]
            "chunks" (.secBytesArr (List.replicate i 4 ++ [4])))) t := by
        apply Exists.intro; apply ct_push_secBytesArr
        · ct_ng
        · ct_eval
        · ct_lk
      rcases hpush with ⟨tp2, hpush⟩
      refine ⟨tp2 ++ [], ct_weaken_post ?_ (ct_seq hpush ct_nil)⟩
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, replicate_append_one]; ct_sub
  · dsimp only [invO]; exact ⟨_, by ct_straight⟩

/-! ## 2. sha512Pad, sha512Compress, sha512Core -/

theorem sha512Pad_ct {len : Nat} (hlen : len < 2 ^ 27) :
    ∃ t, CTStmts [("msg", .secBytes len)] fn_sha512Pad.body
      (.returned (.secBytes (len + 1 + (239 - len % 128) % 128 + 16))) t := by
  dsimp only [fn_sha512Pad]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_
  dsimp only [absDecl]
  have hbit : ∃ tb, CTExpr [("padZero", .pubNum ((239 - len % 128) % 128)), ("msg", .secBytes len)]
      (.binop .shl (.call "BigInt" [.prop (.var "msg") "length"]) (.big 3))
      (.pubBig (Int.ofNat (len <<< 3))) tb := by
    apply Exists.intro; apply ct_binop (av1 := .pubBig (Int.ofNat len)) (av2 := .pubBig (Int.ofNat 3))
    · ct_eval
    · ct_eval
    · dsimp only [absBinOp]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨Int.natCast_nonneg _, by decide⟩ h)]; rfl
  rcases hbit with ⟨tb, hbit⟩
  refine ct_seq_ex ⟨tb, ct_decl (by ct_ng) hbit⟩ ?_
  dsimp only [absDecl]
  rcases primToByteBig_ct (val := Int.ofNat (len <<< 3)) (Int.natCast_nonneg _) (n := 16) (by omega) with ⟨tp, htp⟩
  apply Exists.intro; apply ct_seq_ret; apply ct_ret; apply ct_builtin
  · apply ct_list_cons
    · apply ct_arr_secBytes (lens := [len, 1, (239 - len % 128) % 128, 16])
      apply ct_list_cons; · ct_eval
      apply ct_list_cons; · ct_eval
      apply ct_list_cons; · ct_eval
      apply ct_list_cons
      · apply ct_call_fn (avs := [.pubBig (Int.ofNat (len <<< 3)), .pubNum 16]) rfl rfl rfl (not_distGlobal_all rfl)
        · ct_list
        · exact htp
      · exact ct_list_nil
    · exact ct_list_nil
  · simp [absBuiltin]

set_option maxHeartbeats 800000 in
theorem sha512Compress_ct :
    ∃ t, CTStmts [("block", .secBytes 128), ("st0", .secArr 8 65535), ("st1", .secArr 8 65535),
        ("st2", .secArr 8 65535), ("st3", .secArr 8 65535)]
      fn_sha512Compress.body
      (.returned (.obj [("l3", .secArr 8 65535), ("l2", .secArr 8 65535), ("l1", .secArr 8 65535), ("l0", .secArr 8 65535)])) t := by
  dsimp only [fn_sha512Compress]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl])
  refine ct_seq_ex (aenv1 := [("w0", .secArr 16 65535), ("w1", .secArr 16 65535), ("w2", .secArr 16 65535), ("w3", .secArr 16 65535),
      ("block", .secBytes 128), ("st0", .secArr 8 65535), ("st1", .secArr 8 65535), ("st2", .secArr 8 65535), ("st3", .secArr 8 65535)]) ?_ ?_
  · apply ct_forRange_ex (n := 16) (inv := fun i => [("w0", .secArr i 65535), ("w1", .secArr i 65535), ("w2", .secArr i 65535), ("w3", .secArr i 65535),
        ("block", .secBytes 128), ("st0", .secArr 8 65535), ("st1", .secArr 8 65535), ("st2", .secArr 8 65535), ("st3", .secArr 8 65535)])
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl]; ct_sub
    · intro i hi
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  refine ct_seq_ex (aenv1 := [("w0", .secArr 80 65535), ("w1", .secArr 80 65535), ("w2", .secArr 80 65535), ("w3", .secArr 80 65535),
      ("st0", .secArr 8 65535), ("st1", .secArr 8 65535), ("st2", .secArr 8 65535), ("st3", .secArr 8 65535)]) ?_ ?_
  · apply ct_forRange_ex (n := 64) (inv := fun t => [("w0", .secArr (16 + t) 65535), ("w1", .secArr (16 + t) 65535),
        ("w2", .secArr (16 + t) 65535), ("w3", .secArr (16 + t) 65535),
        ("st0", .secArr 8 65535), ("st1", .secArr 8 65535), ("st2", .secArr 8 65535), ("st3", .secArr 8 65535)])
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl]; ct_sub
    · intro t ht
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
  let inv3 : Nat → AbsEnv := fun _ => [
    ("h0", .secNum 65535), ("h1", .secNum 65535), ("h2", .secNum 65535), ("h3", .secNum 65535),
    ("g0", .secNum 65535), ("g1", .secNum 65535), ("g2", .secNum 65535), ("g3", .secNum 65535),
    ("f0", .secNum 65535), ("f1", .secNum 65535), ("f2", .secNum 65535), ("f3", .secNum 65535),
    ("e0", .secNum 65535), ("e1", .secNum 65535), ("e2", .secNum 65535), ("e3", .secNum 65535),
    ("d0", .secNum 65535), ("d1", .secNum 65535), ("d2", .secNum 65535), ("d3", .secNum 65535),
    ("c0", .secNum 65535), ("c1", .secNum 65535), ("c2", .secNum 65535), ("c3", .secNum 65535),
    ("b0", .secNum 65535), ("b1", .secNum 65535), ("b2", .secNum 65535), ("b3", .secNum 65535),
    ("a0", .secNum 65535), ("a1", .secNum 65535), ("a2", .secNum 65535), ("a3", .secNum 65535),
    ("w0", .secArr 80 65535), ("w1", .secArr 80 65535), ("w2", .secArr 80 65535), ("w3", .secArr 80 65535),
    ("st0", .secArr 8 65535), ("st1", .secArr 8 65535), ("st2", .secArr 8 65535), ("st3", .secArr 8 65535)]
  refine ct_seq_ex (aenv1 := inv3 80) ?_ ?_
  · apply ct_forRange_ex (n := 80) (inv := inv3)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, inv3]; ct_sub
    · intro t ht
      simp only [inv3, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  dsimp only [inv3]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
  let inv4 : Nat → AbsEnv := fun i => [("out0", .secArr i 65535), ("out1", .secArr i 65535),
    ("out2", .secArr i 65535), ("out3", .secArr i 65535),
    ("add0", .secArr 8 65535), ("add1", .secArr 8 65535), ("add2", .secArr 8 65535), ("add3", .secArr 8 65535),
    ("st0", .secArr 8 65535), ("st1", .secArr 8 65535), ("st2", .secArr 8 65535), ("st3", .secArr 8 65535)]
  refine ct_seq_ex (aenv1 := inv4 8) ?_ ?_
  · apply ct_forRange_ex (n := 8) (inv := inv4)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, inv4]; ct_sub
    · intro i hi
      simp only [inv4, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  · dsimp only [inv4]; exact ⟨_, by ct_straight⟩

theorem sha512Core_ct {len : Nat} (hlen : len < 2 ^ 27) :
    ∃ t, CTStmts [("msg", .secBytes len)] fn_sha512Core.body (.returned (.secBytes 64)) t := by
  dsimp only [fn_sha512Core]
  rcases sha512Pad_ct hlen with ⟨tpad, hpad⟩
  rcases sha512Compress_ct with ⟨tcmp, hcmp⟩
  let plen := len + 1 + (239 - len % 128) % 128 + 16
  have hplen_mod : plen % 128 = 0 := by dsimp only [plen]; omega
  have hplen_lt : plen < 2 ^ 28 := by dsimp only [plen]; omega
  have hpad_call : ∃ t, CTExpr [("msg", .secBytes len)] (.call "sha512Pad" [.var "msg"]) (.secBytes plen) t := by
    apply Exists.intro; apply ct_call_fn (avs := [.secBytes len]) rfl rfl rfl (not_distGlobal_all rfl)
    · ct_list
    · exact hpad
  rcases hpad_call with ⟨tp, hpc⟩
  refine ct_seq_ex ⟨tp, ct_decl (by ct_ng) hpc⟩ ?_; dsimp only [absDecl]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
  let invB : Nat → AbsEnv := fun _ => [("st0", .secArr 8 65535), ("st1", .secArr 8 65535),
    ("st2", .secArr 8 65535), ("st3", .secArr 8 65535), ("blocks", .pubNum (plen / 128)), ("p", .secBytes plen)]
  refine ct_seq_ex (aenv1 := invB (plen / 128)) ?_ ?_
  · apply ct_forRange_ex (n := plen / 128) (inv := invB)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invB]; ct_sub
    · intro k hk
      simp only [invB, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have hbl_end : 128 * k + 128 ≤ plen := by omega
      have hnxt : ∃ t, CTExpr [("st0", .secArr 8 65535), ("st1", .secArr 8 65535), ("st2", .secArr 8 65535), ("st3", .secArr 8 65535),
          ("blocks", .pubNum (plen / 128)), ("p", .secBytes plen), ("k", .pubNum k)]
          (.call "sha512Compress" [.var "st3", .var "st2", .var "st1", .var "st0",
            .call "sliceBytes" [.var "p", .binop .mul (.num 128) (.var "k"),
              .binop .add (.binop .mul (.num 128) (.var "k")) (.num 128)]])
          (.obj [("l3", .secArr 8 65535), ("l2", .secArr 8 65535), ("l1", .secArr 8 65535), ("l0", .secArr 8 65535)]) t := by
        apply Exists.intro; apply ct_call_fn (avs := [.secArr 8 65535, .secArr 8 65535, .secArr 8 65535, .secArr 8 65535, .secBytes 128]) rfl rfl rfl (not_distGlobal_all rfl)
        · apply ct_list_cons; · ct_eval
          apply ct_list_cons; · ct_eval
          apply ct_list_cons; · ct_eval
          apply ct_list_cons; · ct_eval
          apply ct_list_cons
          · apply ct_builtin (avs := [.secBytes plen, .pubNum (128 * k), .pubNum (128 * k + 128)])
            · ct_list
            · simp only [absBuiltin]
              rw [ite_eq_left_iff.mpr (fun h => absurd (by ct_omega) h)]
              have : 128 * k + 128 - 128 * k = 128 := by omega
              rw [this]
          · exact ct_list_nil
        · exact hcmp
      rcases hnxt with ⟨tnxt, hnxt⟩
      refine ct_seq_ex ⟨tnxt, ct_decl (by ct_ng) hnxt⟩ ?_; dsimp only [absDecl]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  dsimp only [invB]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil_bytes⟩ ?_; dsimp only [absDecl]
  let invO : Nat → AbsEnv := fun i => [("chunks", .secBytesArr (List.replicate i 8)),
    ("st0", .secArr 8 65535), ("st1", .secArr 8 65535), ("st2", .secArr 8 65535), ("st3", .secArr 8 65535)]
  refine ct_seq_ex (aenv1 := invO 8) ?_ ?_
  · apply ct_forRange_ex (n := 8) (inv := invO)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invO]; ct_sub
    · intro i hi
      simp only [invO, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
      have hpush : ∃ t, CTStmt [("v0", .secNum 65535), ("v1", .secNum 65535), ("v2", .secNum 65535), ("v3", .secNum 65535),
            ("chunks", .secBytesArr (List.replicate i 8)),
            ("st0", .secArr 8 65535), ("st1", .secArr 8 65535), ("st2", .secArr 8 65535), ("st3", .secArr 8 65535), ("i", .pubNum i)]
          (.push "chunks" (.call "bytesFromNumbers" [.arr [
            .binop .bitAnd (.binop .ushr (.var "v3") (.num 8)) (.num 255), .binop .bitAnd (.var "v3") (.num 255),
            .binop .bitAnd (.binop .ushr (.var "v2") (.num 8)) (.num 255), .binop .bitAnd (.var "v2") (.num 255),
            .binop .bitAnd (.binop .ushr (.var "v1") (.num 8)) (.num 255), .binop .bitAnd (.var "v1") (.num 255),
            .binop .bitAnd (.binop .ushr (.var "v0") (.num 8)) (.num 255), .binop .bitAnd (.var "v0") (.num 255)]]))
          (.cont (absSet [("v0", .secNum 65535), ("v1", .secNum 65535), ("v2", .secNum 65535), ("v3", .secNum 65535),
            ("chunks", .secBytesArr (List.replicate i 8)),
            ("st0", .secArr 8 65535), ("st1", .secArr 8 65535), ("st2", .secArr 8 65535), ("st3", .secArr 8 65535), ("i", .pubNum i)]
            "chunks" (.secBytesArr (List.replicate i 8 ++ [8])))) t := by
        apply Exists.intro; apply ct_push_secBytesArr
        · ct_ng
        · ct_eval
        · ct_lk
      rcases hpush with ⟨tp2, hpush⟩
      refine ⟨tp2 ++ [], ct_weaken_post ?_ (ct_seq hpush ct_nil)⟩
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, replicate_append_one]; ct_sub
  · dsimp only [invO]; exact ⟨_, by ct_straight⟩

/-! ## 3. keccakRound, keccakPermute, keccakAbsorbBlock, shake256Core -/

private theorem keccak_rot_bounds :
    ∀ src : Fin 25,
      Generated.Primitives.KECCAK_ROT_Q[src.val] < 4 ∧
      Generated.Primitives.KECCAK_ROT_S[src.val] < 16 ∧
      Generated.Primitives.KECCAK_ROT_RS[src.val] ≤ 16 ∧
      Generated.Primitives.KECCAK_ROT_MASK[src.val] ≤ 65535 ∧
      min 65535 (Generated.Primitives.KECCAK_ROT_MASK[src.val]) * 2 ^ (Generated.Primitives.KECCAK_ROT_S[src.val]) < 65536 := by
  decide

private theorem keccak_rot_lens :
    Generated.Primitives.KECCAK_ROT_Q.length = 25 ∧
    Generated.Primitives.KECCAK_ROT_S.length = 25 ∧
    Generated.Primitives.KECCAK_ROT_RS.length = 25 ∧
    Generated.Primitives.KECCAK_ROT_MASK.length = 25 := by decide

set_option maxHeartbeats 600000 in
theorem keccakRound_ct {r : Nat} (hr : r < 24) :
    ∃ t, CTStmts [("r", .pubNum r), ("l0", .secArr 25 65535), ("l1", .secArr 25 65535),
        ("l2", .secArr 25 65535), ("l3", .secArr 25 65535)]
      fn_keccakRound.body
      (.returned (.obj [("l3", .secArr 25 65535), ("l2", .secArr 25 65535), ("l1", .secArr 25 65535), ("l0", .secArr 25 65535)])) t := by
  dsimp only [fn_keccakRound]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl])
  let inv1 : Nat → AbsEnv := fun x => [("c0", .secArr x 65535), ("c1", .secArr x 65535), ("c2", .secArr x 65535), ("c3", .secArr x 65535),
    ("r", .pubNum r), ("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535)]
  refine ct_seq_ex (aenv1 := inv1 5) ?_ ?_
  · apply ct_forRange_ex (n := 5) (inv := inv1)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, inv1]; ct_sub
    · intro x hx
      simp only [inv1, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  dsimp only [inv1]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl])
  let inv2 : Nat → AbsEnv := fun x => [("d0", .secArr x 65535), ("d1", .secArr x 65535), ("d2", .secArr x 65535), ("d3", .secArr x 65535),
    ("c0", .secArr 5 65535), ("c1", .secArr 5 65535), ("c2", .secArr 5 65535), ("c3", .secArr 5 65535),
    ("r", .pubNum r), ("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535)]
  refine ct_seq_ex (aenv1 := inv2 5) ?_ ?_
  · apply ct_forRange_ex (n := 5) (inv := inv2)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, inv2]; ct_sub
    · intro x hx
      simp only [inv2, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  dsimp only [inv2]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl])
  let inv3 : Nat → AbsEnv := fun i => [("b0", .secArr i 65535), ("b1", .secArr i 65535), ("b2", .secArr i 65535), ("b3", .secArr i 65535),
    ("d0", .secArr 5 65535), ("d1", .secArr 5 65535), ("d2", .secArr 5 65535), ("d3", .secArr 5 65535),
    ("r", .pubNum r), ("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535)]
  refine ct_seq_ex (aenv1 := inv3 25) ?_ ?_
  · apply ct_forRange_ex (n := 25) (inv := inv3)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, inv3]; ct_sub
    · intro i hi
      simp only [inv3, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      let src := (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)
      have hsrc_lt : src < 25 := by dsimp only [src]; omega
      have ⟨hlenQ, hlenS, hlenRS, hlenM⟩ := keccak_rot_lens
      have hkb := keccak_rot_bounds ⟨src, hsrc_lt⟩
      let qv := Generated.Primitives.KECCAK_ROT_Q[src]'(by omega)
      let sv := Generated.Primitives.KECCAK_ROT_S[src]'(by omega)
      let rsv := Generated.Primitives.KECCAK_ROT_RS[src]'(by omega)
      let mv := Generated.Primitives.KECCAK_ROT_MASK[src]'(by omega)
      have hq_lt : qv < 4 := hkb.1
      have hs_lt : sv < 16 := hkb.2.1
      have hrs_le : rsv ≤ 16 := hkb.2.2.1
      have hmask_le : mv ≤ 65535 := hkb.2.2.2.1
      have hshl_lt : min 65535 mv * 2 ^ sv < 65536 := hkb.2.2.2.2
      have hrsv_div : 65535 / 2 ^ rsv < 65536 := Nat.lt_of_le_of_lt (Nat.div_le_self 65535 _) (by omega)
      have hq_lt' : Generated.Primitives.KECCAK_ROT_Q[(i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)]'(by dsimp only [src] at hsrc_lt; omega) < 4 := hq_lt
      -- x, y, src, col, t3, t2, t1, t0
      repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
      -- q, s, rs, mask
      refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (ct_index_pubArr ct_glob_KECCAK_ROT_Q (by ct_eval) (by dsimp only [src] at hsrc_lt ⊢; omega) (by ct_omega) (by show qv < SMI_LIMIT; ct_omega))⟩ ?_; dsimp only [absDecl]
      refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (ct_index_pubArr ct_glob_KECCAK_ROT_S (by ct_eval) (by dsimp only [src] at hsrc_lt ⊢; omega) (by ct_omega) (by show sv < SMI_LIMIT; ct_omega))⟩ ?_; dsimp only [absDecl]
      refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (ct_index_pubArr ct_glob_KECCAK_ROT_RS (by ct_eval) (by dsimp only [src] at hsrc_lt ⊢; omega) (by ct_omega) (by show rsv < SMI_LIMIT; ct_omega))⟩ ?_; dsimp only [absDecl]
      refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (ct_index_pubArr ct_glob_KECCAK_ROT_MASK (by ct_eval) (by dsimp only [src] at hsrc_lt ⊢; omega) (by ct_omega) (by show mv < SMI_LIMIT; ct_omega))⟩ ?_; dsimp only [absDecl]
      -- p3, p2, p1, p0
      repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
      let postIf : AbsEnv := [
        ("p0", .secNum 65535), ("p1", .secNum 65535), ("p2", .secNum 65535), ("p3", .secNum 65535),
        ("mask", .pubNum mv), ("rs", .pubNum rsv), ("s", .pubNum sv),
        ("b0", .secArr i 65535), ("b1", .secArr i 65535), ("b2", .secArr i 65535), ("b3", .secArr i 65535),
        ("d0", .secArr 5 65535), ("d1", .secArr 5 65535), ("d2", .secArr 5 65535), ("d3", .secArr 5 65535),
        ("r", .pubNum r), ("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535)]
      refine ct_seq_ex (aenv1 := postIf) ?_ ?_
      · apply ct_if_pub (by ct_eval)
        · intro _; apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
          · dsimp only [postIf]; ct_sub
        · intro _
          refine ct_seq_ex (aenv1 := postIf) ?_ ⟨_, ct_nil⟩
          apply ct_if_pub (by ct_eval)
          · intro _; apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
            · dsimp only [postIf]; ct_sub
          · intro _
            refine ct_seq_ex (aenv1 := postIf) ?_ ⟨_, ct_nil⟩
            apply ct_if_pub (by ct_eval)
            · intro _; apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
              · dsimp only [postIf]; ct_sub
            · intro _; exact ⟨_, ct_weaken_post (by dsimp only [postIf]; ct_sub) ct_nil⟩
      · have hrot : ∀ (ae : AbsEnv) (px py : String),
            absLookup ae px = some (.secNum 65535) → absLookup ae py = some (.secNum 65535) →
            absLookup ae "mask" = some (.pubNum mv) → absLookup ae "s" = some (.pubNum sv) →
            absLookup ae "rs" = some (.pubNum rsv) →
            CTExpr ae (.binop .bitOr (.binop .shl (.binop .bitAnd (.var px) (.var "mask")) (.var "s"))
              (.binop .ushr (.var py) (.var "rs"))) (.secNum 65535) ((([] ++ []) ++ []) ++ ([] ++ [])) := by
          intro ae px py hpx hpy hm hs hrs
          refine ct_binop (av1 := .secNum (min 65535 mv * 2 ^ sv)) (av2 := .secNum (65535 / 2 ^ rsv))
            (ct_binop (av1 := .secNum (min 65535 mv)) (av2 := .pubNum sv)
              (ct_binop (av1 := .secNum 65535) (av2 := .pubNum mv) (ct_var_local hpx) (ct_var_local hm) ?_)
              (ct_var_local hs) ?_)
            (ct_binop (av1 := .secNum 65535) (av2 := .pubNum rsv) (ct_var_local hpy) (ct_var_local hrs) ?_) ?_
          · dsimp only [absBinOp]; rw [ite_eq_left_iff.mpr (fun h => absurd (by ct_omega) h)]
          · dsimp only [absBinOp]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by ct_omega, by omega, by unfold SMI_LIMIT; omega⟩ h)]
          · dsimp only [absBinOp]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by ct_omega, by omega⟩ h)]
          · dsimp only [absBinOp]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hshl_lt, hrsv_div⟩ h)]
        dsimp only [postIf]
        apply Exists.intro; apply ct_weaken_post; rotate_left
        · apply ct_seq
          · apply ct_push_secNum (by ct_ng) (hrot _ "p3" "p2" (by ct_lk) (by ct_lk) (by ct_lk) (by ct_lk) (by ct_lk)) (by ct_lk) (by ct_omega) (by ct_omega)
          simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.max_self]
          apply ct_seq
          · apply ct_push_secNum (by ct_ng) (hrot _ "p2" "p1" (by ct_lk) (by ct_lk) (by ct_lk) (by ct_lk) (by ct_lk)) (by ct_lk) (by ct_omega) (by ct_omega)
          simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.max_self]
          apply ct_seq
          · apply ct_push_secNum (by ct_ng) (hrot _ "p1" "p0" (by ct_lk) (by ct_lk) (by ct_lk) (by ct_lk) (by ct_lk)) (by ct_lk) (by ct_omega) (by ct_omega)
          simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.max_self]
          apply ct_seq
          · apply ct_push_secNum (by ct_ng) (hrot _ "p0" "p3" (by ct_lk) (by ct_lk) (by ct_lk) (by ct_lk) (by ct_lk)) (by ct_lk) (by ct_omega) (by ct_omega)
          exact ct_nil
        · simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.max_self]; ct_sub
  dsimp only [inv3]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl])
  let inv4 : Nat → AbsEnv := fun i => [("n0", .secArr i 65535), ("n1", .secArr i 65535), ("n2", .secArr i 65535), ("n3", .secArr i 65535),
    ("b0", .secArr 25 65535), ("b1", .secArr 25 65535), ("b2", .secArr 25 65535), ("b3", .secArr 25 65535), ("r", .pubNum r)]
  refine ct_seq_ex (aenv1 := inv4 25) ?_ ?_
  · apply ct_forRange_ex (n := 25) (inv := inv4)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, inv4]; ct_sub
    · intro i hi
      simp only [inv4, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
      refine ct_seq_ex (aenv1 := inv4 (i + 1)) ?_ ⟨_, ct_nil⟩
      apply ct_if_pub (by ct_eval)
      · intro _; apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
        · dsimp only [inv4]; ct_sub
      · intro _; apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
        · dsimp only [inv4]; ct_sub
  · dsimp only [inv4]; exact ⟨_, by ct_straight⟩

theorem keccakPermute_ct :
    ∃ t, CTStmts [("a0", .secArr 25 65535), ("a1", .secArr 25 65535), ("a2", .secArr 25 65535), ("a3", .secArr 25 65535)]
      fn_keccakPermute.body
      (.returned (.obj [("l3", .secArr 25 65535), ("l2", .secArr 25 65535), ("l1", .secArr 25 65535), ("l0", .secArr 25 65535)])) t := by
  dsimp only [fn_keccakPermute]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
  let invR : Nat → AbsEnv := fun _ => [("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535)]
  refine ct_seq_ex (aenv1 := invR 24) ?_ ?_
  · apply ct_forRange_ex (n := 24) (inv := invR)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invR]; ct_sub
    · intro r hr
      simp only [invR, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rcases keccakRound_ct hr with ⟨tr, htr⟩
      have hnxt : ∃ t, CTExpr [("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535), ("r", .pubNum r)]
          (.call "keccakRound" [.var "l3", .var "l2", .var "l1", .var "l0", .var "r"])
          (.obj [("l3", .secArr 25 65535), ("l2", .secArr 25 65535), ("l1", .secArr 25 65535), ("l0", .secArr 25 65535)]) t := by
        apply Exists.intro; apply ct_call_fn (avs := [.secArr 25 65535, .secArr 25 65535, .secArr 25 65535, .secArr 25 65535, .pubNum r]) rfl rfl rfl (not_distGlobal_all rfl)
        · ct_list
        · exact htr
      rcases hnxt with ⟨tnxt, hnxt⟩
      refine ct_seq_ex ⟨tnxt, ct_decl (by ct_ng) hnxt⟩ ?_; dsimp only [absDecl]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  · dsimp only [invR]; exact ⟨_, by ct_straight⟩

theorem keccakAbsorbBlock_ct :
    ∃ t, CTStmts [("block", .secBytes 136), ("l0", .secArr 25 65535), ("l1", .secArr 25 65535),
        ("l2", .secArr 25 65535), ("l3", .secArr 25 65535)]
      fn_keccakAbsorbBlock.body
      (.returned (.obj [("l3", .secArr 25 65535), ("l2", .secArr 25 65535), ("l1", .secArr 25 65535), ("l0", .secArr 25 65535)])) t := by
  dsimp only [fn_keccakAbsorbBlock]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl])
  let invL : Nat → AbsEnv := fun lane => [("x0", .secArr lane 65535), ("x1", .secArr lane 65535),
    ("x2", .secArr lane 65535), ("x3", .secArr lane 65535), ("block", .secBytes 136),
    ("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535)]
  refine ct_seq_ex (aenv1 := invL 25) ?_ ?_
  · apply ct_forRange_ex (n := 25) (inv := invL)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invL]; ct_sub
    · intro lane hlane
      simp only [invL, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ct_seq_ex (aenv1 := invL (lane + 1)) ?_ ⟨_, ct_nil⟩
      apply ct_if_pub (by ct_eval)
      · intro hlt17
        have hlt17' : lane < 17 := by simpa using hlt17
        apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
        · dsimp only [invL]; ct_sub
      · intro _
        apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
        · dsimp only [invL]; ct_sub
  · dsimp only [invL]
    rcases keccakPermute_ct with ⟨tp, htp⟩
    apply Exists.intro; apply ct_seq_ret; apply ct_ret
    apply ct_call_fn (avs := [.secArr 25 65535, .secArr 25 65535, .secArr 25 65535, .secArr 25 65535]) rfl rfl rfl (not_distGlobal_all rfl)
    · ct_list
    · exact htp

private def shakePos (i : Nat) : Nat := if i = 0 then 0 else (i - 1) % 136 + 1

theorem shake256Core_ct {len outLen : Nat} (hlen : len < 2 ^ 26) (hout : outLen < 2 ^ 26) :
    ∃ t, CTStmts [("outLen", .pubNum outLen), ("msg", .secBytes len)]
      fn_shake256Core.body (.returned (.secBytes outLen)) t := by
  dsimp only [fn_shake256Core]
  rcases keccakAbsorbBlock_ct with ⟨tabs, habs⟩
  rcases keccakPermute_ct with ⟨tperm, hperm⟩
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl])
  let invZ : Nat → AbsEnv := fun i => [("init0", .secArr i 65535), ("init1", .secArr i 65535),
    ("init2", .secArr i 65535), ("init3", .secArr i 65535), ("outLen", .pubNum outLen), ("msg", .secBytes len)]
  refine ct_seq_ex (aenv1 := invZ 25) ?_ ?_
  · apply ct_forRange_ex (n := 25) (inv := invZ)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invZ]; ct_sub
    · intro i hi
      simp only [invZ, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  dsimp only [invZ]
  repeat (refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl])
  let invFB : Nat → AbsEnv := fun _ => [("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535),
    ("fullBlocks", .pubNum (len / 136)), ("outLen", .pubNum outLen), ("msg", .secBytes len)]
  refine ct_seq_ex (aenv1 := invFB (len / 136)) ?_ ?_
  · apply ct_forRange_ex (n := len / 136) (inv := invFB)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invFB]; ct_sub
    · intro b hb
      simp only [invFB, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have hbe : b * 136 + 136 ≤ len := by omega
      have hnxt : ∃ t, CTExpr [("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535),
          ("fullBlocks", .pubNum (len / 136)), ("outLen", .pubNum outLen), ("msg", .secBytes len), ("b", .pubNum b)]
          (.call "keccakAbsorbBlock" [.var "l3", .var "l2", .var "l1", .var "l0",
            .call "sliceBytes" [.var "msg", .binop .mul (.var "b") (.num 136),
              .binop .add (.binop .mul (.var "b") (.num 136)) (.num 136)]])
          (.obj [("l3", .secArr 25 65535), ("l2", .secArr 25 65535), ("l1", .secArr 25 65535), ("l0", .secArr 25 65535)]) t := by
        apply Exists.intro; apply ct_call_fn (avs := [.secArr 25 65535, .secArr 25 65535, .secArr 25 65535, .secArr 25 65535, .secBytes 136]) rfl rfl rfl (not_distGlobal_all rfl)
        · apply ct_list_cons; · ct_eval
          apply ct_list_cons; · ct_eval
          apply ct_list_cons; · ct_eval
          apply ct_list_cons; · ct_eval
          apply ct_list_cons
          · apply ct_builtin (avs := [.secBytes len, .pubNum (b * 136), .pubNum (b * 136 + 136)])
            · ct_list
            · simp only [absBuiltin]
              rw [ite_eq_left_iff.mpr (fun h => absurd (by ct_omega) h)]
              have : b * 136 + 136 - b * 136 = 136 := by omega
              rw [this]
          · exact ct_list_nil
        · exact habs
      rcases hnxt with ⟨tnxt, hnxt⟩
      refine ct_seq_ex ⟨tnxt, ct_decl (by ct_ng) hnxt⟩ ?_; dsimp only [absDecl]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  dsimp only [invFB]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl]
  let invT : Nat → AbsEnv := fun i => [("tailNums", .secArr i 255), ("rem", .pubNum (len - len / 136 * 136)),
    ("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535),
    ("fullBlocks", .pubNum (len / 136)), ("outLen", .pubNum outLen), ("msg", .secBytes len)]
  refine ct_seq_ex (aenv1 := invT 136) ?_ ?_
  · apply ct_forRange_ex (n := 136) (inv := invT)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invT]; ct_sub
    · intro i hi
      simp only [invT, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ct_seq_ex (ct_decl_ex (av := .secNum 255) (by ct_ng) ?_) ?_
      · apply ct_cond_pub (by ct_eval)
        · intro hlt; have hlt' : i < len - len / 136 * 136 := by simpa using hlt
          exact ⟨_, by ct_eval⟩
        · intro _; exact ⟨_, ct_expr_weaken (by ct_eval) (.pubToSec (by omega) (by ct_omega))⟩
      dsimp only [absDecl]
      refine ct_seq_ex (ct_decl_ex (av := .secNum 255) (by ct_ng) ?_) ?_
      · apply ct_cond_pub (by ct_eval)
        · intro _; exact ⟨_, ct_bitXor_byte (by ct_eval) (by ct_eval) (by omega) (by omega)⟩
        · intro _; exact ⟨_, by ct_eval⟩
      dsimp only [absDecl]
      refine ct_seq_ex (ct_decl_ex (av := .secNum 255) (by ct_ng) ?_) ?_
      · apply ct_cond_pub (by ct_eval)
        · intro _; exact ⟨_, ct_bitXor_byte (by ct_eval) (by ct_eval) (by omega) (by omega)⟩
        · intro _; exact ⟨_, by ct_eval⟩
      dsimp only [absDecl]
      apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
      · ct_sub
  dsimp only [invT]
  refine ct_seq_ex (ct_decl_ex (av := .obj [("l3", .secArr 25 65535), ("l2", .secArr 25 65535), ("l1", .secArr 25 65535), ("l0", .secArr 25 65535)]) (by ct_ng) ?_) ?_
  · apply Exists.intro; apply ct_call_fn (avs := [.secArr 25 65535, .secArr 25 65535, .secArr 25 65535, .secArr 25 65535, .secBytes 136]) rfl rfl rfl (not_distGlobal_all rfl)
    · ct_list
    · exact habs
  dsimp only [absDecl]
  refine ct_seq_ex ⟨_, ct_assign (by ct_ng) (by ct_eval)⟩ ?_; simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine ct_seq_ex ⟨_, ct_assign (by ct_ng) (by ct_eval)⟩ ?_; simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine ct_seq_ex ⟨_, ct_assign (by ct_ng) (by ct_eval)⟩ ?_; simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine ct_seq_ex ⟨_, ct_assign (by ct_ng) (by ct_eval)⟩ ?_; simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl]
  let invSq : Nat → AbsEnv := fun i => [("pos", .pubNum (shakePos i)), ("outNums", .secArr i 255),
    ("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535),
    ("outLen", .pubNum outLen)]
  refine ct_seq_ex (aenv1 := invSq outLen) ?_ ?_
  · apply ct_forRange_ex (n := outLen) (inv := invSq)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invSq, shakePos]; ct_sub
    · intro i hi
      simp only [invSq, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have hsp_le : shakePos i ≤ 136 := by dsimp only [shakePos]; split <;> omega
      let curPos := if shakePos i == 136 then 0 else shakePos i
      have hcur_lt : curPos < 136 := by
        dsimp only [curPos]; by_cases h : (shakePos i == 136) = true
        · simp [h]
        · simp only [h, Bool.false_eq_true, ↓reduceIte]; have hne : shakePos i ≠ 136 := fun heq => h (beq_iff_eq.mpr heq); omega
      have hcur_succ : curPos + 1 = shakePos (i + 1) := by
        dsimp only [curPos, shakePos]
        cases i with
        | zero => decide
        | succ m =>
          by_cases h135 : m % 136 = 135
          · have h1 : (m % 136 + 1 == 136) = true := by simp [h135]
            have h2 : (m + 1) % 136 = 0 := by omega
            simp [h1, h2]
          · have h1 : (m % 136 + 1 == 136) = false := by simp; omega
            have h2 : (m + 1) % 136 = m % 136 + 1 := by omega
            simp [h1, h2]
      let midEnv : AbsEnv := [("pos", .pubNum curPos), ("outNums", .secArr i 255),
        ("l0", .secArr 25 65535), ("l1", .secArr 25 65535), ("l2", .secArr 25 65535), ("l3", .secArr 25 65535),
        ("outLen", .pubNum outLen)]
      refine ct_seq_ex (aenv1 := midEnv) ?_ ?_
      · apply ct_if_pub (by ct_eval)
        · intro heq136
          refine ct_seq_ex (ct_decl_ex (av := .obj [("l3", .secArr 25 65535), ("l2", .secArr 25 65535), ("l1", .secArr 25 65535), ("l0", .secArr 25 65535)]) (by ct_ng) ?_) ?_
          · apply Exists.intro; apply ct_call_fn (avs := [.secArr 25 65535, .secArr 25 65535, .secArr 25 65535, .secArr 25 65535]) rfl rfl rfl (not_distGlobal_all rfl)
            · ct_list
            · exact hperm
          dsimp only [absDecl]
          apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
          · dsimp only [midEnv, curPos]; simp only [heq136, ↓reduceIte]; ct_sub
        · intro hne136
          exact ⟨_, ct_weaken_post (by dsimp only [midEnv, curPos]; simp only [hne136, Bool.false_eq_true, ↓reduceIte]; ct_sub) ct_nil⟩
      · dsimp only [midEnv]
        refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl]
        refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl]
        refine ct_seq_ex (ct_decl_ex (av := .secNum 65535) (by ct_ng) (by apply ct_cond_pub (by ct_eval) <;> intro _ <;> exact ⟨_, by ct_eval⟩)) ?_; dsimp only [absDecl]
        refine ct_seq_ex (ct_decl_ex (av := .secNum 65535) (by ct_ng) (by apply ct_cond_pub (by ct_eval) <;> intro _ <;> exact ⟨_, by ct_eval⟩)) ?_; dsimp only [absDecl]
        refine ct_seq_ex (ct_decl_ex (av := .secNum 65535) (by ct_ng) (by apply ct_cond_pub (by ct_eval) <;> intro _ <;> exact ⟨_, by ct_eval⟩)) ?_; dsimp only [absDecl]
        have hdiv_lt : 65535 / 2 ^ (curPos % 8 % 2 * 8) ≤ 65535 := Nat.div_le_self _ _
        apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
        · rw [hcur_succ]; ct_sub
  · dsimp only [invSq]; exact ⟨_, by ct_straight⟩

/-! ## 4. hmacSha256Core, hmacSha512Core, bytesEqualCore -/

theorem hmacSha256Core_ct {klen mlen : Nat} (hk : klen < 2 ^ 26) (hm : mlen < 2 ^ 26) :
    ∃ t, CTStmts [("msg", .secBytes mlen), ("key", .secBytes klen)]
      fn_hmacSha256Core.body (.returned (.secBytes 32)) t := by
  dsimp only [fn_hmacSha256Core]
  let effLen := if klen > 64 then 32 else klen
  have heff_le : effLen ≤ 64 := by dsimp only [effLen]; split <;> omega
  have hk_expr : ∃ t, CTExpr [("msg", .secBytes mlen), ("key", .secBytes klen)]
      (.cond (.binop .gt (.prop (.var "key") "length") (.num 64)) (.call "sha256Core" [.var "key"]) (.var "key"))
      (.secBytes effLen) t := by
    apply ct_cond_pub (by ct_eval)
    · intro hgt; have hgt' : klen > 64 := by simpa using hgt
      rcases sha256Core_ct (by omega : klen < 2 ^ 27) with ⟨thk, hthk⟩
      apply Exists.intro; dsimp only [effLen]; simp only [hgt', ↓reduceIte]
      apply ct_call_fn (avs := [.secBytes klen]) rfl rfl rfl (not_distGlobal_all rfl)
      · ct_list
      · exact hthk
    · intro hle; have hle' : ¬ klen > 64 := by simpa using hle
      dsimp only [effLen]; simp only [hle', ↓reduceIte]; exact ⟨_, by ct_eval⟩
  rcases hk_expr with ⟨tk, hk_expr⟩
  refine ct_seq_ex ⟨tk, ct_decl (by ct_ng) hk_expr⟩ ?_; dsimp only [absDecl]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl]
  let invI : Nat → AbsEnv := fun i => [("ipadNums", .secArr i 255), ("k", .secBytes effLen), ("msg", .secBytes mlen)]
  refine ct_seq_ex (aenv1 := invI 64) ?_ ?_
  · apply ct_forRange_ex (n := 64) (inv := invI)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invI]; ct_sub
    · intro i hi
      simp only [invI, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ct_seq_ex (ct_decl_ex (av := .secNum 255) (by ct_ng) ?_) ?_
      · apply ct_cond_pub (by ct_eval)
        · intro hlt; have hlt' : i < effLen := by simpa using hlt
          exact ⟨_, by ct_eval⟩
        · intro _; exact ⟨_, ct_expr_weaken (by ct_eval) (.pubToSec (by omega) (by ct_omega))⟩
      dsimp only [absDecl]
      refine ⟨_, ct_weaken_post ?_ (ct_seq (ct_push_secNum (by ct_ng) (ct_bitXor_byte (by ct_eval) (by ct_eval) (by omega) (by omega)) (by ct_lk) (by ct_omega) (by ct_omega)) ct_nil)⟩
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.max_self]; ct_sub
  dsimp only [invI]
  rcases sha256Core_ct (len := 64 + mlen) (by omega) with ⟨tin, htin⟩
  refine ct_seq_ex (ct_decl_ex (av := .secBytes 32) (by ct_ng) ?_) ?_
  · apply Exists.intro; apply ct_call_fn (avs := [.secBytes (64 + mlen)]) rfl rfl rfl (not_distGlobal_all rfl)
    · apply ct_list_cons
      · apply ct_builtin (avs := [.secBytesArr [64, mlen]])
        · apply ct_list_cons
          · apply ct_arr_secBytes (lens := [64, mlen]); ct_list
          · exact ct_list_nil
        · simp [absBuiltin]
      · exact ct_list_nil
    · exact htin
  dsimp only [absDecl]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl]
  let invO : Nat → AbsEnv := fun i => [("opadNums", .secArr i 255), ("inner", .secBytes 32), ("k", .secBytes effLen)]
  refine ct_seq_ex (aenv1 := invO 64) ?_ ?_
  · apply ct_forRange_ex (n := 64) (inv := invO)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invO]; ct_sub
    · intro i hi
      simp only [invO, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ct_seq_ex (ct_decl_ex (av := .secNum 255) (by ct_ng) ?_) ?_
      · apply ct_cond_pub (by ct_eval)
        · intro hlt; have hlt' : i < effLen := by simpa using hlt
          exact ⟨_, by ct_eval⟩
        · intro _; exact ⟨_, ct_expr_weaken (by ct_eval) (.pubToSec (by omega) (by ct_omega))⟩
      dsimp only [absDecl]
      refine ⟨_, ct_weaken_post ?_ (ct_seq (ct_push_secNum (by ct_ng) (ct_bitXor_byte (by ct_eval) (by ct_eval) (by omega) (by omega)) (by ct_lk) (by ct_omega) (by ct_omega)) ct_nil)⟩
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.max_self]; ct_sub
  dsimp only [invO]
  rcases sha256Core_ct (len := 96) (by omega) with ⟨tout, htout⟩
  apply Exists.intro; apply ct_seq_ret; apply ct_ret
  apply ct_call_fn (avs := [.secBytes 96]) rfl rfl rfl (not_distGlobal_all rfl)
  · apply ct_list_cons
    · apply ct_builtin (avs := [.secBytesArr [64, 32]])
      · apply ct_list_cons
        · apply ct_arr_secBytes (lens := [64, 32]); ct_list
        · exact ct_list_nil
      · simp [absBuiltin]
    · exact ct_list_nil
  · exact htout

theorem hmacSha512Core_ct {klen mlen : Nat} (hk : klen < 2 ^ 26) (hm : mlen < 2 ^ 26) :
    ∃ t, CTStmts [("msg", .secBytes mlen), ("key", .secBytes klen)]
      fn_hmacSha512Core.body (.returned (.secBytes 64)) t := by
  dsimp only [fn_hmacSha512Core]
  let effLen := if klen > 128 then 64 else klen
  have heff_le : effLen ≤ 128 := by dsimp only [effLen]; split <;> omega
  have hk_expr : ∃ t, CTExpr [("msg", .secBytes mlen), ("key", .secBytes klen)]
      (.cond (.binop .gt (.prop (.var "key") "length") (.num 128)) (.call "sha512Core" [.var "key"]) (.var "key"))
      (.secBytes effLen) t := by
    apply ct_cond_pub (by ct_eval)
    · intro hgt; have hgt' : klen > 128 := by simpa using hgt
      rcases sha512Core_ct (by omega : klen < 2 ^ 27) with ⟨thk, hthk⟩
      apply Exists.intro; dsimp only [effLen]; simp only [hgt', ↓reduceIte]
      apply ct_call_fn (avs := [.secBytes klen]) rfl rfl rfl (not_distGlobal_all rfl)
      · ct_list
      · exact hthk
    · intro hle; have hle' : ¬ klen > 128 := by simpa using hle
      dsimp only [effLen]; simp only [hle', ↓reduceIte]; exact ⟨_, by ct_eval⟩
  rcases hk_expr with ⟨tk, hk_expr⟩
  refine ct_seq_ex ⟨tk, ct_decl (by ct_ng) hk_expr⟩ ?_; dsimp only [absDecl]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl]
  let invI : Nat → AbsEnv := fun i => [("ipadNums", .secArr i 255), ("k", .secBytes effLen), ("msg", .secBytes mlen)]
  refine ct_seq_ex (aenv1 := invI 128) ?_ ?_
  · apply ct_forRange_ex (n := 128) (inv := invI)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invI]; ct_sub
    · intro i hi
      simp only [invI, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ct_seq_ex (ct_decl_ex (av := .secNum 255) (by ct_ng) ?_) ?_
      · apply ct_cond_pub (by ct_eval)
        · intro hlt; have hlt' : i < effLen := by simpa using hlt
          exact ⟨_, by ct_eval⟩
        · intro _; exact ⟨_, ct_expr_weaken (by ct_eval) (.pubToSec (by omega) (by ct_omega))⟩
      dsimp only [absDecl]
      refine ⟨_, ct_weaken_post ?_ (ct_seq (ct_push_secNum (by ct_ng) (ct_bitXor_byte (by ct_eval) (by ct_eval) (by omega) (by omega)) (by ct_lk) (by ct_omega) (by ct_omega)) ct_nil)⟩
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.max_self]; ct_sub
  dsimp only [invI]
  rcases sha512Core_ct (len := 128 + mlen) (by omega) with ⟨tin, htin⟩
  refine ct_seq_ex (ct_decl_ex (av := .secBytes 64) (by ct_ng) ?_) ?_
  · apply Exists.intro; apply ct_call_fn (avs := [.secBytes (128 + mlen)]) rfl rfl rfl (not_distGlobal_all rfl)
    · apply ct_list_cons
      · apply ct_builtin (avs := [.secBytesArr [128, mlen]])
        · apply ct_list_cons
          · apply ct_arr_secBytes (lens := [128, mlen]); ct_list
          · exact ct_list_nil
        · simp [absBuiltin]
      · exact ct_list_nil
    · exact htin
  dsimp only [absDecl]
  refine ct_seq_ex ⟨_, ct_decl (by ct_ng) ct_arr_nil⟩ ?_; dsimp only [absDecl]
  let invO : Nat → AbsEnv := fun i => [("opadNums", .secArr i 255), ("inner", .secBytes 64), ("k", .secBytes effLen)]
  refine ct_seq_ex (aenv1 := invO 128) ?_ ?_
  · apply ct_forRange_ex (n := 128) (inv := invO)
    · ct_ng
    · ct_eval
    · ct_omega
    · dsimp only [absDecl, invO]; ct_sub
    · intro i hi
      simp only [invO, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine ct_seq_ex (ct_decl_ex (av := .secNum 255) (by ct_ng) ?_) ?_
      · apply ct_cond_pub (by ct_eval)
        · intro hlt; have hlt' : i < effLen := by simpa using hlt
          exact ⟨_, by ct_eval⟩
        · intro _; exact ⟨_, ct_expr_weaken (by ct_eval) (.pubToSec (by omega) (by ct_omega))⟩
      dsimp only [absDecl]
      refine ⟨_, ct_weaken_post ?_ (ct_seq (ct_push_secNum (by ct_ng) (ct_bitXor_byte (by ct_eval) (by ct_eval) (by omega) (by omega)) (by ct_lk) (by ct_omega) (by ct_omega)) ct_nil)⟩
      simp only [absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.max_self]; ct_sub
  dsimp only [invO]
  rcases sha512Core_ct (len := 192) (by omega) with ⟨tout, htout⟩
  apply Exists.intro; apply ct_seq_ret; apply ct_ret
  apply ct_call_fn (avs := [.secBytes 192]) rfl rfl rfl (not_distGlobal_all rfl)
  · apply ct_list_cons
    · apply ct_builtin (avs := [.secBytesArr [128, 64]])
      · apply ct_list_cons
        · apply ct_arr_secBytes (lens := [128, 64]); ct_list
        · exact ct_list_nil
      · simp [absBuiltin]
    · exact ct_list_nil
  · exact htout

theorem bytesEqualCore_ct {alen blen : Nat} (ha : alen < 2 ^ 26) (hb : blen < 2 ^ 26) :
    ∃ t, CTStmts [("b", .secBytes blen), ("a", .secBytes alen)]
      fn_bytesEqualCore.body (.returned .secBool) t := by
  dsimp only [fn_bytesEqualCore]
  by_cases heq : alen = blen
  · subst heq
    have hif : ∃ t, CTStmt [("b", .secBytes alen), ("a", .secBytes alen)]
        (.ifStmt (.binop .neq (.prop (.var "a") "length") (.prop (.var "b") "length")) [.ret (.bool false)] [])
        (.cont [("b", .secBytes alen), ("a", .secBytes alen)]) t := by
      apply ct_if_pub (b := false)
      · have : (alen != alen) = false := by simp
        rw [← this]; ct_eval
      · intro h; cases h
      · intro _; exact ⟨_, ct_nil⟩
    refine ct_seq_ex hif ?_
    refine ct_seq_ex ⟨_, ct_decl (by ct_ng) (by ct_eval)⟩ ?_; dsimp only [absDecl]
    let invE : Nat → AbsEnv := fun _ => [("diff", .secNum 65535), ("b", .secBytes alen), ("a", .secBytes alen)]
    refine ct_seq_ex (aenv1 := invE alen) ?_ ?_
    · apply ct_forRange_ex (n := alen) (inv := invE)
      · ct_ng
      · ct_eval
      · ct_omega
      · dsimp only [absDecl, invE]; ct_sub
      · intro i hi
        simp only [invE, absSet, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        apply Exists.intro; apply ct_weaken_post; rotate_left; · ct_straight
        · ct_sub
    · dsimp only [invE]; exact ⟨_, by ct_straight⟩
  · have hif : ∃ t, CTStmt [("b", .secBytes blen), ("a", .secBytes alen)]
        (.ifStmt (.binop .neq (.prop (.var "a") "length") (.prop (.var "b") "length")) [.ret (.bool false)] [])
        (.returned .secBool) t := by
      apply ct_if_pub (b := true)
      · have : (alen != blen) = true := bne_iff_ne.mpr heq
        rw [← this]; ct_eval
      · intro _; exact ⟨_, ct_seq_ret (ct_ret (ct_expr_weaken ct_bool (.pubBoolToSec false)))⟩
      · intro h; cases h
    rcases hif with ⟨t, hif⟩
    exact ⟨t, ct_seq_ret hif⟩

/-! ## 5. Headline Smi-Safety & Constant-Time Leakage Independence Theorems on dist/primitives.js -/

theorem sha256Core_smi_ct (len : Nat) (hlen : len < 2 ^ 26) :
    ∃ trace, ∀ m1 m2 : Bytes, m1.length = len → m2.length = len →
      RunsCT distProgram distGlobals "sha256Core" [.bytes m1] (.bytes (Spec.sha256 m1)) trace ∧
      RunsCT distProgram distGlobals "sha256Core" [.bytes m2] (.bytes (Spec.sha256 m2)) trace := by
  rcases sha256Core_ct (by omega : len < 2 ^ 27) with ⟨trace, hct⟩
  refine ⟨trace, fun m1 m2 h1 h2 => ?_⟩
  have hgo : ∀ m : Bytes, m.length = len →
      RunsCT distProgram distGlobals "sha256Core" [.bytes m] (.bytes (Spec.sha256 m)) trace := by
    intro m hm
    rcases ct_to_runsCT (fname := "sha256Core") (fn := fn_sha256Core) (avs := [.secBytes len]) rfl rfl (not_distGlobal_all rfl) hct [.bytes m] (.cons (.secBytes hm) .nil) with ⟨res, hrun, _⟩
    have hspec : CoreJS.RunsTo distProgram distGlobals "sha256Core" [.bytes m] (.bytes (Spec.sha256 m)) :=
      CoreJS.BridgePrimitives.sha256Core_runsTo m _ (Proofs.PrimSha256.sha256Core_correct m (by omega))
    have hdet : res = .bytes (Spec.sha256 m) := by
      rcases runsCT_implies_runsTo hrun with ⟨f1, hr1⟩
      rcases hspec with ⟨f2, hr2⟩
      have h1' := CoreJS.evalCall_mono (Nat.le_max_left f1 f2) hr1
      have h2' := CoreJS.evalCall_mono (Nat.le_max_right f1 f2) hr2
      rw [h1'] at h2'; cases h2'; rfl
    rwa [hdet] at hrun
  exact ⟨hgo m1 h1, hgo m2 h2⟩

theorem sha512Core_smi_ct (len : Nat) (hlen : len < 2 ^ 26) :
    ∃ trace, ∀ m1 m2 : Bytes, m1.length = len → m2.length = len →
      RunsCT distProgram distGlobals "sha512Core" [.bytes m1] (.bytes (Spec.sha512 m1)) trace ∧
      RunsCT distProgram distGlobals "sha512Core" [.bytes m2] (.bytes (Spec.sha512 m2)) trace := by
  rcases sha512Core_ct (by omega : len < 2 ^ 27) with ⟨trace, hct⟩
  refine ⟨trace, fun m1 m2 h1 h2 => ?_⟩
  have hgo : ∀ m : Bytes, m.length = len →
      RunsCT distProgram distGlobals "sha512Core" [.bytes m] (.bytes (Spec.sha512 m)) trace := by
    intro m hm
    rcases ct_to_runsCT (fname := "sha512Core") (fn := fn_sha512Core) (avs := [.secBytes len]) rfl rfl (not_distGlobal_all rfl) hct [.bytes m] (.cons (.secBytes hm) .nil) with ⟨res, hrun, _⟩
    have hspec : CoreJS.RunsTo distProgram distGlobals "sha512Core" [.bytes m] (.bytes (Spec.sha512 m)) :=
      CoreJS.BridgePrimitives.sha512Core_runsTo m _ (Proofs.PrimSha512.sha512Core_correct m (by omega))
    have hdet : res = .bytes (Spec.sha512 m) := by
      rcases runsCT_implies_runsTo hrun with ⟨f1, hr1⟩
      rcases hspec with ⟨f2, hr2⟩
      have h1' := CoreJS.evalCall_mono (Nat.le_max_left f1 f2) hr1
      have h2' := CoreJS.evalCall_mono (Nat.le_max_right f1 f2) hr2
      rw [h1'] at h2'; cases h2'; rfl
    rwa [hdet] at hrun
  exact ⟨hgo m1 h1, hgo m2 h2⟩

theorem shake256Core_smi_ct (len outLen : Nat) (hlen : len < 2 ^ 26) (hout : outLen < 2 ^ 26) :
    ∃ trace, ∀ m1 m2 : Bytes, m1.length = len → m2.length = len →
      RunsCT distProgram distGlobals "shake256Core" [.bytes m1, jsNumOfNat outLen] (.bytes (Spec.shake256 m1 outLen)) trace ∧
      RunsCT distProgram distGlobals "shake256Core" [.bytes m2, jsNumOfNat outLen] (.bytes (Spec.shake256 m2 outLen)) trace := by
  rcases shake256Core_ct hlen hout with ⟨trace, hct⟩
  refine ⟨trace, fun m1 m2 h1 h2 => ?_⟩
  have hgo : ∀ m : Bytes, m.length = len →
      RunsCT distProgram distGlobals "shake256Core" [.bytes m, jsNumOfNat outLen] (.bytes (Spec.shake256 m outLen)) trace := by
    intro m hm
    rcases ct_to_runsCT (fname := "shake256Core") (fn := fn_shake256Core) (avs := [.secBytes len, .pubNum outLen]) rfl rfl (not_distGlobal_all rfl) hct [.bytes m, jsNumOfNat outLen]
      (.cons (.secBytes hm) (.cons (.pubNum (by unfold SMI_LIMIT; omega)) .nil)) with ⟨res, hrun, _⟩
    have hspec : CoreJS.RunsTo distProgram distGlobals "shake256Core" [.bytes m, jsNumOfNat outLen] (.bytes (Spec.shake256 m outLen)) :=
      CoreJS.BridgePrimitives.shake256Core_runsTo m outLen _ (Proofs.PrimShake256.shake256Core_correct m outLen (by omega) (by omega))
    have hdet : res = .bytes (Spec.shake256 m outLen) := by
      rcases runsCT_implies_runsTo hrun with ⟨f1, hr1⟩
      rcases hspec with ⟨f2, hr2⟩
      have h1' := CoreJS.evalCall_mono (Nat.le_max_left f1 f2) hr1
      have h2' := CoreJS.evalCall_mono (Nat.le_max_right f1 f2) hr2
      rw [h1'] at h2'; cases h2'; rfl
    rwa [hdet] at hrun
  exact ⟨hgo m1 h1, hgo m2 h2⟩

theorem hmacSha256Core_smi_ct (klen mlen : Nat) (hk : klen < 2 ^ 26) (hm : mlen < 2 ^ 26) :
    ∃ trace, ∀ k1 k2 m1 m2 : Bytes, k1.length = klen → k2.length = klen → m1.length = mlen → m2.length = mlen →
      RunsCT distProgram distGlobals "hmacSha256Core" [.bytes k1, .bytes m1] (.bytes (Spec.hmacSha256 k1 m1)) trace ∧
      RunsCT distProgram distGlobals "hmacSha256Core" [.bytes k2, .bytes m2] (.bytes (Spec.hmacSha256 k2 m2)) trace := by
  rcases hmacSha256Core_ct hk hm with ⟨trace, hct⟩
  refine ⟨trace, fun k1 k2 m1 m2 hk1 hk2 hm1 hm2 => ?_⟩
  have hgo : ∀ k m : Bytes, k.length = klen → m.length = mlen →
      RunsCT distProgram distGlobals "hmacSha256Core" [.bytes k, .bytes m] (.bytes (Spec.hmacSha256 k m)) trace := by
    intro k m hkl hml
    rcases ct_to_runsCT (fname := "hmacSha256Core") (fn := fn_hmacSha256Core) (avs := [.secBytes klen, .secBytes mlen]) rfl rfl (not_distGlobal_all rfl) hct [.bytes k, .bytes m]
      (.cons (.secBytes hkl) (.cons (.secBytes hml) .nil)) with ⟨res, hrun, _⟩
    have hspec : CoreJS.RunsTo distProgram distGlobals "hmacSha256Core" [.bytes k, .bytes m] (.bytes (Spec.hmacSha256 k m)) :=
      CoreJS.BridgePrimitives.hmacSha256Core_runsTo k m _ (Proofs.PrimSha256.hmacSha256Core_correct k m (by omega) (by omega))
    have hdet : res = .bytes (Spec.hmacSha256 k m) := by
      rcases runsCT_implies_runsTo hrun with ⟨f1, hr1⟩
      rcases hspec with ⟨f2, hr2⟩
      have h1' := CoreJS.evalCall_mono (Nat.le_max_left f1 f2) hr1
      have h2' := CoreJS.evalCall_mono (Nat.le_max_right f1 f2) hr2
      rw [h1'] at h2'; cases h2'; rfl
    rwa [hdet] at hrun
  exact ⟨hgo k1 m1 hk1 hm1, hgo k2 m2 hk2 hm2⟩

theorem hmacSha512Core_smi_ct (klen mlen : Nat) (hk : klen < 2 ^ 26) (hm : mlen < 2 ^ 26) :
    ∃ trace, ∀ k1 k2 m1 m2 : Bytes, k1.length = klen → k2.length = klen → m1.length = mlen → m2.length = mlen →
      RunsCT distProgram distGlobals "hmacSha512Core" [.bytes k1, .bytes m1] (.bytes (Spec.hmacSha512 k1 m1)) trace ∧
      RunsCT distProgram distGlobals "hmacSha512Core" [.bytes k2, .bytes m2] (.bytes (Spec.hmacSha512 k2 m2)) trace := by
  rcases hmacSha512Core_ct hk hm with ⟨trace, hct⟩
  refine ⟨trace, fun k1 k2 m1 m2 hk1 hk2 hm1 hm2 => ?_⟩
  have hgo : ∀ k m : Bytes, k.length = klen → m.length = mlen →
      RunsCT distProgram distGlobals "hmacSha512Core" [.bytes k, .bytes m] (.bytes (Spec.hmacSha512 k m)) trace := by
    intro k m hkl hml
    rcases ct_to_runsCT (fname := "hmacSha512Core") (fn := fn_hmacSha512Core) (avs := [.secBytes klen, .secBytes mlen]) rfl rfl (not_distGlobal_all rfl) hct [.bytes k, .bytes m]
      (.cons (.secBytes hkl) (.cons (.secBytes hml) .nil)) with ⟨res, hrun, _⟩
    have hspec : CoreJS.RunsTo distProgram distGlobals "hmacSha512Core" [.bytes k, .bytes m] (.bytes (Spec.hmacSha512 k m)) :=
      CoreJS.BridgePrimitives.hmacSha512Core_runsTo k m _ (Proofs.PrimSha512.hmacSha512Core_correct k m (by omega) (by omega))
    have hdet : res = .bytes (Spec.hmacSha512 k m) := by
      rcases runsCT_implies_runsTo hrun with ⟨f1, hr1⟩
      rcases hspec with ⟨f2, hr2⟩
      have h1' := CoreJS.evalCall_mono (Nat.le_max_left f1 f2) hr1
      have h2' := CoreJS.evalCall_mono (Nat.le_max_right f1 f2) hr2
      rw [h1'] at h2'; cases h2'; rfl
    rwa [hdet] at hrun
  exact ⟨hgo k1 m1 hk1 hm1, hgo k2 m2 hk2 hm2⟩

theorem bytesEqualCore_smi_ct (alen blen : Nat) (ha : alen < 2 ^ 26) (hb : blen < 2 ^ 26) :
    ∃ trace, ∀ a1 a2 b1 b2 : Bytes, a1.length = alen → a2.length = alen → b1.length = blen → b2.length = blen →
      RunsCT distProgram distGlobals "bytesEqualCore" [.bytes a1, .bytes b1] (.bool (a1 == b1)) trace ∧
      RunsCT distProgram distGlobals "bytesEqualCore" [.bytes a2, .bytes b2] (.bool (a2 == b2)) trace := by
  rcases bytesEqualCore_ct ha hb with ⟨trace, hct⟩
  refine ⟨trace, fun a1 a2 b1 b2 ha1 ha2 hb1 hb2 => ?_⟩
  have hgo : ∀ a b : Bytes, a.length = alen → b.length = blen →
      RunsCT distProgram distGlobals "bytesEqualCore" [.bytes a, .bytes b] (.bool (a == b)) trace := by
    intro a b hal hbl
    rcases ct_to_runsCT (fname := "bytesEqualCore") (fn := fn_bytesEqualCore) (avs := [.secBytes alen, .secBytes blen]) rfl rfl (not_distGlobal_all rfl) hct [.bytes a, .bytes b]
      (.cons (.secBytes hal) (.cons (.secBytes hbl) .nil)) with ⟨res, hrun, _⟩
    have hspec : CoreJS.RunsTo distProgram distGlobals "bytesEqualCore" [.bytes a, .bytes b] (.bool (a == b)) :=
      CoreJS.BridgePrimitives.bytesEqualCore_runsTo a b _ (Proofs.PrimSha256.bytesEqualCore_correct a b (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega))
    have hdet : res = .bool (a == b) := by
      rcases runsCT_implies_runsTo hrun with ⟨f1, hr1⟩
      rcases hspec with ⟨f2, hr2⟩
      have h1' := CoreJS.evalCall_mono (Nat.le_max_left f1 f2) hr1
      have h2' := CoreJS.evalCall_mono (Nat.le_max_right f1 f2) hr2
      rw [h1'] at h2'; cases h2'; rfl
    rwa [hdet] at hrun
  exact ⟨hgo a1 b1 ha1 hb1, hgo a2 b2 ha2 hb2⟩

end CoreJS.SmiCT
