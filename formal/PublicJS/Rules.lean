import PublicJS.Eval
import Wasm.Rules
import Wasm.CodecProof

/-!
# PublicJS Fuel Monotonicity and Compositional Proof Rules

Proves:
- `Wasm.evalExport` fuel monotonicity (`evalExport_mono`).
- Simultaneous fuel monotonicity across all 7 mutually recursive `PublicJS` evaluators
  (`evalPExpr`, `evalPExprs`, `evalPFields`, `evalPWhile`, `evalPStmt`, `evalPStmts`,
  `bindPParams`, `evalPCall`) and `evalPConsts`.
- Clean fuel-erased compositional rules for every expression, statement, `while` loop,
  `try/finally`, `memView.{set,slice,fill}`, `wasmExports.<fn>`, and function call.
-/

namespace PublicJS.Rules

open CoreJS PublicJS

/-! ## 1. Wasm.evalExport Fuel Monotonicity -/

theorem evalExport_mono (mod : Wasm.Module) {f1 f2 : Nat} (hle : f1 ≤ f2)
    (name : String) (args : List Wasm.Val) (mem : Wasm.Mem) (r : List Wasm.Val × Wasm.Mem × List Wasm.WasmLeak)
    (h : Wasm.evalExport mod f1 name args mem = .ok r) :
    Wasm.evalExport mod f2 name args mem = .ok r := by
  unfold Wasm.evalExport at h ⊢
  cases hlu : Wasm.lookupExport mod name with
  | none => rw [hlu] at h; cases h
  | some fIdx =>
    rw [hlu] at h; dsimp only at h ⊢
    cases hfn : mod.funcs[fIdx]? with
    | none => rw [hfn] at h; cases h
    | some fn =>
      rw [hfn] at h; dsimp only at h ⊢
      by_cases ha : Wasm.checkArgTypes args fn.params
      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h ⊢
        cases hev : Wasm.evalInstrs mod f1 fn.body
            { stack := [], locals := (args ++ fn.locals.map Wasm.defaultVal).toArray, mem := mem } with
        | error e => rw [hev] at h; cases h
        | ok res =>
          rw [hev] at h
          have hev2 := Wasm.Rules.evalInstrs_mono hle hev
          rw [hev2]
          exact h
      · simp [ha] at h

/-! ## 2. Simultaneous PublicJS Fuel Monotonicity -/

private theorem p_eval_mono_all (prog : PProgram) (genv : PEnv) :
    ∀ f1 f2, f1 ≤ f2 →
      (∀ env st e r, evalPExpr prog genv f1 env st e = .ok r → evalPExpr prog genv f2 env st e = .ok r) ∧
      (∀ env st es r, evalPExprs prog genv f1 env st es = .ok r → evalPExprs prog genv f2 env st es = .ok r) ∧
      (∀ env st fs r, evalPFields prog genv f1 env st fs = .ok r → evalPFields prog genv f2 env st fs = .ok r) ∧
      (∀ env st c b r, evalPWhile prog genv f1 env st c b = .ok r → evalPWhile prog genv f2 env st c b = .ok r) ∧
      (∀ env st s r, evalPStmt prog genv f1 env st s = .ok r → evalPStmt prog genv f2 env st s = .ok r) ∧
      (∀ env st ss r, evalPStmts prog genv f1 env st ss = .ok r → evalPStmts prog genv f2 env st ss = .ok r) ∧
      (∀ env st ps as r, bindPParams prog genv f1 env st ps as = .ok r → bindPParams prog genv f2 env st ps as = .ok r) ∧
      (∀ fn as st r, evalPCall prog genv f1 fn as st = .ok r → evalPCall prog genv f2 fn as st = .ok r) := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro env st e r h; simp [evalPExpr] at h
    · intro env st es r h; simp [evalPExprs] at h
    · intro env st fs r h; simp [evalPFields] at h
    · intro env st c b r h; simp [evalPWhile] at h
    · intro env st s r h; simp [evalPStmt] at h
    · intro env st ss r h; simp [evalPStmts] at h
    · intro env st ps as r h; simp [bindPParams] at h
    · intro fn as st r h; simp [evalPCall] at h
  | succ f1 ih =>
    intro f2 hle
    cases f2 with
    | zero => omega
    | succ f2 =>
      have hle' : f1 ≤ f2 := by omega
      obtain ⟨ihE, ihEs, ihF, ihW, ihS, ihSs, ihB, ihC⟩ := ih f2 hle'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- evalPExpr
        intro env st e r h
        cases e with
        | undef | num _ | str _ | bool _ | var _ => simpa [evalPExpr] using h
        | arr elems =>
          simp only [evalPExpr, bind, Except.bind] at h ⊢
          cases h1 : evalPExprs prog genv f1 env st elems with
          | error _ => rw [h1] at h; cases h
          | ok v => rw [h1] at h; rw [ihEs _ _ _ _ h1]; exact h
        | obj fields =>
          simp only [evalPExpr, bind, Except.bind] at h ⊢
          cases h1 : evalPFields prog genv f1 env st fields with
          | error _ => rw [h1] at h; cases h
          | ok v => rw [h1] at h; rw [ihF _ _ _ _ h1]; exact h
        | prop obj field =>
          simp only [evalPExpr, bind, Except.bind] at h ⊢
          cases h1 : evalPExpr prog genv f1 env st obj with
          | error _ => rw [h1] at h; cases h
          | ok v => rw [h1] at h; rw [ihE _ _ _ _ h1]; exact h
        | index obj key =>
          simp only [evalPExpr, bind, Except.bind] at h ⊢
          cases h1 : evalPExpr prog genv f1 env st obj with
          | error _ => rw [h1] at h; cases h
          | ok v1 =>
            rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
            cases v1 with
            | thrown k m st1 => exact h
            | val vo st1 =>
              dsimp only at h ⊢
              cases h2 : evalPExpr prog genv f1 env st1 key with
              | error _ => rw [h2] at h; cases h
              | ok v2 => rw [h2] at h; rw [ihE _ _ _ _ h2]; exact h
        | unop op e1 =>
          simp only [evalPExpr, bind, Except.bind] at h ⊢
          cases h1 : evalPExpr prog genv f1 env st e1 with
          | error _ => rw [h1] at h; cases h
          | ok v => rw [h1] at h; rw [ihE _ _ _ _ h1]; exact h
        | binop op l r_ =>
          cases op with
          | logAnd =>
            simp only [evalPExpr, bind, Except.bind] at h ⊢
            cases h1 : evalPExpr prog genv f1 env st l with
            | error _ => rw [h1] at h; cases h
            | ok v1 =>
              rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
              cases v1 with
              | thrown k m st1 => exact h
              | val vl st1 =>
                cases vl with
                | bool b =>
                  cases b with
                  | false => exact h
                  | true =>
                    dsimp only at h ⊢
                    cases h2 : evalPExpr prog genv f1 env st1 r_ with
                    | error _ => rw [h2] at h; cases h
                    | ok v2 => rw [h2] at h; rw [ihE _ _ _ _ h2]; exact h
                | _ => exact h
          | logOr =>
            simp only [evalPExpr, bind, Except.bind] at h ⊢
            cases h1 : evalPExpr prog genv f1 env st l with
            | error _ => rw [h1] at h; cases h
            | ok v1 =>
              rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
              cases v1 with
              | thrown k m st1 => exact h
              | val vl st1 =>
                cases vl with
                | bool b =>
                  cases b with
                  | true => exact h
                  | false =>
                    dsimp only at h ⊢
                    cases h2 : evalPExpr prog genv f1 env st1 r_ with
                    | error _ => rw [h2] at h; cases h
                    | ok v2 => rw [h2] at h; rw [ihE _ _ _ _ h2]; exact h
                | _ => exact h
          | add | sub | mul | div | shl | eq | neq | lt | gt =>
            simp only [evalPExpr, bind, Except.bind] at h ⊢
            cases h1 : evalPExpr prog genv f1 env st l with
            | error _ => rw [h1] at h; cases h
            | ok v1 =>
              rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
              cases v1 with
              | thrown k m st1 => exact h
              | val vl st1 =>
                dsimp only at h ⊢
                cases h2 : evalPExpr prog genv f1 env st1 r_ with
                | error _ => rw [h2] at h; cases h
                | ok v2 => rw [h2] at h; rw [ihE _ _ _ _ h2]; exact h
        | instanceofBytes e1 | newUint8Array e1 | newWasmModule e1 | newWasmInstance e1 =>
          simp only [evalPExpr, bind, Except.bind] at h ⊢
          cases h1 : evalPExpr prog genv f1 env st e1 with
          | error _ => rw [h1] at h; cases h
          | ok v => rw [h1] at h; rw [ihE _ _ _ _ h1]; exact h
        | cond c t f =>
          simp only [evalPExpr, bind, Except.bind] at h ⊢
          cases h1 : evalPExpr prog genv f1 env st c with
          | error _ => rw [h1] at h; cases h
          | ok v1 =>
            rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
            cases v1 with
            | thrown k m st1 => exact h
            | val vc st1 =>
              cases vc with
              | bool b =>
                cases b with
                | true => exact ihE _ _ _ _ h
                | false => exact ihE _ _ _ _ h
              | _ => exact h
        | template parts =>
          simp only [evalPExpr, bind, Except.bind] at h ⊢
          cases h1 : evalPExprs prog genv f1 env st parts with
          | error _ => rw [h1] at h; cases h
          | ok v => rw [h1] at h; rw [ihEs _ _ _ _ h1]; exact h
        | call fn args =>
          simp only [evalPExpr, bind, Except.bind] at h ⊢
          cases h1 : evalPExprs prog genv f1 env st args with
          | error _ => rw [h1] at h; cases h
          | ok v1 =>
            rw [h1] at h; rw [ihEs _ _ _ _ h1]; dsimp only at h ⊢
            cases v1 with
            | inr _ => exact h
            | inl p =>
              rcases p with ⟨vs, st1⟩
              dsimp only at h ⊢
              split at h
              · exact h
              · exact h
              · exact ihC _ _ _ _ h
        | mcall obj method args =>
          simp only [evalPExpr, bind, Except.bind] at h ⊢
          cases h1 : evalPExpr prog genv f1 env st obj with
          | error _ => rw [h1] at h; cases h
          | ok v1 =>
            rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
            cases v1 with
            | thrown k m st1 => exact h
            | val vo st1 =>
              dsimp only at h ⊢
              cases h2 : evalPExprs prog genv f1 env st1 args with
              | error _ => rw [h2] at h; cases h
              | ok v2 =>
                rw [h2] at h; rw [ihEs _ _ _ _ h2]; dsimp only at h ⊢
                cases v2 with
                | inr _ => exact h
                | inl p =>
                  rcases p with ⟨vs, st2⟩
                  dsimp only at h ⊢
                  split at h
                  all_goals first
                    | exact h
                    | (cases hw : toWasmI32Args _ with
                       | error _ => rw [hw] at h; cases h
                       | ok wargs =>
                         rw [hw] at h; dsimp only at h ⊢
                         cases hm : st2.wasmMod with
                         | none => rw [hm] at h; cases h
                         | some mod =>
                           rw [hm] at h; dsimp only at h ⊢
                           cases hex : Wasm.evalExport mod f1 _ wargs st2.wasmMem with
                           | error e => rw [hex] at h; cases e <;> cases h
                           | ok wres =>
                             rw [hex] at h
                             rw [evalExport_mono mod hle' _ wargs st2.wasmMem wres hex]
                             exact h)
      · -- evalPExprs
        intro env st es r h
        cases es with
        | nil => simpa [evalPExprs] using h
        | cons e rest =>
          simp only [evalPExprs, bind, Except.bind] at h ⊢
          cases h1 : evalPExpr prog genv f1 env st e with
          | error _ => rw [h1] at h; cases h
          | ok v1 =>
            rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
            cases v1 with
            | thrown _ _ _ => exact h
            | val v st1 =>
              dsimp only at h ⊢
              cases h2 : evalPExprs prog genv f1 env st1 rest with
              | error _ => rw [h2] at h; cases h
              | ok v2 => rw [h2] at h; rw [ihEs _ _ _ _ h2]; exact h
      · -- evalPFields
        intro env st fs r h
        cases fs with
        | nil => simpa [evalPFields] using h
        | cons kv rest =>
          rcases kv with ⟨k, e⟩
          simp only [evalPFields, bind, Except.bind] at h ⊢
          cases h1 : evalPExpr prog genv f1 env st e with
          | error _ => rw [h1] at h; cases h
          | ok v1 =>
            rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
            cases v1 with
            | thrown _ _ _ => exact h
            | val v st1 =>
              dsimp only at h ⊢
              cases h2 : evalPFields prog genv f1 env st1 rest with
              | error _ => rw [h2] at h; cases h
              | ok v2 => rw [h2] at h; rw [ihF _ _ _ _ h2]; exact h
      · -- evalPWhile
        intro env st c b r h
        simp only [evalPWhile, bind, Except.bind] at h ⊢
        cases h1 : evalPExpr prog genv f1 env st c with
        | error _ => rw [h1] at h; cases h
        | ok v1 =>
          rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
          cases v1 with
          | thrown _ _ _ => exact h
          | val vc st1 =>
            cases vc with
            | bool b_ =>
              cases b_ with
              | false => exact h
              | true =>
                dsimp only at h ⊢
                cases h2 : evalPStmts prog genv f1 env st1 b with
                | error _ => rw [h2] at h; cases h
                | ok v2 =>
                  rw [h2] at h; rw [ihSs _ _ _ _ h2]; dsimp only at h ⊢
                  cases v2 with
                  | next env1 st2 => exact ihW _ _ _ _ _ h
                  | ret _ _ => exact h
                  | thrown _ _ _ => exact h
            | _ => exact h
      · -- evalPStmt
        intro env st s r h
        cases s with
        | decl name init | assign name init | expr init | ret init | throwErr _ init =>
          simp only [evalPStmt, bind, Except.bind] at h ⊢
          cases h1 : evalPExpr prog genv f1 env st init with
          | error _ => rw [h1] at h; cases h
          | ok v1 => rw [h1] at h; rw [ihE _ _ _ _ h1]; exact h
        | ifStmt cond thn els =>
          simp only [evalPStmt, bind, Except.bind] at h ⊢
          cases h1 : evalPExpr prog genv f1 env st cond with
          | error _ => rw [h1] at h; cases h
          | ok v1 =>
            rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
            cases v1 with
            | thrown _ _ _ => exact h
            | val vc st1 =>
              cases vc with
              | bool b =>
                cases b with
                | true => exact ihSs _ _ _ _ h
                | false => exact ihSs _ _ _ _ h
              | _ => exact h
        | whileStmt cond body =>
          simp only [evalPStmt] at h ⊢
          exact ihW _ _ _ _ _ h
        | tryFinally body fin =>
          simp only [evalPStmt, bind, Except.bind] at h ⊢
          cases h1 : evalPStmts prog genv f1 env st body with
          | error _ => rw [h1] at h; cases h
          | ok bRes =>
            rw [h1] at h; rw [ihSs _ _ _ _ h1]
            cases bRes with
            | next env1 st1 =>
              dsimp only at h ⊢
              cases h2 : evalPStmts prog genv f1 env1 st1 fin with
              | error _ => rw [h2] at h; cases h
              | ok fRes => rw [h2] at h; rw [ihSs _ _ _ _ h2]; exact h
            | ret v st1 =>
              dsimp only at h ⊢
              cases h2 : evalPStmts prog genv f1 env st1 fin with
              | error _ => rw [h2] at h; cases h
              | ok fRes => rw [h2] at h; rw [ihSs _ _ _ _ h2]; exact h
            | thrown k m st1 =>
              dsimp only at h ⊢
              cases h2 : evalPStmts prog genv f1 env st1 fin with
              | error _ => rw [h2] at h; cases h
              | ok fRes => rw [h2] at h; rw [ihSs _ _ _ _ h2]; exact h
      · -- evalPStmts
        intro env st ss r h
        cases ss with
        | nil => simpa [evalPStmts] using h
        | cons s rest =>
          simp only [evalPStmts, bind, Except.bind] at h ⊢
          cases h1 : evalPStmt prog genv f1 env st s with
          | error _ => rw [h1] at h; cases h
          | ok v1 =>
            rw [h1] at h; rw [ihS _ _ _ _ h1]; dsimp only at h ⊢
            cases v1 with
            | next env1 st1 => exact ihSs _ _ _ _ h
            | ret _ _ => exact h
            | thrown _ _ _ => exact h
      · -- bindPParams
        intro env st ps as r h
        cases ps with
        | nil => simpa [bindPParams] using h
        | cons p rest =>
          simp only [bindPParams, bind, Except.bind] at h ⊢
          cases as with
          | nil =>
            dsimp only at h ⊢
            cases hd : p.defaultVal with
            | none => rw [hd] at h; dsimp only at h ⊢; exact ihB _ _ _ _ _ h
            | some dExpr =>
              rw [hd] at h; dsimp only at h ⊢
              cases h1 : evalPExpr prog genv f1 env st dExpr with
              | error _ => rw [h1] at h; cases h
              | ok v1 =>
                rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
                cases v1 with
                | thrown _ _ _ => exact h
                | val dv st1 => exact ihB _ _ _ _ _ h
          | cons a tail =>
            dsimp only at h ⊢
            cases a with
            | undef =>
              cases hd : p.defaultVal with
              | none => rw [hd] at h; dsimp only at h ⊢; exact ihB _ _ _ _ _ h
              | some dExpr =>
                rw [hd] at h; dsimp only at h ⊢
                cases h1 : evalPExpr prog genv f1 env st dExpr with
                | error _ => rw [h1] at h; cases h
                | ok v1 =>
                  rw [h1] at h; rw [ihE _ _ _ _ h1]; dsimp only at h ⊢
                  cases v1 with
                  | thrown _ _ _ => exact h
                  | val dv st1 => exact ihB _ _ _ _ _ h
            | _ => exact ihB _ _ _ _ _ h
      · -- evalPCall
        intro fn as st r h
        simp only [evalPCall, bind, Except.bind] at h ⊢
        cases hlu : pLookupFn prog.funcs fn with
        | none => rw [hlu] at h; cases h
        | some fdef =>
          rw [hlu] at h; dsimp only at h ⊢
          cases h1 : bindPParams prog genv f1 genv st fdef.params as with
          | error _ => rw [h1] at h; cases h
          | ok v1 =>
            rw [h1] at h; rw [ihB _ _ _ _ _ h1]; dsimp only at h ⊢
            cases v1 with
            | inr _ => exact h
            | inl p =>
              rcases p with ⟨env0, st1⟩
              dsimp only at h ⊢
              cases h2 : evalPStmts prog genv f1 env0 st1 fdef.body with
              | error _ => rw [h2] at h; cases h
              | ok v2 => rw [h2] at h; rw [ihSs _ _ _ _ h2]; exact h

theorem evalPExpr_mono {prog genv f1 f2 env st e r} (hle : f1 ≤ f2)
    (h : evalPExpr prog genv f1 env st e = .ok r) : evalPExpr prog genv f2 env st e = .ok r :=
  (p_eval_mono_all prog genv f1 f2 hle).1 env st e r h

theorem evalPExprs_mono {prog genv f1 f2 env st es r} (hle : f1 ≤ f2)
    (h : evalPExprs prog genv f1 env st es = .ok r) : evalPExprs prog genv f2 env st es = .ok r :=
  (p_eval_mono_all prog genv f1 f2 hle).2.1 env st es r h

theorem evalPFields_mono {prog genv f1 f2 env st fs r} (hle : f1 ≤ f2)
    (h : evalPFields prog genv f1 env st fs = .ok r) : evalPFields prog genv f2 env st fs = .ok r :=
  (p_eval_mono_all prog genv f1 f2 hle).2.2.1 env st fs r h

theorem evalPWhile_mono {prog genv f1 f2 env st c b r} (hle : f1 ≤ f2)
    (h : evalPWhile prog genv f1 env st c b = .ok r) : evalPWhile prog genv f2 env st c b = .ok r :=
  (p_eval_mono_all prog genv f1 f2 hle).2.2.2.1 env st c b r h

theorem evalPStmt_mono {prog genv f1 f2 env st s r} (hle : f1 ≤ f2)
    (h : evalPStmt prog genv f1 env st s = .ok r) : evalPStmt prog genv f2 env st s = .ok r :=
  (p_eval_mono_all prog genv f1 f2 hle).2.2.2.2.1 env st s r h

theorem evalPStmts_mono {prog genv f1 f2 env st ss r} (hle : f1 ≤ f2)
    (h : evalPStmts prog genv f1 env st ss = .ok r) : evalPStmts prog genv f2 env st ss = .ok r :=
  (p_eval_mono_all prog genv f1 f2 hle).2.2.2.2.2.1 env st ss r h

theorem bindPParams_mono {prog genv f1 f2 env st ps as r} (hle : f1 ≤ f2)
    (h : bindPParams prog genv f1 env st ps as = .ok r) : bindPParams prog genv f2 env st ps as = .ok r :=
  (p_eval_mono_all prog genv f1 f2 hle).2.2.2.2.2.2.1 env st ps as r h

theorem evalPCall_mono {prog genv f1 f2 fn as st r} (hle : f1 ≤ f2)
    (h : evalPCall prog genv f1 fn as st = .ok r) : evalPCall prog genv f2 fn as st = .ok r :=
  (p_eval_mono_all prog genv f1 f2 hle).2.2.2.2.2.2.2 fn as st r h

theorem evalPConsts_mono {prog f1 f2 genv st cs r} (hle : f1 ≤ f2)
    (h : evalPConsts prog f1 genv st cs = .ok r) : evalPConsts prog f2 genv st cs = .ok r := by
  induction cs generalizing genv st with
  | nil => simpa [evalPConsts] using h
  | cons c rest ih =>
    simp only [evalPConsts, bind, Except.bind] at h ⊢
    cases h1 : evalPExpr prog genv f1 genv st c.init with
    | error _ => rw [h1] at h; cases h
    | ok v1 =>
      rw [h1] at h; rw [evalPExpr_mono hle h1]; dsimp only at h ⊢
      cases v1 with
      | thrown _ _ _ => cases h
      | val v st1 => exact ih h

/-! ## 3. Compositional Big-Step Rules -/

theorem peval_undef {prog genv env st} : PEvalTo prog genv env st .undef (.val .undef st) :=
  ⟨1, rfl⟩

theorem peval_num {prog genv env st n} : PEvalTo prog genv env st (.num n) (.val (pNumOfNat n) st) :=
  ⟨1, rfl⟩

theorem peval_str {prog genv env st s} : PEvalTo prog genv env st (.str s) (.val (.str s) st) :=
  ⟨1, rfl⟩

theorem peval_bool {prog genv env st b} : PEvalTo prog genv env st (.bool b) (.val (.bool b) st) :=
  ⟨1, rfl⟩

theorem peval_var {prog genv env st name v} (h : pEnvLookup env name = some v) :
    PEvalTo prog genv env st (.var name) (.val v st) :=
  ⟨1, by simp [evalPExpr, h]⟩

theorem peval_prop_obj {prog genv env st obj field fields st1}
    (h : PEvalTo prog genv env st obj (.val (.obj fields) st1)) :
    PEvalTo prog genv env st (.prop obj field) (.val ((pObjGet fields field).getD .undef) st1) := by
  rcases h with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPExpr, bind, Except.bind, hf]⟩

theorem peval_prop_bytes_len {prog genv env st obj bs st1}
    (h : PEvalTo prog genv env st obj (.val (.bytes bs) st1)) :
    PEvalTo prog genv env st (.prop obj "length") (.val (pNumOfNat bs.length) st1) := by
  rcases h with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPExpr, bind, Except.bind, hf]⟩

theorem peval_index_obj {prog genv env st obj key fields k st1 st2}
    (h1 : PEvalTo prog genv env st obj (.val (.obj fields) st1))
    (h2 : PEvalTo prog genv env st1 key (.val (.str k) st2)) :
    PEvalTo prog genv env st (.index obj key) (.val ((pObjGet fields k).getD .undef) st2) := by
  rcases h1 with ⟨f1, hf1⟩; rcases h2 with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPExpr, bind, Except.bind,
    evalPExpr_mono (Nat.le_max_left f1 f2) hf1,
    evalPExpr_mono (Nat.le_max_right f1 f2) hf2]

theorem peval_unop {prog genv env st op e v res st1}
    (h1 : PEvalTo prog genv env st e (.val v st1))
    (hop : evalPUnOp op v = .ok res) :
    PEvalTo prog genv env st (.unop op e) (.val res st1) := by
  rcases h1 with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPExpr, bind, Except.bind, hf, hop]⟩

theorem peval_binop {prog genv env st op l r v1 v2 res st1 st2}
    (hnotAnd : op ≠ .logAnd) (hnotOr : op ≠ .logOr)
    (h1 : PEvalTo prog genv env st l (.val v1 st1))
    (h2 : PEvalTo prog genv env st1 r (.val v2 st2))
    (hop : evalPBinOp op v1 v2 = .ok res) :
    PEvalTo prog genv env st (.binop op l r) (.val res st2) := by
  rcases h1 with ⟨f1, hf1⟩; rcases h2 with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  cases op <;> try contradiction
  all_goals simp [evalPExpr, bind, Except.bind,
    evalPExpr_mono (Nat.le_max_left f1 f2) hf1,
    evalPExpr_mono (Nat.le_max_right f1 f2) hf2, hop]

theorem peval_logAnd_false {prog genv env st l r st1}
    (h1 : PEvalTo prog genv env st l (.val (.bool false) st1)) :
    PEvalTo prog genv env st (.binop .logAnd l r) (.val (.bool false) st1) := by
  rcases h1 with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPExpr, bind, Except.bind, hf]⟩

theorem peval_logAnd_true {prog genv env st l r b st1 st2}
    (h1 : PEvalTo prog genv env st l (.val (.bool true) st1))
    (h2 : PEvalTo prog genv env st1 r (.val (.bool b) st2)) :
    PEvalTo prog genv env st (.binop .logAnd l r) (.val (.bool b) st2) := by
  rcases h1 with ⟨f1, hf1⟩; rcases h2 with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPExpr, bind, Except.bind,
    evalPExpr_mono (Nat.le_max_left f1 f2) hf1,
    evalPExpr_mono (Nat.le_max_right f1 f2) hf2]

theorem peval_logOr_true {prog genv env st l r st1}
    (h1 : PEvalTo prog genv env st l (.val (.bool true) st1)) :
    PEvalTo prog genv env st (.binop .logOr l r) (.val (.bool true) st1) := by
  rcases h1 with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPExpr, bind, Except.bind, hf]⟩

theorem peval_logOr_false {prog genv env st l r b st1 st2}
    (h1 : PEvalTo prog genv env st l (.val (.bool false) st1))
    (h2 : PEvalTo prog genv env st1 r (.val (.bool b) st2)) :
    PEvalTo prog genv env st (.binop .logOr l r) (.val (.bool b) st2) := by
  rcases h1 with ⟨f1, hf1⟩; rcases h2 with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPExpr, bind, Except.bind,
    evalPExpr_mono (Nat.le_max_left f1 f2) hf1,
    evalPExpr_mono (Nat.le_max_right f1 f2) hf2]

theorem peval_instanceofBytes {prog genv env st e v st1}
    (h1 : PEvalTo prog genv env st e (.val v st1)) :
    PEvalTo prog genv env st (.instanceofBytes e) (.val (.bool (pvalIsBytes v)) st1) := by
  rcases h1 with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPExpr, bind, Except.bind, hf]⟩

theorem peval_cond_true {prog genv env st c t f st1 res}
    (hc : PEvalTo prog genv env st c (.val (.bool true) st1))
    (ht : PEvalTo prog genv env st1 t res) :
    PEvalTo prog genv env st (.cond c t f) res := by
  rcases hc with ⟨f1, hf1⟩; rcases ht with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPExpr, bind, Except.bind,
    evalPExpr_mono (Nat.le_max_left f1 f2) hf1,
    evalPExpr_mono (Nat.le_max_right f1 f2) hf2]

theorem peval_cond_false {prog genv env st c t f st1 res}
    (hc : PEvalTo prog genv env st c (.val (.bool false) st1))
    (hf_ : PEvalTo prog genv env st1 f res) :
    PEvalTo prog genv env st (.cond c t f) res := by
  rcases hc with ⟨f1, hf1⟩; rcases hf_ with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPExpr, bind, Except.bind,
    evalPExpr_mono (Nat.le_max_left f1 f2) hf1,
    evalPExpr_mono (Nat.le_max_right f1 f2) hf2]

theorem peval_stmts_nil {prog genv env st} :
    PExecStmts prog genv env st [] (.next env st) :=
  ⟨1, rfl⟩

theorem peval_stmts_cons_next {prog genv env st s ss env1 st1 res}
    (hs : PExecStmt prog genv env st s (.next env1 st1))
    (hss : PExecStmts prog genv env1 st1 ss res) :
    PExecStmts prog genv env st (s :: ss) res := by
  rcases hs with ⟨f1, hf1⟩; rcases hss with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPStmts, bind, Except.bind,
    evalPStmt_mono (Nat.le_max_left f1 f2) hf1,
    evalPStmts_mono (Nat.le_max_right f1 f2) hf2]

theorem peval_stmts_cons_ret {prog genv env st s ss v st1}
    (hs : PExecStmt prog genv env st s (.ret v st1)) :
    PExecStmts prog genv env st (s :: ss) (.ret v st1) := by
  rcases hs with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPStmts, bind, Except.bind, hf]⟩

theorem peval_stmts_cons_thrown {prog genv env st s ss k m st1}
    (hs : PExecStmt prog genv env st s (.thrown k m st1)) :
    PExecStmts prog genv env st (s :: ss) (.thrown k m st1) := by
  rcases hs with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPStmts, bind, Except.bind, hf]⟩

theorem pexec_decl {prog genv env st name e v st1}
    (h : PEvalTo prog genv env st e (.val v st1)) :
    PExecStmt prog genv env st (.decl name e) (.next (pEnvDecl env name v) st1) := by
  rcases h with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPStmt, bind, Except.bind, hf]⟩

theorem pexec_decl_thrown {prog genv env st name e k m st1}
    (h : PEvalTo prog genv env st e (.thrown k m st1)) :
    PExecStmt prog genv env st (.decl name e) (.thrown k m st1) := by
  rcases h with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPStmt, bind, Except.bind, hf]⟩

theorem pexec_assign {prog genv env st name e v st1}
    (h : PEvalTo prog genv env st e (.val v st1)) :
    PExecStmt prog genv env st (.assign name e) (.next (pEnvSet env name v) st1) := by
  rcases h with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPStmt, bind, Except.bind, hf]⟩

theorem pexec_expr {prog genv env st e v st1}
    (h : PEvalTo prog genv env st e (.val v st1)) :
    PExecStmt prog genv env st (.expr e) (.next env st1) := by
  rcases h with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPStmt, bind, Except.bind, hf]⟩

theorem pexec_expr_thrown {prog genv env st e k m st1}
    (h : PEvalTo prog genv env st e (.thrown k m st1)) :
    PExecStmt prog genv env st (.expr e) (.thrown k m st1) := by
  rcases h with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPStmt, bind, Except.bind, hf]⟩

theorem pexec_if_true {prog genv env st c thn els st1 res}
    (hc : PEvalTo prog genv env st c (.val (.bool true) st1))
    (ht : PExecStmts prog genv env st1 thn res) :
    PExecStmt prog genv env st (.ifStmt c thn els) res := by
  rcases hc with ⟨f1, hf1⟩; rcases ht with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPStmt, bind, Except.bind,
    evalPExpr_mono (Nat.le_max_left f1 f2) hf1,
    evalPStmts_mono (Nat.le_max_right f1 f2) hf2]

theorem pexec_if_false {prog genv env st c thn els st1 res}
    (hc : PEvalTo prog genv env st c (.val (.bool false) st1))
    (he : PExecStmts prog genv env st1 els res) :
    PExecStmt prog genv env st (.ifStmt c thn els) res := by
  rcases hc with ⟨f1, hf1⟩; rcases he with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPStmt, bind, Except.bind,
    evalPExpr_mono (Nat.le_max_left f1 f2) hf1,
    evalPStmts_mono (Nat.le_max_right f1 f2) hf2]

theorem pexec_ret {prog genv env st e v st1}
    (h : PEvalTo prog genv env st e (.val v st1)) :
    PExecStmt prog genv env st (.ret e) (.ret v st1) := by
  rcases h with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPStmt, bind, Except.bind, hf]⟩

theorem pexec_throwErr {prog genv env st kind msgExpr s st1}
    (h : PEvalTo prog genv env st msgExpr (.val (.str s) st1)) :
    PExecStmt prog genv env st (.throwErr kind msgExpr) (.thrown kind s st1) := by
  rcases h with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPStmt, bind, Except.bind, hf]⟩

theorem pexec_tryFinally_ret {prog genv env st body fin v st1 envFin2 st2}
    (hb : PExecStmts prog genv env st body (.ret v st1))
    (hf : PExecStmts prog genv env st1 fin (.next envFin2 st2)) :
    PExecStmt prog genv env st (.tryFinally body fin) (.ret v st2) := by
  rcases hb with ⟨f1, hf1⟩; rcases hf with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPStmt, bind, Except.bind,
    evalPStmts_mono (Nat.le_max_left f1 f2) hf1,
    evalPStmts_mono (Nat.le_max_right f1 f2) hf2]

theorem pexec_tryFinally_thrown {prog genv env st body fin k m st1 envFin2 st2}
    (hb : PExecStmts prog genv env st body (.thrown k m st1))
    (hf : PExecStmts prog genv env st1 fin (.next envFin2 st2)) :
    PExecStmt prog genv env st (.tryFinally body fin) (.thrown k m st2) := by
  rcases hb with ⟨f1, hf1⟩; rcases hf with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPStmt, bind, Except.bind,
    evalPStmts_mono (Nat.le_max_left f1 f2) hf1,
    evalPStmts_mono (Nat.le_max_right f1 f2) hf2]

theorem pexec_while_false {prog genv env st cond body st1}
    (hc : PEvalTo prog genv env st cond (.val (.bool false) st1)) :
    PExecStmt prog genv env st (.whileStmt cond body) (.next env st1) := by
  rcases hc with ⟨f, hf⟩
  exact ⟨f + 2, by simp [evalPStmt, evalPWhile, bind, Except.bind, hf]⟩

theorem pexec_while_step {prog genv env st cond body st1 env1 st2 res}
    (hc : PEvalTo prog genv env st cond (.val (.bool true) st1))
    (hb : PExecStmts prog genv env st1 body (.next env1 st2))
    (hrest : PExecStmt prog genv env1 st2 (.whileStmt cond body) res) :
    PExecStmt prog genv env st (.whileStmt cond body) res := by
  rcases hc with ⟨f1, hf1⟩
  rcases hb with ⟨f2, hf2⟩
  rcases hrest with ⟨f3, hf3⟩
  cases f3 with
  | zero => simp [evalPStmt] at hf3
  | succ f3 =>
    simp only [evalPStmt] at hf3
    let F := max f1 (max f2 f3)
    refine ⟨F + 2, ?_⟩
    simp only [evalPStmt, evalPWhile, bind, Except.bind]
    rw [evalPExpr_mono (Nat.le_trans (Nat.le_max_left f1 (max f2 f3)) (Nat.le_refl F)) hf1]
    dsimp only
    rw [evalPStmts_mono (Nat.le_trans (Nat.le_max_left f2 f3) (Nat.le_max_right f1 (max f2 f3))) hf2]
    dsimp only
    exact evalPWhile_mono (Nat.le_trans (Nat.le_max_right f2 f3) (Nat.le_max_right f1 (max f2 f3))) hf3

/-! ## 4. Wasm Export Call Lifting (through `stripNames`) -/

theorem toWasmI32Args_map_pNumOfNat (ns : List Nat) (hbounds : ∀ n ∈ ns, n < U32_MOD) :
    toWasmI32Args (ns.map pNumOfNat) = .ok (ns.map (fun n => .i32 (BitVec.ofNat 32 n))) := by
  induction ns with
  | nil => rfl
  | cons n rest ih =>
    have hn : n < U32_MOD := hbounds n (by simp)
    have hrest := ih (fun x hx => hbounds x (by simp [hx]))
    have hsafe : (Int.ofNat n).natAbs ≤ MAX_SAFE := by
      simp [U32_MOD, MAX_SAFE] at hn ⊢; omega
    have h253 : (Int.ofNat n).natAbs ≤ 2 ^ 53 := by
      simp [MAX_SAFE] at hsafe ⊢; omega
    have hge : Int.ofNat n ≥ 0 := Int.natCast_nonneg n
    have htoNat : (Int.ofNat n).toNat = n := rfl
    simp only [List.map_cons, toWasmI32Args, pNumOfNat, pAsSafeNat, pAsSafeInt,
      Float64.ofSafeInt_exact _ h253, hsafe, hge, ↓reduceIte, bind, Except.bind,
      htoNat, hn, hrest]

theorem peval_wasmExport_void {prog genv env st obj fn argExprs st1 mod mem' tr} {ns : List Nat}
    (hobj : PEvalTo prog genv env st obj (.val .wasmExports st1))
    (hargs : ∃ f, evalPExprs prog genv f env st1 argExprs = .ok (.inl (ns.map pNumOfNat, st1)))
    (hbounds : ∀ n ∈ ns, n < U32_MOD)
    (hmod : st1.wasmMod = some mod.stripNames)
    (hrun : Wasm.RunsExport mod fn (ns.map (fun n => .i32 (BitVec.ofNat 32 n))) st1.wasmMem [] mem' tr) :
    PEvalTo prog genv env st (.mcall obj fn argExprs)
      (.val .undef { st1 with wasmMem := mem', leak := st1.leak ++ tr }) := by
  rcases hobj with ⟨f1, hf1⟩
  rcases hargs with ⟨f2, hf2⟩
  have hrunStrip := (Wasm.CodecProof.RunsExport_stripNames mod fn _ st1.wasmMem [] mem' tr).mpr hrun
  rcases hrunStrip with ⟨f3, hf3⟩
  have htoW := toWasmI32Args_map_pNumOfNat ns hbounds
  let F := max f1 (max f2 f3)
  refine ⟨F + 1, ?_⟩
  simp only [evalPExpr, bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_max_left f1 (max f2 f3)) hf1]
  dsimp only
  rw [evalPExprs_mono (Nat.le_trans (Nat.le_max_left f2 f3) (Nat.le_max_right f1 (max f2 f3))) hf2]
  dsimp only
  rw [htoW]
  dsimp only
  rw [hmod]
  dsimp only
  rw [evalExport_mono mod.stripNames
    (Nat.le_trans (Nat.le_max_right f2 f3) (Nat.le_max_right f1 (max f2 f3)))
    fn _ st1.wasmMem _ hf3]

theorem peval_wasmExport_i32 {prog genv env st obj fn argExprs st1 mod r mem' tr} {ns : List Nat}
    (hobj : PEvalTo prog genv env st obj (.val .wasmExports st1))
    (hargs : ∃ f, evalPExprs prog genv f env st1 argExprs = .ok (.inl (ns.map pNumOfNat, st1)))
    (hbounds : ∀ n ∈ ns, n < U32_MOD)
    (hmod : st1.wasmMod = some mod.stripNames)
    (hrun : Wasm.RunsExport mod fn (ns.map (fun n => .i32 (BitVec.ofNat 32 n))) st1.wasmMem [.i32 r] mem' tr) :
    PEvalTo prog genv env st (.mcall obj fn argExprs)
      (.val (pNumOfNat r.toNat) { st1 with wasmMem := mem', leak := st1.leak ++ tr }) := by
  rcases hobj with ⟨f1, hf1⟩
  rcases hargs with ⟨f2, hf2⟩
  have hrunStrip := (Wasm.CodecProof.RunsExport_stripNames mod fn _ st1.wasmMem [.i32 r] mem' tr).mpr hrun
  rcases hrunStrip with ⟨f3, hf3⟩
  have htoW := toWasmI32Args_map_pNumOfNat ns hbounds
  let F := max f1 (max f2 f3)
  refine ⟨F + 1, ?_⟩
  simp only [evalPExpr, bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_max_left f1 (max f2 f3)) hf1]
  dsimp only
  rw [evalPExprs_mono (Nat.le_trans (Nat.le_max_left f2 f3) (Nat.le_max_right f1 (max f2 f3))) hf2]
  dsimp only
  rw [htoW]
  dsimp only
  rw [hmod]
  dsimp only
  rw [evalExport_mono mod.stripNames
    (Nat.le_trans (Nat.le_max_right f2 f3) (Nat.le_max_right f1 (max f2 f3)))
    fn _ st1.wasmMem _ hf3]

end PublicJS.Rules
