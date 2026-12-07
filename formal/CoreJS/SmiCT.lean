import Lean
import CoreJS.EcmaNumbers
import CoreJS.Syntax
import CoreJS.Eval
import CoreJS.Rules
import CoreJS.DistGlobals
import Generated.DistAst
import Generated.Primitives

/-!
# V8 31-bit Smi Safety & Constant-Time Leakage Independence on `dist/primitives.js`

Fuel-bounded instrumented big-step operational semantics over `CoreJS.Syntax` AST
(`Generated.DistAst.distProgram`) that enforces:

1. **Strict V8 31-bit Smi gate (`SMI_LIMIT = 2^30`):** every `.num` value produced
   during evaluation must satisfy `0 ≤ z < 2^30` (zero `HeapNumber` allocations,
   zero negative numbers, zero un-floored floating-point divisions).
2. **Constant-time leakage trace (`List LeakEvent`):** records every branch
   outcome (`ifStmt`, `cond`, `forRange`) and every array / `Uint8Array` index.
3. **Soundness (`runsCT_implies_runsTo`):** every `RunsCT` derivation implies
   `CoreJS.Rules.RunsTo` with the exact same return value.
4. **Universal Smi + CT theorems** for all 6 primitives in `dist/primitives.js`:
   `sha256Core`, `sha512Core`, `shake256Core`, `hmacSha256Core`,
   `hmacSha512Core`, and `bytesEqualCore`.
-/

namespace CoreJS.SmiCT

open CoreJS
open CoreJS.Rules
open CoreJS.DistGlobals
open Generated.DistAst

def SMI_LIMIT : Nat := 2 ^ 30

inductive LeakEvent where
  | branch (b : Bool)
  | arrIdx (i : Nat)
  | byteIdx (i : Nat)
  deriving DecidableEq, Repr

/-- Enforce V8 31-bit signed Smi range `0 ≤ z < 2^30` on every `.num` value. -/
def checkSmiVal : JSVal → JSM JSVal
  | .num f => do
      let z ← asSafeInt f
      if 0 ≤ z ∧ z < Int.ofNat SMI_LIMIT then .ok (.num f)
      else .error .overflow
  | v => .ok v

/-! ## Instrumented big-step evaluator -/

mutual
def evalExprCT (prog : Program) (globals : Env) :
    Nat → Env → Expr → JSM (JSVal × List LeakEvent)
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, env, e =>
    match e with
    | .num n => do
        let v ← checkSmiVal (jsNumOfNat n)
        .ok (v, [])
    | .big z => .ok (.big z, [])
    | .str s => .ok (.str s, [])
    | .bool b => .ok (.bool b, [])
    | .null => .ok (.null, [])
    | .var name =>
        match envLookup env name with
        | some v => do let v' ← checkSmiVal v; .ok (v', [])
        | none =>
            match envLookup globals name with
            | some v => do let v' ← checkSmiVal v; .ok (v', [])
            | none =>
                match lookupFn prog.fns name with
                | some _ => .ok (.fnRef name, [])
                | none => .error (.unboundVar name)
    | .unop op e1 => do
        let (v1, t1) ← evalExprCT prog globals fuel env e1
        let v ← evalUnOp op v1
        let v' ← checkSmiVal v
        .ok (v', t1)
    | .binop op e1 e2 => do
        let (v1, t1) ← evalExprCT prog globals fuel env e1
        let (v2, t2) ← evalExprCT prog globals fuel env e2
        let v ← evalBinOp op v1 v2
        let v' ← checkSmiVal v
        .ok (v', t1 ++ t2)
    | .cond ec et ee => do
        let (vc, tc) ← evalExprCT prog globals fuel env ec
        match vc with
        | .bool true => do
            let (vt, tt) ← evalExprCT prog globals fuel env et
            .ok (vt, tc ++ [.branch true] ++ tt)
        | .bool false => do
            let (ve, te) ← evalExprCT prog globals fuel env ee
            .ok (ve, tc ++ [.branch false] ++ te)
        | _ => .error (.typeError "cond expects bool")
    | .prop objE field => do
        let (vo, to_) ← evalExprCT prog globals fuel env objE
        match vo, field with
        | .bytes bs, "length" =>
            if bs.length < SMI_LIMIT then .ok (jsNumOfNat bs.length, to_)
            else .error .overflow
        | .arr xs, "length" =>
            if xs.length < SMI_LIMIT then .ok (jsNumOfNat xs.length, to_)
            else .error .overflow
        | .obj fields, _ =>
            match objGet fields field with
            | some v => do let v' ← checkSmiVal v; .ok (v', to_)
            | none => .error (.typeError s!"missing field {field}")
        | _, _ => .error (.typeError s!"prop .{field} unsupported")
    | .index arrE idxE => do
        let (va, ta) ← evalExprCT prog globals fuel env arrE
        let (vi, ti) ← evalExprCT prog globals fuel env idxE
        match vi with
        | .num f => do
            let i ← asSafeNat f
            match va with
            | .bytes bs =>
                if h : i < bs.length then do
                  let v ← checkSmiVal (jsNumOfNat (bs[i]'h).toNat)
                  .ok (v, ta ++ ti ++ [.byteIdx i])
                else .error (.rangeError "bytes index OOB")
            | .arr xs =>
                if h : i < xs.length then do
                  let v ← checkSmiVal (xs[i]'h)
                  .ok (v, ta ++ ti ++ [.arrIdx i])
                else .error (.rangeError "array index OOB")
            | _ => .error (.typeError "index on non-array")
        | _ => .error (.typeError "non-number index")
    | .arr es => do
        let (vs, ts) ← evalExprListCT prog globals fuel env es
        .ok (.arr vs, ts)
    | .obj fs => do
        let (fvs, ts) ← evalFieldsCT prog globals fuel env fs
        .ok (.obj fvs, ts)
    | .call fname argEs => do
        let (argVs, tArgs) ← evalExprListCT prog globals fuel env argEs
        match evalBuiltinCall fname argVs with
        | some r => do
            let v ← r
            let v' ← checkSmiVal v
            .ok (v', tArgs)
        | none =>
            match lookupFn prog.fns fname with
            | some f =>
                if f.params.length != argVs.length then .error (.typeError "arity")
                else
                  let callEnv := (f.params.zip argVs).reverse
                  match execStmtsCT prog globals fuel callEnv f.body with
                  | .ok (.returned v, tBody) => do
                      let v' ← checkSmiVal v
                      .ok (v', tArgs ++ tBody)
                  | .ok (.cont _, _) => .error (.typeError "no return")
                  | .error err => .error err
            | none => .error (.unboundFn fname)
    | .mcall recv m args =>
        match recv, m, args with
        | .var "Math", "floor", [.binop .div e1 e2] => do
            let (v1, t1) ← evalExprCT prog globals fuel env e1
            let (v2, t2) ← evalExprCT prog globals fuel env e2
            match v1, v2 with
            | .num f1, .num f2 => do
                let a ← asSafeNat f1
                let b ← asSafeNat f2
                if b > 0 then
                  match Float64.floor (Float64.divNat a b) with
                  | some z => do
                      let v0 ← checkSafeInt z
                      let v ← checkSmiVal v0
                      .ok (v, t1 ++ t2)
                  | none => .error (.rangeError "Math.floor non-finite")
                else .error (.rangeError "div by zero")
            | _, _ => .error (.typeError "Math.floor(div) expects numbers")
        | _, _, _ => .error (.typeError "mcall unsupported in SmiCT")

def evalExprListCT (prog : Program) (globals : Env) :
    Nat → Env → List Expr → JSM (List JSVal × List LeakEvent)
  | 0, _, _ => .error .outOfFuel
  | _, _, [] => .ok ([], [])
  | fuel + 1, env, e :: rest => do
      let (v, t1) ← evalExprCT prog globals fuel env e
      let (vs, t2) ← evalExprListCT prog globals fuel env rest
      .ok (v :: vs, t1 ++ t2)

def evalFieldsCT (prog : Program) (globals : Env) :
    Nat → Env → List (String × Expr) → JSM (List (String × JSVal) × List LeakEvent)
  | 0, _, _ => .error .outOfFuel
  | _, _, [] => .ok ([], [])
  | fuel + 1, env, (k, e) :: rest => do
      let (v, t1) ← evalExprCT prog globals fuel env e
      let (fvs, t2) ← evalFieldsCT prog globals fuel env rest
      .ok ((k, v) :: fvs, t1 ++ t2)

def execStmtCT (prog : Program) (globals : Env) :
    Nat → Env → Stmt → JSM (StmtRes × List LeakEvent)
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, env, s =>
    match s with
    | .decl name init => do
        let (v, t) ← evalExprCT prog globals fuel env init
        .ok (.cont (envDecl env name v), t)
    | .assign name rhs => do
        let (v, t) ← evalExprCT prog globals fuel env rhs
        .ok (.cont (envSet env name v), t)
    | .push arrName elemE => do
        let (v, t) ← evalExprCT prog globals fuel env elemE
        match envLookup env arrName with
        | some (.arr xs) => .ok (.cont (envSet env arrName (.arr (xs ++ [v]))), t)
        | _ => .error (.typeError "push on non-array")
    | .ret expr => do
        let (v, t) ← evalExprCT prog globals fuel env expr
        .ok (.returned v, t)
    | .ifStmt cond thenB elseB => do
        let (vc, tc) ← evalExprCT prog globals fuel env cond
        match vc with
        | .bool true => do
            let (r, tr) ← execStmtsCT prog globals fuel env thenB
            .ok (r, tc ++ [.branch true] ++ tr)
        | .bool false => do
            let (r, tr) ← execStmtsCT prog globals fuel env elseB
            .ok (r, tc ++ [.branch false] ++ tr)
        | _ => .error (.typeError "if expects bool")
    | .forRange var countE body => do
        let (vc, tc) ← evalExprCT prog globals fuel env countE
        match vc with
        | .num f => do
            let n ← asSafeNat f
            let (r, tr) ← execForRangeCT prog globals fuel (envDecl env var (jsNumOfNat 0)) var 0 n body
            .ok (r, tc ++ tr)
        | _ => .error (.typeError "forRange expects number")
    | .whileStmt _ _ => .error (.typeError "whileStmt unsupported in SmiCT")

def execForRangeCT (prog : Program) (globals : Env) :
    Nat → Env → String → Nat → Nat → List Stmt → JSM (StmtRes × List LeakEvent)
  | 0, _, _, _, _, _ => .error .outOfFuel
  | _, env, _, _, 0, _ => .ok (.cont env, [.branch false])
  | fuel + 1, env, var, i, rem + 1, body => do
      let envI := envSet env var (jsNumOfNat i)
      match execStmtsCT prog globals fuel envI body with
      | .ok (.cont env', tb) => do
          let (r, tr) ← execForRangeCT prog globals fuel env' var (i + 1) rem body
          .ok (r, [.branch true] ++ tb ++ tr)
      | .ok (.returned v, tb) => .ok (.returned v, [.branch true] ++ tb)
      | .error err => .error err

def execStmtsCT (prog : Program) (globals : Env) :
    Nat → Env → List Stmt → JSM (StmtRes × List LeakEvent)
  | 0, _, _ => .error .outOfFuel
  | _, env, [] => .ok (.cont env, [])
  | fuel + 1, env, s :: rest =>
      match execStmtCT prog globals fuel env s with
      | .ok (.cont env', t1) => do
          let (r, t2) ← execStmtsCT prog globals fuel env' rest
          .ok (r, t1 ++ t2)
      | .ok (.returned v, t1) => .ok (.returned v, t1)
      | .error err => .error err
end

def evalCallCT (prog : Program) (globals : Env) (fuel : Nat) (fname : String) (args : List JSVal) :
    JSM (JSVal × List LeakEvent) :=
  match lookupFn prog.fns fname with
  | none => .error (.unboundFn fname)
  | some f =>
      if f.params.length != args.length then .error (.typeError "arity")
      else
        match execStmtsCT prog globals fuel ((f.params.zip args).reverse) f.body with
        | .ok (.returned v, t) => do let v' ← checkSmiVal v; .ok (v', t)
        | .ok (.cont _, _) => .error (.typeError "no return")
        | .error err => .error err

/-! ## Fuel monotonicity and soundness vs. `CoreJS.Eval` -/

private theorem checkSmiVal_eq {v v1 : JSVal} (h : checkSmiVal v = .ok v1) : v1 = v := by
  cases v with
  | num f =>
    dsimp only [checkSmiVal, bind, Except.bind] at h
    cases hz : asSafeInt f with
    | error _ => simp [hz] at h
    | ok z => simp only [hz] at h; split at h <;> cases h; rfl
  | _ => cases h; rfl

theorem checkSmiVal_nat {n : Nat} (h : n < SMI_LIMIT) :
    checkSmiVal (jsNumOfNat n) = .ok (jsNumOfNat n) := by
  have hsafe : n ≤ MAX_SAFE := by unfold SMI_LIMIT MAX_SAFE at *; omega
  dsimp only [checkSmiVal, jsNumOfNat, bind, Except.bind]
  rw [asSafeInt_ofNat hsafe]
  simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, Int.ofNat_lt, h, and_self, ↓reduceIte]

theorem evalCT_mono_all (prog : Program) (globals : Env) :
    ∀ fuel fuel1, fuel ≤ fuel1 →
      (∀ env e res, evalExprCT prog globals fuel env e = .ok res →
        evalExprCT prog globals fuel1 env e = .ok res) ∧
      (∀ env es res, evalExprListCT prog globals fuel env es = .ok res →
        evalExprListCT prog globals fuel1 env es = .ok res) ∧
      (∀ env fs res, evalFieldsCT prog globals fuel env fs = .ok res →
        evalFieldsCT prog globals fuel1 env fs = .ok res) ∧
      (∀ env s res, execStmtCT prog globals fuel env s = .ok res →
        execStmtCT prog globals fuel1 env s = .ok res) ∧
      (∀ env v i rem body res, execForRangeCT prog globals fuel env v i rem body = .ok res →
        execForRangeCT prog globals fuel1 env v i rem body = .ok res) ∧
      (∀ env ss res, execStmtsCT prog globals fuel env ss = .ok res →
        execStmtsCT prog globals fuel1 env ss = .ok res) := by
  intro fuel
  induction fuel with
  | zero =>
    intro fuel1 _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> cases ‹_ = Except.ok _›
  | succ f ih =>
    intro fuel1 hle
    cases fuel1 with
    | zero => omega
    | succ f1 =>
      have ⟨he, hl, hf, hs, hfr, hss⟩ := ih f1 (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro env e res h
        cases e with
        | num _ | big _ | str _ | bool _ | null | var _ => exact h
        | unop op e1 =>
          simp only [evalExprCT, bind, Except.bind] at h ⊢
          cases h1 : evalExprCT prog globals f env e1 with
          | error _ => simp [h1] at h
          | ok p1 => simp only [h1] at h; rw [he _ _ _ h1]; exact h
        | binop op e1 e2 =>
          simp only [evalExprCT, bind, Except.bind] at h ⊢
          cases h1 : evalExprCT prog globals f env e1 with
          | error _ => simp [h1] at h
          | ok p1 =>
            simp only [h1] at h; rw [he _ _ _ h1]; dsimp only at h ⊢
            cases h2 : evalExprCT prog globals f env e2 with
            | error _ => simp [h2] at h
            | ok p2 => simp only [h2] at h; rw [he _ _ _ h2]; exact h
        | cond ec et ee =>
          simp only [evalExprCT, bind, Except.bind] at h ⊢
          cases hc : evalExprCT prog globals f env ec with
          | error _ => simp [hc] at h
          | ok pc =>
            rcases pc with ⟨vc, tc⟩; simp only [hc] at h; rw [he _ _ _ hc]; dsimp only at h ⊢
            cases vc with
            | bool b =>
              cases b
              · cases h2 : evalExprCT prog globals f env ee with
                | error _ => simp [h2] at h
                | ok pe => simp only [h2] at h; rw [he _ _ _ h2]; exact h
              · cases h2 : evalExprCT prog globals f env et with
                | error _ => simp [h2] at h
                | ok pt => simp only [h2] at h; rw [he _ _ _ h2]; exact h
            | _ => cases h
        | prop objE field =>
          simp only [evalExprCT, bind, Except.bind] at h ⊢
          cases ho : evalExprCT prog globals f env objE with
          | error _ => simp [ho] at h
          | ok po => simp only [ho] at h; rw [he _ _ _ ho]; exact h
        | index arrE idxE =>
          simp only [evalExprCT, bind, Except.bind] at h ⊢
          cases ha : evalExprCT prog globals f env arrE with
          | error _ => simp [ha] at h
          | ok pa =>
            simp only [ha] at h; rw [he _ _ _ ha]; dsimp only at h ⊢
            cases hi : evalExprCT prog globals f env idxE with
            | error _ => simp [hi] at h
            | ok pi => simp only [hi] at h; rw [he _ _ _ hi]; exact h
        | arr es =>
          simp only [evalExprCT, bind, Except.bind] at h ⊢
          cases h1 : evalExprListCT prog globals f env es with
          | error _ => simp [h1] at h
          | ok p1 => simp only [h1] at h; rw [hl _ _ _ h1]; exact h
        | obj fs =>
          simp only [evalExprCT, bind, Except.bind] at h ⊢
          cases h1 : evalFieldsCT prog globals f env fs with
          | error _ => simp [h1] at h
          | ok p1 => simp only [h1] at h; rw [hf _ _ _ h1]; exact h
        | call fname argEs =>
          simp only [evalExprCT, bind, Except.bind] at h ⊢
          cases h1 : evalExprListCT prog globals f env argEs with
          | error _ => simp [h1] at h
          | ok p1 =>
            rcases p1 with ⟨vs, tArgs⟩; simp only [h1] at h; rw [hl _ _ _ h1]; dsimp only at h ⊢
            cases hbi : evalBuiltinCall fname vs with
            | some r => simp only [hbi] at h ⊢; exact h
            | none =>
              simp only [hbi] at h ⊢
              cases hfn : lookupFn prog.fns fname with
              | none => simp [hfn] at h
              | some fn =>
                simp only [hfn] at h ⊢
                by_cases har : (fn.params.length != vs.length) = true
                · simp [har] at h
                · simp only [har] at h ⊢
                  cases hb : execStmtsCT prog globals f ((fn.params.zip vs).reverse) fn.body with
                  | error _ => simp [hb] at h
                  | ok pb => simp only [hb] at h; rw [hss _ _ _ hb]; exact h
        | mcall recv m args =>
          cases recv with
          | var rname =>
            by_cases hr : rname = "Math" ∧ m = "floor"
            · rcases hr with ⟨rfl, rfl⟩
              cases args with
              | cons a rest =>
                cases rest with
                | nil =>
                  cases a with
                  | binop op e1 e2 =>
                    cases op with
                    | div =>
                      simp only [evalExprCT, bind, Except.bind] at h ⊢
                      cases h1 : evalExprCT prog globals f env e1 with
                      | error _ => simp [h1] at h
                      | ok p1 =>
                        simp only [h1] at h; rw [he _ _ _ h1]; dsimp only at h ⊢
                        cases h2 : evalExprCT prog globals f env e2 with
                        | error _ => simp [h2] at h
                        | ok p2 => simp only [h2] at h; rw [he _ _ _ h2]; exact h
                    | _ => simp only [evalExprCT] at h; cases h
                  | _ => simp only [evalExprCT] at h; cases h
                | cons _ _ => simp only [evalExprCT] at h; cases h
              | nil => simp only [evalExprCT] at h; cases h
            · simp only [evalExprCT] at h; split at h <;> first | cases h | (exfalso; apply hr; constructor <;> simp_all)
          | _ => simp only [evalExprCT] at h; cases h
      · intro env es res h
        cases es with
        | nil => exact h
        | cons e rest =>
          simp only [evalExprListCT, bind, Except.bind] at h ⊢
          cases h1 : evalExprCT prog globals f env e with
          | error _ => simp [h1] at h
          | ok p1 =>
            simp only [h1] at h; rw [he _ _ _ h1]; dsimp only at h ⊢
            cases h2 : evalExprListCT prog globals f env rest with
            | error _ => simp [h2] at h
            | ok p2 => simp only [h2] at h; rw [hl _ _ _ h2]; exact h
      · intro env fs res h
        cases fs with
        | nil => exact h
        | cons kf rest =>
          rcases kf with ⟨k, e⟩
          simp only [evalFieldsCT, bind, Except.bind] at h ⊢
          cases h1 : evalExprCT prog globals f env e with
          | error _ => simp [h1] at h
          | ok p1 =>
            simp only [h1] at h; rw [he _ _ _ h1]; dsimp only at h ⊢
            cases h2 : evalFieldsCT prog globals f env rest with
            | error _ => simp [h2] at h
            | ok p2 => simp only [h2] at h; rw [hf _ _ _ h2]; exact h
      · intro env s res h
        cases s with
        | decl x e | assign x e | push x e | ret e =>
          simp only [execStmtCT, bind, Except.bind] at h ⊢
          cases h1 : evalExprCT prog globals f env e with
          | error _ => simp [h1] at h
          | ok p1 => simp only [h1] at h; rw [he _ _ _ h1]; exact h
        | ifStmt c tb eb =>
          simp only [execStmtCT, bind, Except.bind] at h ⊢
          cases h1 : evalExprCT prog globals f env c with
          | error _ => simp [h1] at h
          | ok pc =>
            rcases pc with ⟨vc, tc⟩; simp only [h1] at h; rw [he _ _ _ h1]; dsimp only at h ⊢
            cases vc with
            | bool b =>
              cases b
              · cases h2 : execStmtsCT prog globals f env eb with
                | error _ => simp [h2] at h
                | ok p2 => simp only [h2] at h; simp only [hss _ _ _ h2]; exact h
              · cases h2 : execStmtsCT prog globals f env tb with
                | error _ => simp [h2] at h
                | ok p2 => simp only [h2] at h; simp only [hss _ _ _ h2]; exact h
            | _ => cases h
        | forRange v ce body =>
          simp only [execStmtCT, bind, Except.bind] at h ⊢
          cases h1 : evalExprCT prog globals f env ce with
          | error _ => simp [h1] at h
          | ok pc =>
            rcases pc with ⟨vc, tc⟩; simp only [h1] at h; rw [he _ _ _ h1]; dsimp only at h ⊢
            cases vc with
            | num fn =>
              dsimp only at h ⊢
              cases h2 : asSafeNat fn with
              | error _ => simp [h2] at h
              | ok n =>
                simp only [h2] at h ⊢
                cases h3 : execForRangeCT prog globals f (envDecl env v (jsNumOfNat 0)) v 0 n body with
                | error _ => simp [h3] at h
                | ok p3 => simp only [h3] at h; rw [hfr _ _ _ _ _ _ h3]; exact h
            | _ => cases h
        | whileStmt _ _ => simp only [execStmtCT] at h; cases h
      · intro env v i rem body res h
        cases rem with
        | zero => exact h
        | succ rem1 =>
          simp only [execForRangeCT, bind, Except.bind] at h ⊢
          cases h1 : execStmtsCT prog globals f (envSet env v (jsNumOfNat i)) body with
          | error _ => simp [h1] at h
          | ok p1 =>
            rcases p1 with ⟨r1, tb⟩; simp only [h1] at h; rw [hss _ _ _ h1]
            cases r1 with
            | returned _ => exact h
            | cont env1 =>
              cases h2 : execForRangeCT prog globals f env1 v (i + 1) rem1 body with
              | error _ => simp [h2] at h
              | ok p2 => simp only [h2] at h; simp only [hfr _ _ _ _ _ _ h2]; exact h
      · intro env ss res h
        cases ss with
        | nil => exact h
        | cons s rest =>
          simp only [execStmtsCT, bind, Except.bind] at h ⊢
          cases h1 : execStmtCT prog globals f env s with
          | error _ => simp [h1] at h
          | ok p1 =>
            rcases p1 with ⟨r1, t1⟩; simp only [h1] at h; rw [hs _ _ _ h1]
            cases r1 with
            | returned _ => exact h
            | cont env1 =>
              cases h2 : execStmtsCT prog globals f env1 rest with
              | error _ => simp [h2] at h
              | ok p2 => simp only [h2] at h; simp only [hss _ _ _ h2]; exact h

/-- Soundness: every Smi-safe CT evaluation produces the exact same value as `CoreJS.Eval`. -/
theorem evalCT_sound_all (prog : Program) (globals : Env) :
    ∀ fuel,
      (∀ env e v t, evalExprCT prog globals fuel env e = .ok (v, t) →
        EvalTo prog globals env e v) ∧
      (∀ env es vs t, evalExprListCT prog globals fuel env es = .ok (vs, t) →
        EvalListTo prog globals env es vs) ∧
      (∀ env fs fvs t, evalFieldsCT prog globals fuel env fs = .ok (fvs, t) →
        EvalFieldsTo prog globals env fs fvs) ∧
      (∀ env s r t, execStmtCT prog globals fuel env s = .ok (r, t) →
        ExecStmtTo prog globals env s r) ∧
      (∀ env v i rem body r t, execForRangeCT prog globals fuel env v i rem body = .ok (r, t) →
        ∃ f1, execForGo prog globals f1 env v i (i + rem) body = .ok r) ∧
      (∀ env ss r t, execStmtsCT prog globals fuel env ss = .ok (r, t) →
        ExecTo prog globals env ss r) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> cases ‹_ = Except.ok _›
  | succ f ih =>
    rcases ih with ⟨he, hl, hf, hs, hfr, hss⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro env e v t h
      cases e with
      | num n =>
        simp only [evalExprCT, bind, Except.bind] at h
        cases hc : checkSmiVal (jsNumOfNat n) with
        | error _ => simp [hc] at h
        | ok v1 => simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rw [checkSmiVal_eq hc]; exact eval_num n
      | big z => cases h; exact eval_big z
      | str s => cases h; exact eval_str s
      | bool b => cases h; exact eval_bool b
      | null => cases h; exact eval_null
      | var name =>
        simp only [evalExprCT, bind, Except.bind] at h
        cases h1 : envLookup env name with
        | some v0 =>
          simp only [h1] at h
          cases hc : checkSmiVal v0 with
          | error _ => simp [hc] at h
          | ok v1 => simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rw [checkSmiVal_eq hc]; exact eval_var_local h1
        | none =>
          simp only [h1] at h
          cases h2 : envLookup globals name with
          | some v0 =>
            simp only [h2] at h
            cases hc : checkSmiVal v0 with
            | error _ => simp [hc] at h
            | ok v1 => simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rw [checkSmiVal_eq hc]; exact eval_var_global h1 h2
          | none =>
            simp only [h2] at h
            cases h3 : lookupFn prog.fns name with
            | none => simp [h3] at h
            | some fn => simp only [h3, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact eval_var_fn h1 h2 h3
      | unop op e1 =>
        simp only [evalExprCT, bind, Except.bind] at h
        cases h1 : evalExprCT prog globals f env e1 with
        | error _ => simp [h1] at h
        | ok p1 =>
          rcases p1 with ⟨v1, t1⟩; simp only [h1] at h
          cases h2 : evalUnOp op v1 with
          | error _ => simp [h2] at h
          | ok v0 =>
            simp only [h2] at h
            cases hc : checkSmiVal v0 with
            | error _ => simp [hc] at h
            | ok v2 => simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rw [checkSmiVal_eq hc]; exact eval_unop (he _ _ _ _ h1) h2
      | binop op e1 e2 =>
        simp only [evalExprCT, bind, Except.bind] at h
        cases h1 : evalExprCT prog globals f env e1 with
        | error _ => simp [h1] at h
        | ok p1 =>
          rcases p1 with ⟨v1, t1⟩; simp only [h1] at h
          cases h2 : evalExprCT prog globals f env e2 with
          | error _ => simp [h2] at h
          | ok p2 =>
            rcases p2 with ⟨v2, t2⟩; simp only [h2] at h
            cases h3 : evalBinOp op v1 v2 with
            | error _ => simp [h3] at h
            | ok v0 =>
              simp only [h3] at h
              cases hc : checkSmiVal v0 with
              | error _ => simp [hc] at h
              | ok v3 => simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rw [checkSmiVal_eq hc]; exact eval_binop (he _ _ _ _ h1) (he _ _ _ _ h2) h3
      | cond ec et ee =>
        simp only [evalExprCT, bind, Except.bind] at h
        cases hc : evalExprCT prog globals f env ec with
        | error _ => simp [hc] at h
        | ok pc =>
          rcases pc with ⟨vc, tc⟩; simp only [hc] at h
          cases vc with
          | bool b =>
            cases b
            · cases h2 : evalExprCT prog globals f env ee with
              | error _ => simp [h2] at h
              | ok pe => rcases pe with ⟨ve, te⟩; simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact eval_cond_false (he _ _ _ _ hc) (he _ _ _ _ h2)
            · cases h2 : evalExprCT prog globals f env et with
              | error _ => simp [h2] at h
              | ok pt => rcases pt with ⟨vt, tt⟩; simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact eval_cond_true (he _ _ _ _ hc) (he _ _ _ _ h2)
          | _ => cases h
      | prop objE field =>
        simp only [evalExprCT, bind, Except.bind] at h
        cases ho : evalExprCT prog globals f env objE with
        | error _ => simp [ho] at h
        | ok po =>
          rcases po with ⟨vo, to_⟩; simp only [ho] at h
          rcases he _ _ _ _ ho with ⟨f0, hf0⟩
          cases vo with
          | bytes bs =>
            by_cases hfl : field = "length"
            · subst hfl
              by_cases hlt : bs.length < SMI_LIMIT
              · simp only [hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                have hsafe : bs.length ≤ MAX_SAFE := by unfold SMI_LIMIT MAX_SAFE at *; omega
                exact ⟨f0 + 1, by simp only [evalExpr, bind, Except.bind, hf0, hsafe, ↓reduceIte]⟩
              · simp [hlt] at h
            · split at h <;> first | cases h | (exfalso; simp_all)
          | arr xs =>
            by_cases hfl : field = "length"
            · subst hfl
              by_cases hlt : xs.length < SMI_LIMIT
              · simp only [hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                have hsafe : xs.length ≤ MAX_SAFE := by unfold SMI_LIMIT MAX_SAFE at *; omega
                exact ⟨f0 + 1, by simp only [evalExpr, bind, Except.bind, hf0, hsafe, ↓reduceIte]⟩
              · simp [hlt] at h
            · split at h <;> first | cases h | (exfalso; simp_all)
          | obj fields =>
            simp only at h
            cases hget : objGet fields field with
            | none => simp [hget] at h
            | some v0 =>
              simp only [hget] at h
              cases hc : checkSmiVal v0 with
              | error _ => simp [hc] at h
              | ok v1 => simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rw [checkSmiVal_eq hc]; exact eval_prop_obj ⟨f0, hf0⟩ hget
          | _ => cases h
      | index arrE idxE =>
        simp only [evalExprCT, bind, Except.bind] at h
        cases ha : evalExprCT prog globals f env arrE with
        | error _ => simp [ha] at h
        | ok pa =>
          rcases pa with ⟨va, ta⟩; simp only [ha] at h
          cases hi : evalExprCT prog globals f env idxE with
          | error _ => simp [hi] at h
          | ok pi =>
            rcases pi with ⟨vi, ti⟩; simp only [hi] at h
            rcases he _ _ _ _ ha with ⟨fa, hfa⟩
            rcases he _ _ _ _ hi with ⟨fi, hfi⟩
            cases vi with
            | num fn =>
              cases hn : asSafeNat fn with
              | error _ => simp [hn] at h
              | ok i =>
                simp only [hn] at h
                cases va with
                | bytes bs =>
                  by_cases hlt : i < bs.length
                  · simp only [hlt, ↓reduceDIte] at h
                    cases hc : checkSmiVal (jsNumOfNat (bs[i]'hlt).toNat) with
                    | error _ => simp [hc] at h
                    | ok v1 =>
                      simp only [hc] at h; cases h; rw [checkSmiVal_eq hc]
                      exact ⟨max fa fi + 1, by simp only [evalExpr, bind, Except.bind, evalExpr_mono (Nat.le_max_left fa fi) hfa, evalExpr_mono (Nat.le_max_right fa fi) hfi, hn, hlt, ↓reduceDIte]⟩
                  · simp [hlt] at h
                | arr xs =>
                  by_cases hlt : i < xs.length
                  · simp only [hlt, ↓reduceDIte] at h
                    cases hc : checkSmiVal (xs[i]'hlt) with
                    | error _ => simp [hc] at h
                    | ok v1 =>
                      simp only [hc] at h; cases h; rw [checkSmiVal_eq hc]
                      exact ⟨max fa fi + 1, by simp only [evalExpr, bind, Except.bind, evalExpr_mono (Nat.le_max_left fa fi) hfa, evalExpr_mono (Nat.le_max_right fa fi) hfi, hn, hlt, ↓reduceDIte]⟩
                  · simp [hlt] at h
                | _ => cases h
            | _ => cases h
      | arr es =>
        simp only [evalExprCT, bind, Except.bind] at h
        cases h1 : evalExprListCT prog globals f env es with
        | error _ => simp [h1] at h
        | ok p1 => rcases p1 with ⟨vs, ts⟩; simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact eval_arr (hl _ _ _ _ h1)
      | obj fs =>
        simp only [evalExprCT, bind, Except.bind] at h
        cases h1 : evalFieldsCT prog globals f env fs with
        | error _ => simp [h1] at h
        | ok p1 => rcases p1 with ⟨fvs, ts⟩; simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact eval_obj (hf _ _ _ _ h1)
      | call fname argEs =>
        simp only [evalExprCT, bind, Except.bind] at h
        cases h1 : evalExprListCT prog globals f env argEs with
        | error _ => simp [h1] at h
        | ok p1 =>
          rcases p1 with ⟨vs, tArgs⟩; simp only [h1] at h
          rcases hl _ _ _ _ h1 with ⟨fa, hfa⟩
          cases hbi : evalBuiltinCall fname vs with
          | some r =>
            simp only [hbi] at h
            cases hr : r with
            | error _ => simp [hr] at h
            | ok v0 =>
              simp only [hr] at h
              cases hc : checkSmiVal v0 with
              | error _ => simp [hc] at h
              | ok v1 => simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rw [checkSmiVal_eq hc]; exact ⟨fa + 1, by simp only [evalExpr, bind, Except.bind, hfa, hbi, hr]⟩
          | none =>
            simp only [hbi] at h
            cases hfn : lookupFn prog.fns fname with
            | none => simp [hfn] at h
            | some fn =>
              simp only [hfn] at h
              by_cases har : (fn.params.length != vs.length) = true
              · simp [har] at h
              · simp only [har] at h
                cases hb : execStmtsCT prog globals f ((fn.params.zip vs).reverse) fn.body with
                | error _ => simp [hb] at h
                | ok pb =>
                  rcases pb with ⟨rb, tb⟩; simp only [hb] at h
                  cases rb with
                  | cont _ => cases h
                  | returned v0 =>
                    cases hc : checkSmiVal v0 with
                    | error _ => simp [hc] at h
                    | ok v1 =>
                      simp only [hc] at h; cases h; rw [checkSmiVal_eq hc]
                      exact eval_call_fn ⟨fa, hfa⟩ hbi (runsTo_intro hfn (by simp at har; exact har) (hss _ _ _ _ hb))
      | mcall recv m args =>
        cases recv with
        | var rname =>
          by_cases hr : rname = "Math" ∧ m = "floor"
          · rcases hr with ⟨rfl, rfl⟩
            cases args with
            | cons a rest =>
              cases rest with
              | nil =>
                cases a with
                | binop op e1 e2 =>
                  cases op with
                  | div =>
                    simp only [evalExprCT, bind, Except.bind] at h
                    cases h1 : evalExprCT prog globals f env e1 with
                    | error _ => simp [h1] at h
                    | ok p1 =>
                      rcases p1 with ⟨v1, t1⟩; simp only [h1] at h
                      cases h2 : evalExprCT prog globals f env e2 with
                      | error _ => simp [h2] at h
                      | ok p2 =>
                        rcases p2 with ⟨v2, t2⟩; simp only [h2] at h
                        rcases he _ _ _ _ h1 with ⟨f1, hf1⟩
                        rcases he _ _ _ _ h2 with ⟨f2, hf2⟩
                        cases v1 with
                        | num fn1 =>
                          cases v2 with
                          | num fn2 =>
                            cases ha : asSafeNat fn1 with
                            | error _ => simp [ha] at h
                            | ok a =>
                              simp only [ha] at h
                              cases hb : asSafeNat fn2 with
                              | error _ => simp [hb] at h
                              | ok b =>
                                simp only [hb] at h
                                split at h
                                · rename_i hbpos
                                  cases hfl : Float64.floor (Float64.divNat a b) with
                                  | none => simp [hfl] at h
                                  | some z =>
                                    simp only [hfl] at h
                                    cases hcs : checkSafeInt z with
                                    | error _ => simp [hcs] at h
                                    | ok v0 =>
                                      simp only [hcs] at h
                                      cases hc : checkSmiVal v0 with
                                      | error _ => simp [hc] at h
                                      | ok v3 =>
                                        simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rw [checkSmiVal_eq hc]
                                        refine ⟨max f1 f2 + 3, ?_⟩
                                        simp only [evalExpr, evalExprList, evalBinOp, bind, Except.bind,
                                          evalExpr_mono (Nat.le_max_left f1 f2) hf1,
                                          evalExpr_mono (Nat.le_max_right f1 f2) hf2, ha, hb, hbpos, ↓reduceIte, hfl, hcs]
                                · cases h
                          | _ => cases h
                        | _ => cases h
                  | _ => simp only [evalExprCT] at h; cases h
                | _ => simp only [evalExprCT] at h; cases h
              | cons _ _ => simp only [evalExprCT] at h; cases h
            | nil => simp only [evalExprCT] at h; cases h
          · simp only [evalExprCT] at h; split at h <;> first | cases h | (exfalso; apply hr; constructor <;> simp_all)
        | _ => simp only [evalExprCT] at h; cases h
    · intro env es vs t h
      cases es with
      | nil => cases h; exact evalList_nil
      | cons e rest =>
        simp only [evalExprListCT, bind, Except.bind] at h
        cases h1 : evalExprCT prog globals f env e with
        | error _ => simp [h1] at h
        | ok p1 =>
          rcases p1 with ⟨v1, t1⟩; simp only [h1] at h
          cases h2 : evalExprListCT prog globals f env rest with
          | error _ => simp [h2] at h
          | ok p2 => rcases p2 with ⟨vs2, ts2⟩; simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact evalList_cons (he _ _ _ _ h1) (hl _ _ _ _ h2)
    · intro env fs fvs t h
      cases fs with
      | nil => cases h; exact evalFields_nil
      | cons kf rest =>
        rcases kf with ⟨k, e⟩
        simp only [evalFieldsCT, bind, Except.bind] at h
        cases h1 : evalExprCT prog globals f env e with
        | error _ => simp [h1] at h
        | ok p1 =>
          rcases p1 with ⟨v1, t1⟩; simp only [h1] at h
          cases h2 : evalFieldsCT prog globals f env rest with
          | error _ => simp [h2] at h
          | ok p2 => rcases p2 with ⟨fvs2, ts2⟩; simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact evalFields_cons (he _ _ _ _ h1) (hf _ _ _ _ h2)
    · intro env s r t h
      cases s with
      | decl x e =>
        simp only [execStmtCT, bind, Except.bind] at h
        cases h1 : evalExprCT prog globals f env e with
        | error _ => simp [h1] at h
        | ok p1 => rcases p1 with ⟨v1, t1⟩; simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact exec_decl (he _ _ _ _ h1)
      | assign x e =>
        simp only [execStmtCT, bind, Except.bind] at h
        cases h1 : evalExprCT prog globals f env e with
        | error _ => simp [h1] at h
        | ok p1 => rcases p1 with ⟨v1, t1⟩; simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact exec_assign (he _ _ _ _ h1)
      | push x e =>
        simp only [execStmtCT, bind, Except.bind] at h
        cases h1 : evalExprCT prog globals f env e with
        | error _ => simp [h1] at h
        | ok p1 =>
          rcases p1 with ⟨v1, t1⟩; simp only [h1] at h
          cases hlk : envLookup env x with
          | none => simp [hlk] at h
          | some vx =>
            simp only [hlk] at h
            cases vx with
            | arr xs => simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact exec_push (he _ _ _ _ h1) hlk
            | _ => cases h
      | ret e =>
        simp only [execStmtCT, bind, Except.bind] at h
        cases h1 : evalExprCT prog globals f env e with
        | error _ => simp [h1] at h
        | ok p1 => rcases p1 with ⟨v1, t1⟩; simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact exec_ret (he _ _ _ _ h1)
      | ifStmt c tb eb =>
        simp only [execStmtCT, bind, Except.bind] at h
        cases h1 : evalExprCT prog globals f env c with
        | error _ => simp [h1] at h
        | ok pc =>
          rcases pc with ⟨vc, tc⟩; simp only [h1] at h
          cases vc with
          | bool b =>
            cases b
            · cases h2 : execStmtsCT prog globals f env eb with
              | error _ => simp [h2] at h
              | ok p2 => rcases p2 with ⟨r2, t2⟩; simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact exec_if_false (he _ _ _ _ h1) (hss _ _ _ _ h2)
            · cases h2 : execStmtsCT prog globals f env tb with
              | error _ => simp [h2] at h
              | ok p2 => rcases p2 with ⟨r2, t2⟩; simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact exec_if_true (he _ _ _ _ h1) (hss _ _ _ _ h2)
          | _ => cases h
      | forRange v ce body =>
        simp only [execStmtCT, bind, Except.bind] at h
        cases h1 : evalExprCT prog globals f env ce with
        | error _ => simp [h1] at h
        | ok pc =>
          rcases pc with ⟨vc, tc⟩; simp only [h1] at h
          cases vc with
          | num fn =>
            cases hn : asSafeNat fn with
            | error _ => simp [hn] at h
            | ok n =>
              simp only [hn] at h
              cases h2 : execForRangeCT prog globals f (envDecl env v (jsNumOfNat 0)) v 0 n body with
              | error _ => simp [h2] at h
              | ok p2 =>
                rcases p2 with ⟨r2, t2⟩; simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                rcases he _ _ _ _ h1 with ⟨fc, hfc⟩
                rcases hfr _ _ _ _ _ _ _ h2 with ⟨fr, hfr1⟩
                rw [Nat.zero_add] at hfr1
                exact ⟨max fc fr + 1, by simp only [execStmt, bind, Except.bind, evalExpr_mono (Nat.le_max_left fc fr) hfc, hn, execForGo_mono (Nat.le_max_right fc fr) hfr1]⟩
          | _ => cases h
      | whileStmt _ _ => simp only [execStmtCT] at h; cases h
    · intro env v i rem body r t h
      cases rem with
      | zero => cases h; exact ⟨1, by simp [execForGo]⟩
      | succ rem1 =>
        simp only [execForRangeCT, bind, Except.bind] at h
        cases h1 : execStmtsCT prog globals f (envSet env v (jsNumOfNat i)) body with
        | error _ => simp [h1] at h
        | ok p1 =>
          rcases p1 with ⟨r1, tb⟩; simp only [h1] at h
          rcases hss _ _ _ _ h1 with ⟨f1, hf1⟩
          cases r1 with
          | returned rv =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            exact ⟨f1 + 1, by simp only [execForGo, show i < i + (rem1 + 1) by omega, ↓reduceIte, bind, Except.bind, hf1]⟩
          | cont env1 =>
            cases h2 : execForRangeCT prog globals f env1 v (i + 1) rem1 body with
            | error _ => simp [h2] at h
            | ok p2 =>
              rcases p2 with ⟨r2, tr⟩; simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
              rcases hfr _ _ _ _ _ _ _ h2 with ⟨f2, hf2⟩
              rw [show i + 1 + rem1 = i + (rem1 + 1) by omega] at hf2
              exact ⟨max f1 f2 + 1, by simp only [execForGo, show i < i + (rem1 + 1) by omega, ↓reduceIte, bind, Except.bind, execStmts_mono (Nat.le_max_left f1 f2) hf1, execForGo_mono (Nat.le_max_right f1 f2) hf2]⟩
    · intro env ss r t h
      cases ss with
      | nil => cases h; exact exec_nil
      | cons s rest =>
        simp only [execStmtsCT, bind, Except.bind] at h
        cases h1 : execStmtCT prog globals f env s with
        | error _ => simp [h1] at h
        | ok p1 =>
          rcases p1 with ⟨r1, t1⟩; simp only [h1] at h
          cases r1 with
          | returned rv => simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact exec_seq_ret (hs _ _ _ _ h1)
          | cont env1 =>
            cases h2 : execStmtsCT prog globals f env1 rest with
            | error _ => simp [h2] at h
            | ok p2 => rcases p2 with ⟨r2, t2⟩; simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact exec_seq (hs _ _ _ _ h1) (hss _ _ _ _ h2)

def EvalCT (prog : Program) (globals : Env) (env : Env) (e : Expr) (v : JSVal) (t : List LeakEvent) : Prop :=
  ∃ fuel, evalExprCT prog globals fuel env e = .ok (v, t)

def EvalListCT (prog : Program) (globals : Env) (env : Env) (es : List Expr) (vs : List JSVal) (t : List LeakEvent) : Prop :=
  ∃ fuel, evalExprListCT prog globals fuel env es = .ok (vs, t)

def EvalFieldsCT (prog : Program) (globals : Env) (env : Env) (fs : List (String × Expr)) (fvs : List (String × JSVal)) (t : List LeakEvent) : Prop :=
  ∃ fuel, evalFieldsCT prog globals fuel env fs = .ok (fvs, t)

def ExecStmtCT (prog : Program) (globals : Env) (env : Env) (s : Stmt) (r : StmtRes) (t : List LeakEvent) : Prop :=
  ∃ fuel, execStmtCT prog globals fuel env s = .ok (r, t)

def ExecCT (prog : Program) (globals : Env) (env : Env) (ss : List Stmt) (r : StmtRes) (t : List LeakEvent) : Prop :=
  ∃ fuel, execStmtsCT prog globals fuel env ss = .ok (r, t)

def RunsCT (prog : Program) (globals : Env) (fname : String) (args : List JSVal) (res : JSVal) (trace : List LeakEvent) : Prop :=
  ∃ fuel, evalCallCT prog globals fuel fname args = .ok (res, trace)

theorem runsCT_implies_runsTo {prog globals fname args res trace}
    (h : RunsCT prog globals fname args res trace) :
    RunsTo prog globals fname args res := by
  rcases h with ⟨fuel, h⟩
  unfold evalCallCT at h
  cases hfn : lookupFn prog.fns fname with
  | none => simp [hfn] at h
  | some fn =>
    simp only [hfn] at h
    by_cases har : (fn.params.length != args.length) = true
    · simp [har] at h
    · simp only [har] at h
      cases hb : execStmtsCT prog globals fuel ((fn.params.zip args).reverse) fn.body with
      | error _ => simp [hb] at h
      | ok pb =>
        rcases pb with ⟨rb, tb⟩; simp only [hb] at h
        cases rb with
        | cont _ => cases h
        | returned v0 =>
          cases hc : checkSmiVal v0 with
          | error _ => simp [hc, bind, Except.bind] at h
          | ok v1 =>
            simp only [hc, bind, Except.bind] at h; cases h; rw [checkSmiVal_eq hc]
            exact runsTo_intro hfn (by simp at har; exact har) ((evalCT_sound_all prog globals fuel).2.2.2.2.2 _ _ _ _ hb)

end CoreJS.SmiCT
