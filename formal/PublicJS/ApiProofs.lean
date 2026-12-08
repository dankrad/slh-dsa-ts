import PublicJS.Rules
import Generated.PublicDistAst
import Wasm.ProofSlhBase
import Proofs.Params
import Proofs.SpecRoundTrip

/-!
# Verified Outer Public API (dist/params.js + dist/index.js)

Verifies every exported function in the compiled public API (Generated.PublicDistAst.publicDistProgram)
directly under the stateful ECMA-262 interpreter (PublicJS.Eval), parameterized by SlhDsaWasmContract.
-/

namespace PublicJS.ApiProofs

open CoreJS
open PublicJS
open PublicJS.Rules
open Generated.PublicDistAst
open Wasm
open Wasm.Rules
open Wasm.PrimitivesModule
open Wasm.SlhDsaModule
open Wasm.SlhRules
open Wasm.ProofSlhBase

/-! ## 1. Safe-Integer & PublicJS Stepping Helpers -/

def CHUNK_SIZE : Nat := 65536

theorem pAsSafeInt_pNumOfNat {n : Nat} (h : n ≤ MAX_SAFE) :
    pAsSafeInt (Float64.ofSafeInt (Int.ofNat n)) = .ok (Int.ofNat n) := by
  have h2 : (Int.ofNat n).natAbs ≤ 2 ^ 53 := by simp [MAX_SAFE] at h ⊢; omega
  unfold pAsSafeInt
  rw [Float64.ofSafeInt_exact (Int.ofNat n) h2]
  simp [h]

theorem pAsSafeNat_pNumOfNat {n : Nat} (h : n ≤ MAX_SAFE) :
    pAsSafeNat (Float64.ofSafeInt (Int.ofNat n)) = .ok n := by
  unfold pAsSafeNat
  rw [pAsSafeInt_pNumOfNat h]
  simp [bind, Except.bind]

theorem evalPBinOp_add_nat {a b : Nat} (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) (hab : a + b ≤ MAX_SAFE) :
    evalPBinOp .add (pNumOfNat a) (pNumOfNat b) = .ok (pNumOfNat (a + b)) := by
  unfold evalPBinOp pNumOfNat
  change (Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat a))) fun x =>
    Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat b))) fun y =>
      pCheckSafeInt (x + y)) =
    .ok (PVal.num (Float64.ofSafeInt (Int.ofNat (a + b))))
  rw [pAsSafeInt_pNumOfNat ha, pAsSafeInt_pNumOfNat hb]
  have hadd : Int.ofNat a + Int.ofNat b = Int.ofNat (a + b) := rfl
  dsimp only [Except.bind]
  rw [hadd]
  unfold pCheckSafeInt
  change (if a + b ≤ MAX_SAFE then _ else _) = _
  simp only [hab, ↓reduceIte]

theorem evalPBinOp_sub_nat {a b : Nat} (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) (hba : b ≤ a) :
    evalPBinOp .sub (pNumOfNat a) (pNumOfNat b) = .ok (pNumOfNat (a - b)) := by
  unfold evalPBinOp pNumOfNat
  change (Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat a))) fun x =>
    Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat b))) fun y =>
      pCheckSafeInt (x - y)) =
    .ok (PVal.num (Float64.ofSafeInt (Int.ofNat (a - b))))
  rw [pAsSafeInt_pNumOfNat ha, pAsSafeInt_pNumOfNat hb]
  have hsub : Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := by
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  dsimp only [Except.bind]
  rw [hsub]
  unfold pCheckSafeInt
  have hle : a - b ≤ MAX_SAFE := by omega
  simp [hle]

theorem evalPBinOp_mul_nat {a b : Nat} (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) (hab : a * b ≤ MAX_SAFE) :
    evalPBinOp .mul (pNumOfNat a) (pNumOfNat b) = .ok (pNumOfNat (a * b)) := by
  unfold evalPBinOp pNumOfNat
  change (Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat a))) fun x =>
    Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat b))) fun y =>
      pCheckSafeInt (x * y)) =
    .ok (PVal.num (Float64.ofSafeInt (Int.ofNat (a * b))))
  rw [pAsSafeInt_pNumOfNat ha, pAsSafeInt_pNumOfNat hb]
  have hmul : Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl
  dsimp only [Except.bind]
  rw [hmul]
  unfold pCheckSafeInt
  change (if a * b ≤ MAX_SAFE then _ else _) = _
  simp only [hab, ↓reduceIte]

theorem evalPBinOp_lt_nat {a b : Nat} (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) :
    evalPBinOp .lt (pNumOfNat a) (pNumOfNat b) = .ok (.bool (decide (a < b))) := by
  unfold evalPBinOp pNumOfNat
  change (Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat a))) fun x =>
    Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat b))) fun y =>
      .ok (PVal.bool (decide (x < y)))) =
    .ok (PVal.bool (decide (a < b)))
  rw [pAsSafeInt_pNumOfNat ha, pAsSafeInt_pNumOfNat hb]
  simp [Except.bind]

theorem evalPBinOp_gt_nat {a b : Nat} (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) :
    evalPBinOp .gt (pNumOfNat a) (pNumOfNat b) = .ok (.bool (decide (a > b))) := by
  unfold evalPBinOp pNumOfNat
  change (Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat a))) fun x =>
    Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat b))) fun y =>
      .ok (PVal.bool (decide (x > y)))) =
    .ok (PVal.bool (decide (a > b)))
  rw [pAsSafeInt_pNumOfNat ha, pAsSafeInt_pNumOfNat hb]
  simp [Except.bind]

theorem pvalStrictEq_pNumOfNat {a b : Nat} (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) :
    pvalStrictEq (pNumOfNat a) (pNumOfNat b) = decide (a = b) := by
  have h1 : (a : Int).natAbs ≤ 2 ^ 53 := by simp [MAX_SAFE] at ha ⊢; omega
  have h2 : (b : Int).natAbs ≤ 2 ^ 53 := by simp [MAX_SAFE] at hb ⊢; omega
  unfold pvalStrictEq pNumOfNat
  change (match (Float64.ofSafeInt (a : Int)).toIntExact, (Float64.ofSafeInt (b : Int)).toIntExact with
    | some x, some y => x == y
    | _, _ => Float64.ofSafeInt (a : Int) == Float64.ofSafeInt (b : Int)) = decide (a = b)
  rw [Float64.ofSafeInt_exact (a : Int) h1, Float64.ofSafeInt_exact (b : Int) h2]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a : Int) ≠ (b : Int) := by omega
    simp [h, beq_false_of_ne hne]

theorem pEnvLookup_set_same (env : PEnv) (name : String) (v : PVal) :
    pEnvLookup (pEnvSet env name v) name = some v := by
  induction env with
  | nil => simp [pEnvSet, pEnvLookup]
  | cons hd tl ih =>
      rcases hd with ⟨k, v0⟩
      by_cases hk : k = name
      · subst hk; simp [pEnvSet, pEnvLookup]
      · have hne : (k == name) = false := beq_false_of_ne hk
        simp [pEnvSet, pEnvLookup, hne, ih]

theorem pEnvLookup_decl_same (env : PEnv) (k : String) (v : PVal) :
    pEnvLookup (pEnvDecl env k v) k = some v := by
  simp [pEnvDecl, pEnvLookup]

theorem pEnvLookup_decl_other (env : PEnv) (k k' : String) (v : PVal) (hne : k ≠ k') :
    pEnvLookup (pEnvDecl env k v) k' = pEnvLookup env k' := by
  simp [pEnvDecl, pEnvLookup, beq_false_of_ne hne]

theorem pEnvLookup_set_other (env : PEnv) (name other : String) (v : PVal) (hne : other ≠ name) :
    pEnvLookup (pEnvSet env name v) other = pEnvLookup env other := by
  induction env with
  | nil =>
      have hne' : (name == other) = false := beq_false_of_ne (Ne.symm hne)
      simp [pEnvSet, pEnvLookup, hne']
  | cons hd tl ih =>
      rcases hd with ⟨k, v0⟩
      by_cases hk : k = name
      · subst hk
        have hne' : (k == other) = false := beq_false_of_ne (Ne.symm hne)
        simp [pEnvSet, pEnvLookup, hne']
      · have hk' : (k == name) = false := beq_false_of_ne hk
        by_cases ho : k = other
        · subst ho; simp [pEnvSet, pEnvLookup, hk']
        · have ho' : (k == other) = false := beq_false_of_ne ho
          simp [pEnvSet, pEnvLookup, hk', ho', ih]

theorem peval_exprs_nil {prog genv env st} :
    ∃ f, evalPExprs prog genv f env st [] = .ok (.inl ([], st)) :=
  ⟨1, rfl⟩

theorem peval_exprs_cons {prog genv env st e es v vs st1 st2}
    (he : PEvalTo prog genv env st e (.val v st1))
    (hes : ∃ f, evalPExprs prog genv f env st1 es = .ok (.inl (vs, st2))) :
    ∃ f, evalPExprs prog genv f env st (e :: es) = .ok (.inl (v :: vs, st2)) := by
  rcases he with ⟨f1, hf1⟩; rcases hes with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPExprs, bind, Except.bind,
    evalPExpr_mono (Nat.le_max_left f1 f2) hf1,
    evalPExprs_mono (Nat.le_max_right f1 f2) hf2]

theorem peval_obj_nil {prog genv env st} :
    PEvalTo prog genv env st (.obj []) (.val (.obj []) st) :=
  ⟨2, rfl⟩

theorem peval_obj_pair {prog genv env st k1 e1 v1 st1 k2 e2 v2 st2}
    (h1 : PEvalTo prog genv env st e1 (.val v1 st1))
    (h2 : PEvalTo prog genv env st1 e2 (.val v2 st2)) :
    PEvalTo prog genv env st (.obj [(k1, e1), (k2, e2)]) (.val (.obj [(k1, v1), (k2, v2)]) st2) := by
  rcases h1 with ⟨f1, hf1⟩; rcases h2 with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 4, ?_⟩
  rw [evalPExpr]; dsimp only [bind, Except.bind]
  rw [evalPFields]; dsimp only [bind, Except.bind]
  rw [evalPExpr_mono (by omega : f1 ≤ max f1 f2 + 2) hf1]; dsimp only
  rw [evalPFields]; dsimp only [bind, Except.bind]
  rw [evalPExpr_mono (by omega : f2 ≤ max f1 f2 + 1) hf2]; dsimp only
  simp [evalPFields]

theorem peval_template {prog genv env st parts vs st1}
    (h : ∃ f, evalPExprs prog genv f env st parts = .ok (.inl (vs, st1))) :
    PEvalTo prog genv env st (.template parts)
      (.val (.str (vs.foldl (fun acc v => acc ++ pvalToString v) "")) st1) := by
  rcases h with ⟨f, hf⟩
  exact ⟨f + 1, by simp [evalPExpr, bind, Except.bind, hf]⟩

theorem peval_call_String {prog genv env st e v st1}
    (he : PEvalTo prog genv env st e (.val v st1)) :
    PEvalTo prog genv env st (.call "String" [e]) (.val (.str (pvalToString v)) st1) := by
  rcases he with ⟨f, hf⟩
  refine ⟨f + 3, ?_⟩
  rw [evalPExpr]; dsimp only [bind, Except.bind]
  rw [evalPExprs]; dsimp only [bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_succ f) hf]; dsimp only
  simp [evalPExprs]

theorem peval_call_randomFillSync {prog genv env st mvExpr offExpr lenExpr off n bs rest st1}
    (hargs : ∃ f, evalPExprs prog genv f env st [mvExpr, offExpr, lenExpr] =
      .ok (.inl ([.memView, pNumOfNat off, pNumOfNat n], st1)))
    (hoff : off ≤ MAX_SAFE) (hn : n ≤ MAX_SAFE)
    (htape : st1.rngTape = bs :: rest)
    (hlen : bs.length = n)
    (hfit : off + n ≤ st1.wasmMem.size) :
    PEvalTo prog genv env st (.call "randomFillSync" [mvExpr, offExpr, lenExpr])
      (.val .memView { st1 with wasmMem := Wasm.writeBytes st1.wasmMem off bs, rngTape := rest }) := by
  rcases hargs with ⟨f, hf⟩
  refine ⟨f + 1, ?_⟩
  rw [evalPExpr]; dsimp only [bind, Except.bind]
  rw [hf]; simp only [pNumOfNat]
  rw [pAsSafeNat_pNumOfNat hoff]; dsimp only
  rw [pAsSafeNat_pNumOfNat hn]; dsimp only
  rw [htape]; simp [hlen, hfit]

theorem peval_call_user {prog genv env st fn argExprs vs st1 res}
    (hne1 : fn ≠ "String") (hne2 : fn ≠ "randomFillSync")
    (hargs : ∃ f, evalPExprs prog genv f env st argExprs = .ok (.inl (vs, st1)))
    (hrun : PRunsTo prog genv fn vs st1 res) :
    PEvalTo prog genv env st (.call fn argExprs) res := by
  rcases hargs with ⟨f1, hf1⟩; rcases hrun with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalPExpr, bind, Except.bind]
  rw [evalPExprs_mono (Nat.le_max_left f1 f2) hf1]
  dsimp only
  split
  · exact absurd rfl hne1
  · exact absurd rfl hne2
  · exact evalPCall_mono (Nat.le_max_right f1 f2) hf2

theorem peval_mcall_hasOwn_str {prog genv env st objExpr tblExpr keyExpr fields k st1 st2}
    (hobj : PEvalTo prog genv env st objExpr (.val .objectObj st1))
    (hargs : ∃ f, evalPExprs prog genv f env st1 [tblExpr, keyExpr] = .ok (.inl ([.obj fields, .str k], st2))) :
    PEvalTo prog genv env st (.mcall objExpr "hasOwn" [tblExpr, keyExpr])
      (.val (.bool (pObjGet fields k).isSome) st2) := by
  rcases hobj with ⟨f1, hf1⟩; rcases hargs with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalPExpr, bind, Except.bind,
    evalPExpr_mono (Nat.le_max_left f1 f2) hf1,
    evalPExprs_mono (Nat.le_max_right f1 f2) hf2]

theorem peval_mcall_hasOwn_nonStr {prog genv env st objExpr tblExpr keyExpr fields v st1 st2}
    (hobj : PEvalTo prog genv env st objExpr (.val .objectObj st1))
    (hargs : ∃ f, evalPExprs prog genv f env st1 [tblExpr, keyExpr] = .ok (.inl ([.obj fields, v], st2)))
    (hnotStr : ∀ s, v ≠ .str s) :
    PEvalTo prog genv env st (.mcall objExpr "hasOwn" [tblExpr, keyExpr])
      (.val (.bool false) st2) := by
  rcases hobj with ⟨f1, hf1⟩; rcases hargs with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  cases v <;> try exact absurd rfl (hnotStr _)
  all_goals simp [evalPExpr, bind, Except.bind,
    evalPExpr_mono (Nat.le_max_left f1 f2) hf1,
    evalPExprs_mono (Nat.le_max_right f1 f2) hf2]

theorem peval_mcall_subarray {prog genv env st objExpr sExpr eExpr bs s e st1 st2}
    (hobj : PEvalTo prog genv env st objExpr (.val (.bytes bs) st1))
    (hargs : ∃ f, evalPExprs prog genv f env st1 [sExpr, eExpr] = .ok (.inl ([pNumOfNat s, pNumOfNat e], st2)))
    (hs : s ≤ MAX_SAFE) (he : e ≤ MAX_SAFE) (hle : s ≤ e) (hb : e ≤ bs.length) :
    PEvalTo prog genv env st (.mcall objExpr "subarray" [sExpr, eExpr])
      (.val (.bytes ((bs.drop s).take (e - s))) st2) := by
  rcases hobj with ⟨f1, hf1⟩; rcases hargs with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  rw [evalPExpr]; dsimp only [bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_max_left f1 f2) hf1]; dsimp only
  rw [evalPExprs_mono (Nat.le_max_right f1 f2) hf2]; simp only [pNumOfNat]
  rw [pAsSafeNat_pNumOfNat hs]; dsimp only
  rw [pAsSafeNat_pNumOfNat he]; dsimp only
  simp [hle, hb]

theorem peval_mcall_memView_set {prog genv env st objExpr bsExpr offExpr bs off st1 st2}
    (hobj : PEvalTo prog genv env st objExpr (.val .memView st1))
    (hargs : ∃ f, evalPExprs prog genv f env st1 [bsExpr, offExpr] = .ok (.inl ([.bytes bs, pNumOfNat off], st2)))
    (hoff : off ≤ MAX_SAFE) (hfit : off + bs.length ≤ st2.wasmMem.size) :
    PEvalTo prog genv env st (.mcall objExpr "set" [bsExpr, offExpr])
      (.val .undef { st2 with wasmMem := Wasm.writeBytes st2.wasmMem off bs }) := by
  rcases hobj with ⟨f1, hf1⟩; rcases hargs with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  rw [evalPExpr]; dsimp only [bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_max_left f1 f2) hf1]; dsimp only
  rw [evalPExprs_mono (Nat.le_max_right f1 f2) hf2]; simp only [pNumOfNat]
  rw [pAsSafeNat_pNumOfNat hoff]; dsimp only
  simp [hfit]

theorem peval_mcall_memView_slice {prog genv env st objExpr sExpr eExpr s e st1 st2}
    (hobj : PEvalTo prog genv env st objExpr (.val .memView st1))
    (hargs : ∃ f, evalPExprs prog genv f env st1 [sExpr, eExpr] = .ok (.inl ([pNumOfNat s, pNumOfNat e], st2)))
    (hs : s ≤ MAX_SAFE) (he : e ≤ MAX_SAFE) (hle : s ≤ e) (hfit : e ≤ st2.wasmMem.size) :
    PEvalTo prog genv env st (.mcall objExpr "slice" [sExpr, eExpr])
      (.val (.bytes (Wasm.readBytes st2.wasmMem s (e - s))) st2) := by
  rcases hobj with ⟨f1, hf1⟩; rcases hargs with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  rw [evalPExpr]; dsimp only [bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_max_left f1 f2) hf1]; dsimp only
  rw [evalPExprs_mono (Nat.le_max_right f1 f2) hf2]; simp only [pNumOfNat]
  rw [pAsSafeNat_pNumOfNat hs]; dsimp only
  rw [pAsSafeNat_pNumOfNat he]; dsimp only
  simp [hle, hfit]

theorem peval_mcall_memView_fill {prog genv env st objExpr vExpr sExpr eExpr v s e st1 st2 mem'}
    (hobj : PEvalTo prog genv env st objExpr (.val .memView st1))
    (hargs : ∃ f, evalPExprs prog genv f env st1 [vExpr, sExpr, eExpr] =
      .ok (.inl ([pNumOfNat v, pNumOfNat s, pNumOfNat e], st2)))
    (hv : v ≤ MAX_SAFE) (hs : s ≤ MAX_SAFE) (he : e ≤ MAX_SAFE)
    (hle : s ≤ e) (hfit : e ≤ st2.wasmMem.size)
    (hfill : Wasm.memFill st2.wasmMem s (BitVec.ofNat 8 (v % 256)) (e - s) = .ok mem') :
    PEvalTo prog genv env st (.mcall objExpr "fill" [vExpr, sExpr, eExpr])
      (.val .undef { st2 with wasmMem := mem' }) := by
  rcases hobj with ⟨f1, hf1⟩; rcases hargs with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  rw [evalPExpr]; dsimp only [bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_max_left f1 f2) hf1]; dsimp only
  rw [evalPExprs_mono (Nat.le_max_right f1 f2) hf2]; simp only [pNumOfNat]
  rw [pAsSafeNat_pNumOfNat hv]; dsimp only
  rw [pAsSafeNat_pNumOfNat hs]; dsimp only
  rw [pAsSafeNat_pNumOfNat he]; dsimp only
  simp [hle, hfit, hfill]

theorem evalPConsts_append (prog : PProgram) (fuel : Nat) (genv : PEnv) (st : PubState)
    (cs1 cs2 : List PConst) (genv1 : PEnv) (st1 : PubState) (res : PM (PEnv × PubState))
    (h1 : evalPConsts prog fuel genv st cs1 = .ok (genv1, st1))
    (h2 : evalPConsts prog fuel genv1 st1 cs2 = res) :
    evalPConsts prog fuel genv st (cs1 ++ cs2) = res := by
  induction cs1 generalizing genv st with
  | nil =>
      simp only [evalPConsts, Except.ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      simpa using h2
  | cons c cs ih =>
      simp only [List.cons_append, evalPConsts, bind, Except.bind] at h1 ⊢
      cases he : evalPExpr prog genv fuel genv st c.init with
      | error e => rw [he] at h1; cases h1
      | ok r =>
          rw [he] at h1
          cases r with
          | thrown k m st' => cases h1
          | val v st' => exact ih _ _ h1

theorem pruns_of_body {prog genv fnName fn args env0 st st1 bodyRes finalRes}
    (hlookup : pLookupFn prog.funcs fnName = some fn)
    (hbind : ∃ f, bindPParams prog genv f genv st fn.params args = .ok (.inl (env0, st1)))
    (hbody : PExecStmts prog genv env0 st1 fn.body bodyRes)
    (hmap : match bodyRes with
      | .next _ st2 => finalRes = .val .undef st2
      | .ret v st2 => finalRes = .val v st2
      | .thrown k m st2 => finalRes = .thrown k m st2) :
    PRunsTo prog genv fnName args st finalRes := by
  rcases hbind with ⟨f1, hf1⟩; rcases hbody with ⟨f2, hf2⟩
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalPCall, hlookup, bind, Except.bind]
  rw [bindPParams_mono (Nat.le_max_left f1 f2) hf1]
  dsimp only
  rw [evalPStmts_mono (Nat.le_max_right f1 f2) hf2]
  cases bodyRes <;> simp_all

/-! ## 2. Persistent Linear-Memory Invariant (PubMemInv) -/

def IOZero (m : Wasm.Mem) : Prop :=
  ∀ k, IO_BASE ≤ k → k < IO_END → m[k]? = some 0#8

def PubMemInv (m : Wasm.Mem) : Prop :=
  SlhConstantsOK m ∧ ScratchZeroFull m ∧ IOZero m ∧ m.size = 4 * 65536

def PubStateOK (st : PubState) : Prop :=
  st.wasmMod = some slhDsaModule.stripNames ∧ PubMemInv st.wasmMem

theorem initMem_stripNames (mod : Wasm.Module) :
    Wasm.initMem mod.stripNames = Wasm.initMem mod := rfl

private theorem writeBytes_getElem_outside (m : Wasm.Mem) (dst : Nat) (bs : List (BitVec 8))
    (hfit : dst + bs.length ≤ m.size) {k : Nat} (hk : k < dst ∨ dst + bs.length ≤ k) :
    (Wasm.writeBytes m dst bs)[k]? = m[k]? := by
  have hwp := writeBytes_props m dst bs hfit
  have hsz : (Wasm.writeBytes m dst bs).size = m.size := hwp.1
  by_cases hlt : k < m.size
  · have hlt' : k < (Wasm.writeBytes m dst bs).size := by omega
    rw [getElem?_pos _ k hlt', getElem?_pos m k hlt]
    exact congrArg some (hwp.2.1.2 k hk hlt hlt').symm
  · rw [getElem?_neg _ k (by omega), getElem?_neg m k hlt]

private def slhParamTableBytes : List (BitVec 8) :=
  paramTableList.flatMap encodeParamRow

private theorem slhParamTableBytes_len : slhParamTableBytes.length = 960 := by
  unfold slhParamTableBytes
  rw [List.length_flatMap]
  simp [paramTableList, encodeParamRow, encodeU32LE, encodeU64LE]

private theorem writeBytes_foldl_outside (segs : List Wasm.DataSeg) (m : Wasm.Mem) (k : Nat)
    (hsegs : ∀ s ∈ segs, s.offset + s.bytes.length ≤ m.size ∧
      (k < s.offset ∨ s.offset + s.bytes.length ≤ k)) :
    (segs.foldl (fun acc seg => Wasm.writeBytes acc seg.offset seg.bytes) m)[k]? = m[k]? := by
  induction segs generalizing m with
  | nil => rfl
  | cons seg rest ih =>
    simp only [List.foldl]
    have h0 := hsegs seg (by simp)
    have hsz : (Wasm.writeBytes m seg.offset seg.bytes).size = m.size :=
      (writeBytes_props m seg.offset seg.bytes h0.1).1
    rw [ih (Wasm.writeBytes m seg.offset seg.bytes) (fun s hs => by
      have hs' := hsegs s (by simp [hs]); exact ⟨by rw [hsz]; exact hs'.1, hs'.2⟩)]
    exact writeBytes_getElem_outside m seg.offset seg.bytes h0.1 h0.2

theorem initMem_slhDsa_zero_ge (k : Nat) (hk1 : FULL_SCRATCH_BASE ≤ k) (hk2 : k < 4 * 65536) :
    (Wasm.initMem slhDsaModule 4)[k]? = some 0#8 := by
  have hlen32 : ∀ xs : List (BitVec 32), (xs.flatMap encodeU32LE).length = 4 * xs.length := by
    intro xs; induction xs with | nil => rfl | cons x xs ih => simp [encodeU32LE, ih]; omega
  have hlen64 : ∀ xs : List (BitVec 64), (xs.flatMap encodeU64LE).length = 8 * xs.length := by
    intro xs; induction xs with | nil => rfl | cons x xs ih => simp [encodeU64LE, ih]; omega
  have hinit : Wasm.initMem slhDsaModule 4 =
      Wasm.writeBytes (Wasm.initMem primitivesModule 4) ADDR_PARAMS slhParamTableBytes :=
    initMem_slhDsa_eq 4
  rw [hinit]
  have hsz_prim : (Wasm.initMem primitivesModule 4).size = 4 * 65536 := initMem_size 4 (by omega)
  have hfit_p : ADDR_PARAMS + slhParamTableBytes.length ≤ (Wasm.initMem primitivesModule 4).size := by
    rw [hsz_prim, slhParamTableBytes_len]; simp [ADDR_PARAMS]
  rw [writeBytes_getElem_outside _ _ _ hfit_p (Or.inr (by rw [slhParamTableBytes_len]; simp [ADDR_PARAMS, FULL_SCRATCH_BASE] at hk1 ⊢; omega))]
  unfold Wasm.initMem primitivesModule
  rw [writeBytes_foldl_outside]
  · simp [hk2]
  · intro s hs
    simp only [dataSegments, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl : (Spec.SHA256.H0.flatMap encodeU32LE).length = 32 := by rw [hlen32]; rfl
      simp [ADDR_H256, FULL_SCRATCH_BASE, hl] at hk1 ⊢; omega
    · have hl : (Spec.SHA256.K.flatMap encodeU32LE).length = 256 := by rw [hlen32]; rfl
      simp [ADDR_K256, FULL_SCRATCH_BASE, hl] at hk1 ⊢; omega
    · have hl : (Spec.SHA512.H0.flatMap encodeU64LE).length = 64 := by rw [hlen64]; rfl
      simp [ADDR_H512, FULL_SCRATCH_BASE, hl] at hk1 ⊢; omega
    · have hl : (Spec.SHA512.K.flatMap encodeU64LE).length = 640 := by
        rw [hlen64]; have : Spec.SHA512.K.length = 80 := by simp [Spec.SHA512.K]
        omega
      simp [ADDR_K512, FULL_SCRATCH_BASE, hl] at hk1 ⊢; omega
    · have hl : (Spec.Keccak.rc.toList.flatMap encodeU64LE).length = 192 := by rw [hlen64]; rfl
      simp [ADDR_KECCAK_RC, FULL_SCRATCH_BASE, hl] at hk1 ⊢; omega
    · have hl : (Spec.Keccak.rotations.toList.map (BitVec.ofNat 8)).length = 25 := by
        simp only [List.length_map, Array.length_toList]; decide
      simp [ADDR_KECCAK_ROT, FULL_SCRATCH_BASE, hl] at hk1 ⊢; omega
    · have hl : keccakPiSrcList.length = 25 := rfl
      simp [ADDR_KECCAK_PI_SRC, FULL_SCRATCH_BASE, hl] at hk1 ⊢; omega

theorem initMem_slhDsa_pubMemInv : PubMemInv (Wasm.initMem slhDsaModule) := by
  have hmin : slhDsaModule.minPages = 4 := rfl
  change PubMemInv (Wasm.initMem slhDsaModule slhDsaModule.minPages)
  rw [hmin]
  refine ⟨initMem_slhConstantsOK 4 (by omega), ?_, ?_, initMem_slhDsa_size 4 (by omega)⟩
  · intro k hk1 hk2
    exact initMem_slhDsa_zero_ge k hk1 (by simp [IO_BASE] at hk2; omega)
  · intro k hk1 hk2
    exact initMem_slhDsa_zero_ge k (by simp [FULL_SCRATCH_BASE, IO_BASE] at hk1 ⊢; omega) (by simp [IO_END] at hk2; omega)

theorem writeBytes_readBytes_eq (m : Wasm.Mem) (dst : Nat) (bs : List (BitVec 8))
    (hfit : dst + bs.length ≤ m.size) :
    Wasm.readBytes (Wasm.writeBytes m dst bs) dst bs.length = bs :=
  readBytes_eq_of_memLoad8 (fun i hi => (writeBytes_props m dst bs hfit).2.2 i hi)

theorem writeBytes_preserves_slhConstantsOK {m : Wasm.Mem} {dst : Nat} {bs : List (BitVec 8)}
    (hc : SlhConstantsOK m) (hdst : FULL_SCRATCH_BASE ≤ dst) (hfit : dst + bs.length ≤ m.size) :
    SlhConstantsOK (Wasm.writeBytes m dst bs) :=
  hc.preserve (writeBytes_props m dst bs hfit).2.1 hdst

theorem writeBytes_preserves_size {m : Wasm.Mem} {dst : Nat} {bs : List (BitVec 8)}
    (hfit : dst + bs.length ≤ m.size) :
    (Wasm.writeBytes m dst bs).size = m.size :=
  (writeBytes_props m dst bs hfit).1

/-! ## 3. Wasm Module Export Contract (SlhDsaWasmContract) -/

structure SlhDsaWasmContract where
  StreamPrfInv  : Nat → Spec.Bytes → Spec.Bytes → Spec.Bytes → Nat → Spec.Bytes → Wasm.Mem → Prop
  PrfDoneInv    : Nat → Spec.Bytes → Wasm.Mem → Prop
  StreamHmsgInv : Nat → Spec.Bytes → Spec.Bytes → Spec.Bytes → Spec.Bytes → Nat → Spec.Bytes → Wasm.Mem → Prop
  HmsgDoneInv   : Nat → Spec.Bytes → Spec.Bytes → Wasm.Mem → Prop

  keygenTrace           : Nat → List WasmLeak
  prfInitTrace          : Nat → Nat → Nat → List WasmLeak
  streamPrfUpdateTrace  : Nat → Nat → Nat → Nat → Nat → List WasmLeak
  prfFinalTrace         : Nat → Nat → Nat → Nat → List WasmLeak
  hmsgInitSignTrace     : Nat → Nat → Nat → List WasmLeak
  streamHmsgUpdateTrace : Nat → Nat → Nat → Nat → Nat → List WasmLeak
  hmsgFinalTrace        : Nat → Nat → Nat → Nat → List WasmLeak
  signFinishTrace       : Nat → List WasmLeak
  zeroScratchTrace      : List WasmLeak

  streamPrfInv_frame : ∀ {pid sk rand ctx useCtx acc m m'},
    StreamPrfInv pid sk rand ctx useCtx acc m →
    MemEqOutside m m' IO_BASE m.size →
    StreamPrfInv pid sk rand ctx useCtx acc m'
  streamHmsgInv_frame : ∀ {pid r pkSeed pkRoot ctx useCtx acc m m'},
    StreamHmsgInv pid r pkSeed pkRoot ctx useCtx acc m →
    MemEqOutside m m' IO_BASE m.size →
    StreamHmsgInv pid r pkSeed pkRoot ctx useCtx acc m'

  keygen_internal : ∀ (pid : Nat), pid < 12 → ∀ (mem : Wasm.Mem)
    (skSeed skPrf pkSeed : Spec.Bytes),
    let p := paramOfId pid
    SlhConstantsOK mem → mem.size = 4 * 65536 →
    skSeed.length = p.n → skPrf.length = p.n → pkSeed.length = p.n →
    readBytes mem IO_CHUNK p.n = skSeed →
    readBytes mem (IO_CHUNK + p.n) p.n = skPrf →
    readBytes mem (IO_CHUNK + 2 * p.n) p.n = pkSeed →
    ∃ mem',
      RunsExport slhDsaModule "slh_keygen_internal"
        ([pid, IO_CHUNK, IO_CHUNK + p.n, IO_CHUNK + 2 * p.n, IO_SK, IO_PK].map
          (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (keygenTrace pid) ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      readBytes mem' IO_SK (4 * p.n) = (Spec.slhKeygenInternal p skSeed skPrf pkSeed).1 ∧
      readBytes mem' IO_PK (2 * p.n) = (Spec.slhKeygenInternal p skSeed skPrf pkSeed).2

  prfmsg_init : ∀ (pid : Nat), pid < 12 → ∀ (mem : Wasm.Mem)
    (sk rand ctx : Spec.Bytes) (useCtx : Nat),
    let p := paramOfId pid
    SlhConstantsOK mem → mem.size = 4 * 65536 →
    (useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255) →
    sk.length = 4 * p.n → rand.length = p.n →
    readBytes mem IO_SK (4 * p.n) = sk →
    readBytes mem IO_RAND p.n = rand →
    (useCtx = 1 → readBytes mem IO_CTX ctx.length = ctx) →
    ∃ mem',
      RunsExport slhDsaModule "slh_prfmsg_init"
        ([pid, IO_SK, IO_RAND, IO_CTX, ctx.length, useCtx].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (prfInitTrace pid ctx.length useCtx) ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      StreamPrfInv pid sk rand ctx useCtx [] mem'

  stream_update_prf : ∀ (pid : Nat), pid < 12 → ∀ (mem : Wasm.Mem)
    (sk rand ctx acc chunk : Spec.Bytes) (useCtx : Nat),
    SlhConstantsOK mem → mem.size = 4 * 65536 →
    (useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255) →
    StreamPrfInv pid sk rand ctx useCtx acc mem →
    chunk.length ≤ CHUNK_SIZE → acc.length + chunk.length ≤ MAX_SAFE →
    readBytes mem IO_CHUNK chunk.length = chunk →
    ∃ mem',
      RunsExport slhDsaModule "slh_stream_update"
        ([pid, IO_CHUNK, chunk.length].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (streamPrfUpdateTrace pid ctx.length useCtx acc.length chunk.length) ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      StreamPrfInv pid sk rand ctx useCtx (acc ++ chunk) mem'

  stream_update_hmsg : ∀ (pid : Nat), pid < 12 → ∀ (mem : Wasm.Mem)
    (r pkSeed pkRoot ctx acc chunk : Spec.Bytes) (useCtx : Nat),
    SlhConstantsOK mem → mem.size = 4 * 65536 →
    (useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255) →
    StreamHmsgInv pid r pkSeed pkRoot ctx useCtx acc mem →
    chunk.length ≤ CHUNK_SIZE → acc.length + chunk.length ≤ MAX_SAFE →
    readBytes mem IO_CHUNK chunk.length = chunk →
    ∃ mem',
      RunsExport slhDsaModule "slh_stream_update"
        ([pid, IO_CHUNK, chunk.length].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (streamHmsgUpdateTrace pid ctx.length useCtx acc.length chunk.length) ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      StreamHmsgInv pid r pkSeed pkRoot ctx useCtx (acc ++ chunk) mem'

  prfmsg_final : ∀ (pid : Nat), pid < 12 → ∀ (mem : Wasm.Mem)
    (sk rand ctx msg : Spec.Bytes) (useCtx : Nat),
    let p := paramOfId pid
    let fullMsg := if useCtx = 0 then msg else Spec.withContext msg ctx
    SlhConstantsOK mem → mem.size = 4 * 65536 →
    (useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255) →
    msg.length ≤ MAX_SAFE →
    StreamPrfInv pid sk rand ctx useCtx msg mem →
    ∃ mem',
      RunsExport slhDsaModule "slh_prfmsg_final"
        ([pid].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (prfFinalTrace pid ctx.length useCtx msg.length) ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      PrfDoneInv pid (Spec.PRFmsg p (Spec.block p sk 1) rand fullMsg) mem'

  hmsg_init_sign : ∀ (pid : Nat), pid < 12 → ∀ (mem : Wasm.Mem)
    (r sk ctx : Spec.Bytes) (useCtx : Nat),
    let p := paramOfId pid
    SlhConstantsOK mem → mem.size = 4 * 65536 →
    (useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255) →
    r.length = p.n → sk.length = 4 * p.n →
    PrfDoneInv pid r mem →
    readBytes mem IO_SK (4 * p.n) = sk →
    (useCtx = 1 → readBytes mem IO_CTX ctx.length = ctx) →
    ∃ mem',
      RunsExport slhDsaModule "slh_hmsg_init"
        ([pid, 0, IO_SK, IO_CTX, ctx.length, useCtx, 1].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (hmsgInitSignTrace pid ctx.length useCtx) ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      StreamHmsgInv pid r (Spec.block p sk 2) (Spec.block p sk 3) ctx useCtx [] mem'

  hmsg_init_verify : ∀ (pid : Nat), pid < 12 → ∀ (mem : Wasm.Mem)
    (sig pk ctx : Spec.Bytes) (useCtx : Nat),
    let p := paramOfId pid
    SlhConstantsOK mem → mem.size = 4 * 65536 →
    (useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255) →
    sig.length = p.sigBytes → pk.length = 2 * p.n →
    readBytes mem IO_SIG p.sigBytes = sig →
    readBytes mem IO_PK (2 * p.n) = pk →
    (useCtx = 1 → readBytes mem IO_CTX ctx.length = ctx) →
    ∃ mem' tr,
      RunsExport slhDsaModule "slh_hmsg_init"
        ([pid, IO_SIG, IO_PK, IO_CTX, ctx.length, useCtx, 0].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' tr ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      StreamHmsgInv pid (sig.take p.n) (Spec.block p pk 0) (Spec.block p pk 1) ctx useCtx [] mem'

  hmsg_final : ∀ (pid : Nat), pid < 12 → ∀ (mem : Wasm.Mem)
    (r pkSeed pkRoot ctx msg : Spec.Bytes) (useCtx : Nat),
    let p := paramOfId pid
    let fullMsg := if useCtx = 0 then msg else Spec.withContext msg ctx
    SlhConstantsOK mem → mem.size = 4 * 65536 →
    (useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255) →
    msg.length ≤ MAX_SAFE →
    StreamHmsgInv pid r pkSeed pkRoot ctx useCtx msg mem →
    ∃ mem',
      RunsExport slhDsaModule "slh_hmsg_final"
        ([pid].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (hmsgFinalTrace pid ctx.length useCtx msg.length) ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      HmsgDoneInv pid r (Spec.Hmsg p r pkSeed pkRoot fullMsg) mem'

  sign_finish : ∀ (pid : Nat), pid < 12 → ∀ (mem : Wasm.Mem)
    (sk rand fullMsg : Spec.Bytes),
    let p := paramOfId pid
    let r := Spec.PRFmsg p (Spec.block p sk 1) rand fullMsg
    let digest := Spec.Hmsg p r (Spec.block p sk 2) (Spec.block p sk 3) fullMsg
    SlhConstantsOK mem → mem.size = 4 * 65536 →
    sk.length = 4 * p.n → rand.length = p.n →
    HmsgDoneInv pid r digest mem →
    readBytes mem IO_SK (4 * p.n) = sk →
    ∃ mem',
      RunsExport slhDsaModule "slh_sign_finish"
        ([pid, IO_SK, IO_SIG].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (signFinishTrace pid) ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      readBytes mem' IO_SIG p.sigBytes = Spec.slhSignInternal p fullMsg sk rand

  verify_finish : ∀ (pid : Nat), pid < 12 → ∀ (mem : Wasm.Mem)
    (sig pk fullMsg : Spec.Bytes),
    let p := paramOfId pid
    let digest := Spec.Hmsg p (sig.take p.n) (Spec.block p pk 0) (Spec.block p pk 1) fullMsg
    SlhConstantsOK mem → mem.size = 4 * 65536 →
    sig.length = p.sigBytes → pk.length = 2 * p.n →
    HmsgDoneInv pid (sig.take p.n) digest mem →
    readBytes mem IO_SIG p.sigBytes = sig →
    readBytes mem IO_PK (2 * p.n) = pk →
    ∃ mem' tr,
      RunsExport slhDsaModule "slh_verify_finish"
        ([pid, IO_SIG, IO_PK].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [.i32 (if Spec.slhVerifyInternal p fullMsg sig pk then 1#32 else 0#32)] mem' tr ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536

  zero_scratch : ∀ (mem : Wasm.Mem),
    SlhConstantsOK mem → mem.size = 4 * 65536 →
    ∃ mem',
      RunsExport slhDsaModule "slh_zero_scratch" [] mem [] mem' zeroScratchTrace ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      ScratchZeroFull mem'

/-! ## 4. Module Boot & Parameter Table Verification -/

def paramNameOfId (pid : Nat) : String :=
  match pid with
  | 0  => "SLH-DSA-SHA2-128s"
  | 1  => "SLH-DSA-SHA2-128f"
  | 2  => "SLH-DSA-SHA2-192s"
  | 3  => "SLH-DSA-SHA2-192f"
  | 4  => "SLH-DSA-SHA2-256s"
  | 5  => "SLH-DSA-SHA2-256f"
  | 6  => "SLH-DSA-SHAKE-128s"
  | 7  => "SLH-DSA-SHAKE-128f"
  | 8  => "SLH-DSA-SHAKE-192s"
  | 9  => "SLH-DSA-SHAKE-192f"
  | 10 => "SLH-DSA-SHAKE-256s"
  | _  => "SLH-DSA-SHAKE-256f"

def paramFamilyStr (p : Spec.Params) : String :=
  match p.family with | .sha2 => "SHA2" | .shake => "SHAKE"

def paramObjFields (pid : Nat) : List (String × PVal) :=
  let p := paramOfId pid
  [ ("name", .str (paramNameOfId pid))
  , ("family", .str (paramFamilyStr p))
  , ("n", pNumOfNat p.n)
  , ("h", pNumOfNat p.h)
  , ("d", pNumOfNat p.d)
  , ("hp", pNumOfNat p.hp)
  , ("a", pNumOfNat p.a)
  , ("k", pNumOfNat p.k)
  , ("lgw", pNumOfNat 4)
  , ("w", pNumOfNat 16)
  , ("m", pNumOfNat p.m)
  , ("len1", pNumOfNat p.len1)
  , ("len2", pNumOfNat p.len2)
  , ("len", pNumOfNat p.len)
  , ("mdBytes", pNumOfNat p.mdBytes)
  , ("treeBytes", pNumOfNat p.treeBytes)
  , ("leafBytes", pNumOfNat p.leafBytes)
  , ("forsSignatureBytes", pNumOfNat p.forsSigBytes)
  , ("xmssSignatureBytes", pNumOfNat p.xmssSigBytes)
  , ("signatureBytes", pNumOfNat p.sigBytes)
  , ("publicKeyBytes", pNumOfNat (2 * p.n))
  , ("secretKeyBytes", pNumOfNat (4 * p.n)) ]

def paramObjVal (pid : Nat) : PVal := .obj (paramObjFields pid)

def parametersTableFields : List (String × PVal) :=
  (List.range 12).map (fun pid => (paramNameOfId pid, paramObjVal pid))

def parameterIdsFields : List (String × PVal) :=
  (List.range 12).map (fun pid => (paramNameOfId pid, pNumOfNat pid))

def parameterNamesArr : List PVal :=
  (List.range 12).map (fun pid => .str (paramNameOfId pid))

def prefixBindings : PEnv :=
  [ ("IO_END", pNumOfNat 197120)
  , ("IO_CTX", pNumOfNat 196864)
  , ("IO_RAND", pNumOfNat 196800)
  , ("IO_PK", pNumOfNat 196736)
  , ("IO_SK", pNumOfNat 196608)
  , ("IO_SIG", pNumOfNat 131072)
  , ("CHUNK_SIZE", pNumOfNat 65536)
  , ("IO_CHUNK", pNumOfNat 65536)
  , ("IO_BASE", pNumOfNat 65536)
  , ("EMPTY", .bytes [])
  , ("PARAMETER_IDS", .obj parameterIdsFields)
  , ("PARAMETERS", .obj parametersTableFields)
  , ("PARAMETER_NAMES", .arr parameterNamesArr)
  , ("SLH_DSA_SHAKE_256F", paramObjVal 11)
  , ("SLH_DSA_SHAKE_256S", paramObjVal 10)
  , ("SLH_DSA_SHAKE_192F", paramObjVal 9)
  , ("SLH_DSA_SHAKE_192S", paramObjVal 8)
  , ("SLH_DSA_SHAKE_128F", paramObjVal 7)
  , ("SLH_DSA_SHAKE_128S", paramObjVal 6)
  , ("SLH_DSA_SHA2_256F", paramObjVal 5)
  , ("SLH_DSA_SHA2_256S", paramObjVal 4)
  , ("SLH_DSA_SHA2_192F", paramObjVal 3)
  , ("SLH_DSA_SHA2_192S", paramObjVal 2)
  , ("SLH_DSA_SHA2_128F", paramObjVal 1)
  , ("SLH_DSA_SHA2_128S", paramObjVal 0)
  ]

def bootedGenv (wasmBytes : List (BitVec 8)) : PEnv :=
  [ ("memView", .memView)
  , ("wasmExports", .wasmExports)
  , ("wasmInstance", .wasmInstance)
  , ("wasmModule", .wasmMod slhDsaModule.stripNames)
  ] ++ prefixBindings ++ initialPubGlobals wasmBytes

def bootedState (rngTape : List (List (BitVec 8))) : PubState :=
  { wasmMod := some slhDsaModule.stripNames
    wasmMem := Wasm.initMem slhDsaModule
    rngTape := rngTape
    leak := [] }

def slhDsaWasmBitVecs : List (BitVec 8) :=
  (Wasm.Encode.encodeModule slhDsaModule).map UInt8.toBitVec

theorem slhDsaWasmBitVecs_roundtrip :
    Wasm.Decode.decodeModule (slhDsaWasmBitVecs.map UInt8.ofBitVec) =
      .ok slhDsaModule.stripNames := by
  have hmap : slhDsaWasmBitVecs.map UInt8.ofBitVec = Wasm.Encode.encodeModule slhDsaModule := by
    unfold slhDsaWasmBitVecs
    rw [List.map_map]
    have hcomp : UInt8.ofBitVec ∘ UInt8.toBitVec = id := by
      funext b; cases b; rfl
    rw [hcomp, List.map_id]
  rw [hmap]
  exact slhDsaModule_codec_roundtrip

private def PConstsTo (prog : PProgram) (genv : PEnv) (st : PubState) (cs : List PConst)
    (genv' : PEnv) (st' : PubState) : Prop :=
  ∃ f, evalPConsts prog f genv st cs = .ok (genv', st')

private theorem pconsts_nil {prog genv st} : PConstsTo prog genv st [] genv st :=
  ⟨0, rfl⟩

private theorem pconsts_cons {prog genv st c cs v st1 genv' st'}
    (h1 : PEvalTo prog genv genv st c.init (.val v st1))
    (h2 : PConstsTo prog (pEnvDecl genv c.name v) st1 cs genv' st') :
    PConstsTo prog genv st (c :: cs) genv' st' := by
  obtain ⟨f1, h1⟩ := h1
  obtain ⟨f2, h2⟩ := h2
  refine ⟨max f1 f2, ?_⟩
  simp only [evalPConsts, bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_max_left f1 f2) h1]
  exact evalPConsts_mono (Nat.le_max_right f1 f2) h2

private theorem peval_fields_nil {prog genv env st} :
    ∃ f, evalPFields prog genv f env st [] = .ok (.inl ([], st)) :=
  ⟨1, rfl⟩

private theorem peval_fields_cons {prog genv env st k e rest v kvs st1 st2}
    (h1 : PEvalTo prog genv env st e (.val v st1))
    (h2 : ∃ f, evalPFields prog genv f env st1 rest = .ok (.inl (kvs, st2))) :
    ∃ f, evalPFields prog genv f env st ((k, e) :: rest) = .ok (.inl ((k, v) :: kvs, st2)) := by
  obtain ⟨f1, h1⟩ := h1
  obtain ⟨f2, h2⟩ := h2
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalPFields, bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_max_left f1 f2) h1]; dsimp only
  rw [evalPFields_mono (Nat.le_max_right f1 f2) h2]

private theorem peval_obj {prog genv env st fs kvs st1}
    (h : ∃ f, evalPFields prog genv f env st fs = .ok (.inl (kvs, st1))) :
    PEvalTo prog genv env st (.obj fs) (.val (.obj kvs) st1) := by
  obtain ⟨f, h⟩ := h
  exact ⟨f + 1, by simp only [evalPExpr, bind, Except.bind]; rw [h]⟩

private theorem peval_arr {prog genv env st es vs st1}
    (h : ∃ f, evalPExprs prog genv f env st es = .ok (.inl (vs, st1))) :
    PEvalTo prog genv env st (.arr es) (.val (.arr vs) st1) := by
  obtain ⟨f, h⟩ := h
  exact ⟨f + 1, by simp only [evalPExpr, bind, Except.bind]; rw [h]⟩

private theorem peval_mcall_freeze {prog genv env st objExpr vExpr v st1 st2}
    (hobj : PEvalTo prog genv env st objExpr (.val .objectObj st1))
    (hv : PEvalTo prog genv env st1 vExpr (.val v st2)) :
    PEvalTo prog genv env st (.mcall objExpr "freeze" [vExpr]) (.val v st2) := by
  obtain ⟨f1, h1⟩ := hobj
  obtain ⟨f2, h2⟩ := peval_exprs_cons hv peval_exprs_nil
  refine ⟨max f1 f2 + 1, ?_⟩
  rw [evalPExpr]; dsimp only [bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_max_left f1 f2) h1]; dsimp only
  rw [evalPExprs_mono (Nat.le_max_right f1 f2) h2]; simp

private theorem evalPBinOp_div_nat {a b : Nat} (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) (hb0 : 0 < b) :
    evalPBinOp .div (pNumOfNat a) (pNumOfNat b) = .ok (.num (Float64.divNat a b)) := by
  unfold evalPBinOp pNumOfNat
  change (Except.bind (pAsSafeNat (Float64.ofSafeInt (Int.ofNat a))) fun x =>
    Except.bind (pAsSafeNat (Float64.ofSafeInt (Int.ofNat b))) fun y =>
      if y > 0 then .ok (PVal.num (Float64.divNat x y)) else .error (.rangeError "div by zero")) = _
  rw [pAsSafeNat_pNumOfNat ha, pAsSafeNat_pNumOfNat hb]
  simp [Except.bind, hb0]

private theorem evalPBinOp_shl_1_4 :
    evalPBinOp .shl (pNumOfNat 1) (pNumOfNat 4) = .ok (pNumOfNat 16) := by
  unfold evalPBinOp pNumOfNat pNumOfInt
  change (Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat 1))) fun x =>
    Except.bind (pAsSafeInt (Float64.ofSafeInt (Int.ofNat 4))) fun y =>
      .ok (PVal.num (Float64.ofSafeInt (ecmaShl x y)))) = _
  rw [pAsSafeInt_pNumOfNat (by decide), pAsSafeInt_pNumOfNat (by decide)]
  dsimp only [Except.bind]
  have hshl : ecmaShl (Int.ofNat 1) (Int.ofNat 4) = Int.ofNat 16 := by decide
  rw [hshl]

private theorem peval_mcall_floor_divNat {prog genv env st objExpr aExpr bExpr a b st1 st2 st3}
    (hobj : PEvalTo prog genv env st objExpr (.val .mathObj st1))
    (haE : PEvalTo prog genv env st1 aExpr (.val (pNumOfNat a) st2))
    (hbE : PEvalTo prog genv env st2 bExpr (.val (pNumOfNat b) st3))
    (ha : a ≤ MAX_SAFE) (hb0 : 0 < b) (hb : b ≤ MAX_SAFE) :
    PEvalTo prog genv env st (.mcall objExpr "floor" [.binop .div aExpr bExpr])
      (.val (pNumOfNat (a / b)) st3) := by
  have hdiv : PEvalTo prog genv env st1 (.binop .div aExpr bExpr) (.val (.num (Float64.divNat a b)) st3) :=
    peval_binop (by decide) (by decide) haE hbE (evalPBinOp_div_nat ha hb hb0)
  obtain ⟨f1, h1⟩ := hobj
  obtain ⟨f2, h2⟩ := peval_exprs_cons hdiv peval_exprs_nil
  refine ⟨max f1 f2 + 1, ?_⟩
  rw [evalPExpr]; dsimp only [bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_max_left f1 f2) h1]; dsimp only
  rw [evalPExprs_mono (Nat.le_max_right f1 f2) h2]; simp only
  rw [Float64.floor_divNat_exact a b ha hb0 hb]
  dsimp only
  unfold pCheckSafeInt pNumOfNat
  have hle : (Int.ofNat (a / b)).natAbs ≤ MAX_SAFE := Nat.le_trans (Nat.div_le_self a b) ha
  simp only [hle, ↓reduceIte]

private theorem peval_mcall_clz32 {prog genv env st objExpr aExpr a st1 st2}
    (hobj : PEvalTo prog genv env st objExpr (.val .mathObj st1))
    (haE : PEvalTo prog genv env st1 aExpr (.val (pNumOfNat a) st2))
    (ha : a ≤ MAX_SAFE) :
    PEvalTo prog genv env st (.mcall objExpr "clz32" [aExpr])
      (.val (pNumOfNat (ecmaClz32 (Int.ofNat a))) st2) := by
  obtain ⟨f1, h1⟩ := hobj
  obtain ⟨f2, h2⟩ := peval_exprs_cons haE peval_exprs_nil
  refine ⟨max f1 f2 + 1, ?_⟩
  rw [evalPExpr]; dsimp only [bind, Except.bind]
  rw [evalPExpr_mono (Nat.le_max_left f1 f2) h1]; dsimp only
  rw [evalPExprs_mono (Nat.le_max_right f1 f2) h2]; simp only [pNumOfNat]
  rw [pAsSafeInt_pNumOfNat ha]

private theorem peval_newUint8Array_nat {prog genv env st e n st1}
    (he : PEvalTo prog genv env st e (.val (pNumOfNat n) st1)) (hn : n ≤ MAX_SAFE) :
    PEvalTo prog genv env st (.newUint8Array e) (.val (.bytes (List.replicate n 0#8)) st1) := by
  obtain ⟨f, h⟩ := he
  refine ⟨f + 1, ?_⟩
  simp only [evalPExpr, bind, Except.bind]
  rw [h]; dsimp only [pNumOfNat]
  rw [pAsSafeNat_pNumOfNat hn]

private theorem peval_newUint8Array_buf {prog genv env st e st1}
    (he : PEvalTo prog genv env st e (.val .wasmMemBuffer st1)) :
    PEvalTo prog genv env st (.newUint8Array e) (.val .memView st1) := by
  obtain ⟨f, h⟩ := he
  exact ⟨f + 1, by simp only [evalPExpr, bind, Except.bind]; rw [h]⟩

private theorem peval_newWasmModule {prog genv env st e bs mod st1}
    (he : PEvalTo prog genv env st e (.val (.bytes bs) st1))
    (hdec : Wasm.Decode.decodeModule (bs.map UInt8.ofBitVec) = .ok mod) :
    PEvalTo prog genv env st (.newWasmModule e) (.val (.wasmMod mod) st1) := by
  obtain ⟨f, h⟩ := he
  exact ⟨f + 1, by simp only [evalPExpr, bind, Except.bind]; rw [h]; simp [hdec]⟩

private theorem peval_newWasmInstance {prog genv env st e mod st1}
    (he : PEvalTo prog genv env st e (.val (.wasmMod mod) st1)) :
    PEvalTo prog genv env st (.newWasmInstance e)
      (.val .wasmInstance { st1 with wasmMod := some mod, wasmMem := Wasm.initMem mod }) := by
  obtain ⟨f, h⟩ := he
  exact ⟨f + 1, by simp only [evalPExpr, bind, Except.bind]; rw [h]⟩

private theorem peval_prop_wasmExports {prog genv env st e st1}
    (he : PEvalTo prog genv env st e (.val .wasmInstance st1)) :
    PEvalTo prog genv env st (.prop e "exports") (.val .wasmExports st1) := by
  obtain ⟨f, h⟩ := he
  exact ⟨f + 1, by simp only [evalPExpr, bind, Except.bind]; rw [h]; rfl⟩

private theorem peval_prop_wasmMemory {prog genv env st e st1}
    (he : PEvalTo prog genv env st e (.val .wasmExports st1)) :
    PEvalTo prog genv env st (.prop e "memory") (.val .wasmMemory st1) := by
  obtain ⟨f, h⟩ := he
  exact ⟨f + 1, by simp only [evalPExpr, bind, Except.bind]; rw [h]; rfl⟩

private theorem peval_prop_wasmMemBuffer {prog genv env st e st1}
    (he : PEvalTo prog genv env st e (.val .wasmMemory st1)) :
    PEvalTo prog genv env st (.prop e "buffer") (.val .wasmMemBuffer st1) := by
  obtain ⟨f, h⟩ := he
  exact ⟨f + 1, by simp only [evalPExpr, bind, Except.bind]; rw [h]; rfl⟩

private theorem msbPos_eq_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    Float64.msbPos n = k := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hlo
  have h1 := Float64.two_pow_msbPos_le hn
  have h2 := Float64.lt_two_pow_msbPos_succ hn
  rcases Nat.lt_trichotomy (Float64.msbPos n) k with hlt | heq | hgt
  · have : 2 ^ (Float64.msbPos n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlt
    omega
  · exact heq
  · have : 2 ^ (k + 1) ≤ 2 ^ Float64.msbPos n := Nat.pow_le_pow_right (by decide) hgt
    omega

private theorem ecmaClz32_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) (hk : k ≤ 31) :
    ecmaClz32 (Int.ofNat n) = 31 - k := by
  have hlt32 : n < 2 ^ 32 := Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
  have hpos : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hlo
  unfold ecmaClz32
  rw [ecmaToUint32_ofNat n hlt32]
  have hne : (n == 0) = false := by simp [Nat.ne_of_gt hpos]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, msbPos_eq_of_bounds hlo hhi]

private theorem buildParameters_clz : ∀ (pid : Nat), pid < 12 →
    (31 - ecmaClz32 (Int.ofNat ((paramOfId pid).len1 * 15))) / 4 + 1 = (paramOfId pid).len2 ∧
    ecmaClz32 (Int.ofNat ((paramOfId pid).len1 * 15)) ≤ 31
  | 0, _ | 1, _ | 6, _ | 7, _ => by
      have h : ecmaClz32 (Int.ofNat 480) = 23 :=
        ecmaClz32_of_bounds (k := 8) (by decide) (by decide) (by decide)
      change (31 - ecmaClz32 (Int.ofNat 480)) / 4 + 1 = 3 ∧ ecmaClz32 (Int.ofNat 480) ≤ 31
      rw [h]; decide
  | 2, _ | 3, _ | 8, _ | 9, _ => by
      have h : ecmaClz32 (Int.ofNat 720) = 22 :=
        ecmaClz32_of_bounds (k := 9) (by decide) (by decide) (by decide)
      change (31 - ecmaClz32 (Int.ofNat 720)) / 4 + 1 = 3 ∧ ecmaClz32 (Int.ofNat 720) ≤ 31
      rw [h]; decide
  | 4, _ | 5, _ | 10, _ | 11, _ => by
      have h : ecmaClz32 (Int.ofNat 960) = 22 :=
        ecmaClz32_of_bounds (k := 9) (by decide) (by decide) (by decide)
      change (31 - ecmaClz32 (Int.ofNat 960)) / 4 + 1 = 3 ∧ ecmaClz32 (Int.ofNat 960) ≤ 31
      rw [h]; decide
  | _ + 12, h => by omega

private theorem buildParameters_rest : ∀ (pid : Nat), pid < 12 →
    (paramOfId pid).n ≤ MAX_SAFE ∧ (paramOfId pid).h ≤ MAX_SAFE ∧ (paramOfId pid).d ≤ MAX_SAFE ∧
    0 < (paramOfId pid).d ∧ (paramOfId pid).a ≤ MAX_SAFE ∧ (paramOfId pid).k ≤ MAX_SAFE ∧
    (paramOfId pid).m ≤ MAX_SAFE ∧ (paramOfId pid).h / (paramOfId pid).d = (paramOfId pid).hp ∧
    (8 * (paramOfId pid).n + 4 - 1) / 4 = (paramOfId pid).len1 ∧
    (paramOfId pid).len1 + (paramOfId pid).len2 = (paramOfId pid).len ∧
    ((paramOfId pid).k * (paramOfId pid).a + 7) / 8 = (paramOfId pid).mdBytes ∧
    ((paramOfId pid).h - (paramOfId pid).hp + 7) / 8 = (paramOfId pid).treeBytes ∧
    (paramOfId pid).hp ≤ (paramOfId pid).h ∧
    ((paramOfId pid).hp + 7) / 8 = (paramOfId pid).leafBytes ∧
    (paramOfId pid).k * (1 + (paramOfId pid).a) * (paramOfId pid).n = (paramOfId pid).forsSigBytes ∧
    ((paramOfId pid).len + (paramOfId pid).hp) * (paramOfId pid).n = (paramOfId pid).xmssSigBytes ∧
    (1 + (paramOfId pid).k * (1 + (paramOfId pid).a) + (paramOfId pid).h +
      (paramOfId pid).d * (paramOfId pid).len) * (paramOfId pid).n = (paramOfId pid).sigBytes ∧
    (paramOfId pid).sigBytes ≤ MAX_SAFE ∧
    (paramOfId pid).forsSigBytes ≤ MAX_SAFE ∧
    (paramOfId pid).xmssSigBytes ≤ MAX_SAFE
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => by decide
  | _ + 12, h => by omega

private theorem paramOfId_small_bounds : ∀ (pid : Nat), pid < 12 →
    (paramOfId pid).n ≤ 32 ∧ (paramOfId pid).len1 ≤ 64 ∧
    (paramOfId pid).k ≤ 35 ∧ (paramOfId pid).a ≤ 14 ∧
    (paramOfId pid).d ≤ 22 ∧ (paramOfId pid).len ≤ 67
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => by decide
  | _ + 12, h => by omega

private theorem buildParameters_arith_ok (pid : Nat) (hpid : pid < 12) :
    let p := paramOfId pid
    p.n ≤ MAX_SAFE ∧ p.h ≤ MAX_SAFE ∧ p.d ≤ MAX_SAFE ∧ 0 < p.d ∧
    p.a ≤ MAX_SAFE ∧ p.k ≤ MAX_SAFE ∧ p.m ≤ MAX_SAFE ∧
    p.h / p.d = p.hp ∧
    (8 * p.n + 4 - 1) / 4 = p.len1 ∧
    (31 - ecmaClz32 (Int.ofNat (p.len1 * 15))) / 4 + 1 = p.len2 ∧
    ecmaClz32 (Int.ofNat (p.len1 * 15)) ≤ 31 ∧
    p.len1 + p.len2 = p.len ∧
    (p.k * p.a + 7) / 8 = p.mdBytes ∧
    (p.h - p.hp + 7) / 8 = p.treeBytes ∧
    p.hp ≤ p.h ∧
    (p.hp + 7) / 8 = p.leafBytes ∧
    p.k * (1 + p.a) * p.n = p.forsSigBytes ∧
    (p.len + p.hp) * p.n = p.xmssSigBytes ∧
    (1 + p.k * (1 + p.a) + p.h + p.d * p.len) * p.n = p.sigBytes ∧
    p.sigBytes ≤ MAX_SAFE ∧
    p.forsSigBytes ≤ MAX_SAFE ∧
    p.xmssSigBytes ≤ MAX_SAFE := by
  intro p
  obtain ⟨hclz1, hclz2⟩ := buildParameters_clz pid hpid
  have hrest := buildParameters_rest pid hpid
  exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2.1,
    hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1, hclz1, hclz2,
    hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.1,
    hrest.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem buildParameters_verified (genv : PEnv)
    (hMath : pEnvLookup genv "Math" = some .mathObj) (st : PubState) (pid : Nat) (hpid : pid < 12) :
    let p := paramOfId pid
    PRunsTo publicDistProgram genv "buildParameters"
      [.str (paramNameOfId pid), .str (paramFamilyStr p),
       pNumOfNat p.n, pNumOfNat p.h, pNumOfNat p.d, pNumOfNat p.a, pNumOfNat p.k, pNumOfNat p.m]
      st (.val (paramObjVal pid) st) := by
  dsimp only
  obtain ⟨hn, hh, hd, hd0, ha, hk, hm, hhp, hlen1, hlen2, hclz, hlen, hmd, htree, hhple, hleaf,
          hfors, hxmss, hsig, hsigM, hforsM, hxmssM⟩ := buildParameters_arith_ok pid hpid
  have hMS : 4 ≤ MAX_SAFE ∧ 16 ≤ MAX_SAFE ∧ 8 ≤ MAX_SAFE ∧ 1 ≤ MAX_SAFE ∧
             31 ≤ MAX_SAFE ∧ 15 ≤ MAX_SAFE ∧ 7 ≤ MAX_SAFE ∧ 2 ≤ MAX_SAFE := by decide
  have hMSv : MAX_SAFE = 9007199254740991 := rfl
  obtain ⟨hnb, hlen1b, hkb, hab, hdb, hlenb⟩ := paramOfId_small_bounds pid hpid
  have h8n : 8 * (paramOfId pid).n ≤ MAX_SAFE := by omega
  have hlen1M : (paramOfId pid).len1 ≤ MAX_SAFE := by omega
  have hlen1_15 : (paramOfId pid).len1 * 15 ≤ MAX_SAFE := by omega
  have hlen2M : (paramOfId pid).len2 ≤ MAX_SAFE := by omega
  have hlenM : (paramOfId pid).len ≤ MAX_SAFE := by omega
  have hhpM : (paramOfId pid).hp ≤ MAX_SAFE := by omega
  have hh_sm : (paramOfId pid).h ≤ 68 := by
    match pid with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | 6 => decide | 7 => decide | 8 => decide | 9 => decide | 10 => decide | 11 => decide
    | _ + 12 => omega
  have hka_sm : (paramOfId pid).k * (paramOfId pid).a ≤ 35 * 14 := Nat.mul_le_mul hkb hab
  have hk1a_sm : (paramOfId pid).k * (1 + (paramOfId pid).a) ≤ 35 * 15 := Nat.mul_le_mul hkb (by omega)
  have hdlen_sm : (paramOfId pid).d * (paramOfId pid).len ≤ 22 * 67 := Nat.mul_le_mul hdb hlenb
  have hkaM : (paramOfId pid).k * (paramOfId pid).a ≤ MAX_SAFE := by omega
  have h1aM : 1 + (paramOfId pid).a ≤ MAX_SAFE := by omega
  have hk1aM : (paramOfId pid).k * (1 + (paramOfId pid).a) ≤ MAX_SAFE := by omega
  have hdlenM : (paramOfId pid).d * (paramOfId pid).len ≤ MAX_SAFE := by omega
  let e0 : PEnv :=
    pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl genv
      "name" (.str (paramNameOfId pid))) "family" (.str (paramFamilyStr (paramOfId pid))))
      "n" (pNumOfNat (paramOfId pid).n)) "h" (pNumOfNat (paramOfId pid).h)) "d" (pNumOfNat (paramOfId pid).d))
      "a" (pNumOfNat (paramOfId pid).a)) "k" (pNumOfNat (paramOfId pid).k)) "m" (pNumOfNat (paramOfId pid).m)
  let e1  := pEnvDecl e0  "lgw" (pNumOfNat 4)
  let e2  := pEnvDecl e1  "w" (pNumOfNat 16)
  let e3  := pEnvDecl e2  "hp" (pNumOfNat (paramOfId pid).hp)
  let e4  := pEnvDecl e3  "len1" (pNumOfNat (paramOfId pid).len1)
  let e5  := pEnvDecl e4  "len2" (pNumOfNat (paramOfId pid).len2)
  let e6  := pEnvDecl e5  "len" (pNumOfNat (paramOfId pid).len)
  let e7  := pEnvDecl e6  "mdBytes" (pNumOfNat (paramOfId pid).mdBytes)
  let e8  := pEnvDecl e7  "treeBytes" (pNumOfNat (paramOfId pid).treeBytes)
  let e9  := pEnvDecl e8  "leafBytes" (pNumOfNat (paramOfId pid).leafBytes)
  let e10 := pEnvDecl e9  "forsSignatureBytes" (pNumOfNat (paramOfId pid).forsSigBytes)
  let e11 := pEnvDecl e10 "xmssSignatureBytes" (pNumOfNat (paramOfId pid).xmssSigBytes)
  let e12 := pEnvDecl e11 "signatureBytes" (pNumOfNat (paramOfId pid).sigBytes)
  let e13 := pEnvDecl e12 "publicKeyBytes" (pNumOfNat (2 * (paramOfId pid).n))
  let e14 := pEnvDecl e13 "secretKeyBytes" (pNumOfNat (4 * (paramOfId pid).n))
  have hm0 : pEnvLookup e0 "Math" = some .mathObj := by simpa [e0, pEnvDecl, pEnvLookup] using hMath
  have hm2 : pEnvLookup e2 "Math" = some .mathObj := by simpa [e2, e1, pEnvDecl, pEnvLookup] using hm0
  have hm3 : pEnvLookup e3 "Math" = some .mathObj := by simpa [e3, pEnvDecl, pEnvLookup] using hm2
  have hm4 : pEnvLookup e4 "Math" = some .mathObj := by simpa [e4, pEnvDecl, pEnvLookup] using hm3
  have hm6 : pEnvLookup e6 "Math" = some .mathObj := by simpa [e6, e5, pEnvDecl, pEnvLookup] using hm4
  have hm7 : pEnvLookup e7 "Math" = some .mathObj := by simpa [e7, pEnvDecl, pEnvLookup] using hm6
  have hm8 : pEnvLookup e8 "Math" = some .mathObj := by simpa [e8, pEnvDecl, pEnvLookup] using hm7
  apply pruns_of_body (fn := fn_buildParameters) (env0 := e0) (st1 := st)
    (bodyRes := .ret (paramObjVal pid) st) rfl ⟨10, rfl⟩ _ rfl
  unfold fn_buildParameters; dsimp only
  -- 1. lgw = 4
  apply peval_stmts_cons_next (env1 := e1) (st1 := st) (pexec_decl peval_num)
  -- 2. w = 1 << lgw
  apply peval_stmts_cons_next (env1 := e2) (st1 := st)
  · apply pexec_decl
    exact peval_binop (by decide) (by decide) peval_num (peval_var rfl) evalPBinOp_shl_1_4
  -- 3. hp = Math.floor(h / d)
  apply peval_stmts_cons_next (env1 := e3) (st1 := st)
  · apply pexec_decl; rw [← hhp]
    exact peval_mcall_floor_divNat (peval_var hm2) (peval_var rfl) (peval_var rfl) hh hd0 hd
  -- 4. len1 = Math.floor((8 * n + lgw - 1) / lgw)
  apply peval_stmts_cons_next (env1 := e4) (st1 := st)
  · apply pexec_decl; rw [← hlen1]
    refine peval_mcall_floor_divNat (peval_var hm3) ?_ (peval_var rfl) (by omega) (by decide) hMS.1
    refine peval_binop (by decide) (by decide) ?_ peval_num (evalPBinOp_sub_nat (by omega) hMS.2.2.2.1 (by omega))
    refine peval_binop (by decide) (by decide) ?_ (peval_var rfl) (evalPBinOp_add_nat h8n hMS.1 (by omega))
    exact peval_binop (by decide) (by decide) peval_num (peval_var rfl) (evalPBinOp_mul_nat hMS.2.2.1 hn h8n)
  -- 5. len2 = Math.floor((31 - Math.clz32(len1 * (w - 1))) / lgw) + 1
  apply peval_stmts_cons_next (env1 := e5) (st1 := st)
  · apply pexec_decl; rw [← hlen2]
    refine peval_binop (by decide) (by decide) ?_ peval_num (evalPBinOp_add_nat (by omega) hMS.2.2.2.1 (by omega))
    refine peval_mcall_floor_divNat (peval_var hm4) ?_ (peval_var rfl) (by omega) (by decide) hMS.1
    refine peval_binop (by decide) (by decide) peval_num ?_ (evalPBinOp_sub_nat hMS.2.2.2.2.1 (by omega) hclz)
    refine peval_mcall_clz32 (peval_var hm4) ?_ hlen1_15
    refine peval_binop (by decide) (by decide) (peval_var rfl) ?_ (evalPBinOp_mul_nat hlen1M hMS.2.2.2.2.2.1 hlen1_15)
    exact peval_binop (by decide) (by decide) (peval_var rfl) peval_num (evalPBinOp_sub_nat hMS.2.1 hMS.2.2.2.1 (by decide))
  -- 6. len = len1 + len2
  apply peval_stmts_cons_next (env1 := e6) (st1 := st)
  · apply pexec_decl; rw [← hlen]
    exact peval_binop (by decide) (by decide) (peval_var rfl) (peval_var rfl) (evalPBinOp_add_nat hlen1M hlen2M (by omega))
  -- 7. mdBytes = Math.floor((k * a + 7) / 8)
  apply peval_stmts_cons_next (env1 := e7) (st1 := st)
  · apply pexec_decl; rw [← hmd]
    refine peval_mcall_floor_divNat (peval_var hm6) ?_ peval_num (by omega) (by decide) hMS.2.2.1
    refine peval_binop (by decide) (by decide) ?_ peval_num (evalPBinOp_add_nat hkaM hMS.2.2.2.2.2.2.1 (by omega))
    exact peval_binop (by decide) (by decide) (peval_var rfl) (peval_var rfl) (evalPBinOp_mul_nat hk ha hkaM)
  -- 8. treeBytes = Math.floor((h - hp + 7) / 8)
  apply peval_stmts_cons_next (env1 := e8) (st1 := st)
  · apply pexec_decl; rw [← htree]
    refine peval_mcall_floor_divNat (peval_var hm7) ?_ peval_num (by omega) (by decide) hMS.2.2.1
    refine peval_binop (by decide) (by decide) ?_ peval_num (evalPBinOp_add_nat (by omega) hMS.2.2.2.2.2.2.1 (by omega))
    exact peval_binop (by decide) (by decide) (peval_var rfl) (peval_var rfl) (evalPBinOp_sub_nat hh hhpM hhple)
  -- 9. leafBytes = Math.floor((hp + 7) / 8)
  apply peval_stmts_cons_next (env1 := e9) (st1 := st)
  · apply pexec_decl; rw [← hleaf]
    refine peval_mcall_floor_divNat (peval_var hm8) ?_ peval_num (by omega) (by decide) hMS.2.2.1
    exact peval_binop (by decide) (by decide) (peval_var rfl) peval_num (evalPBinOp_add_nat hhpM hMS.2.2.2.2.2.2.1 (by omega))
  -- 10. forsSignatureBytes = k * (1 + a) * n
  apply peval_stmts_cons_next (env1 := e10) (st1 := st)
  · apply pexec_decl; rw [← hfors]
    refine peval_binop (by decide) (by decide) ?_ (peval_var rfl) (evalPBinOp_mul_nat hk1aM hn (by omega))
    refine peval_binop (by decide) (by decide) (peval_var rfl) ?_ (evalPBinOp_mul_nat hk h1aM hk1aM)
    exact peval_binop (by decide) (by decide) peval_num (peval_var rfl) (evalPBinOp_add_nat hMS.2.2.2.1 ha h1aM)
  -- 11. xmssSignatureBytes = (len + hp) * n
  apply peval_stmts_cons_next (env1 := e11) (st1 := st)
  · apply pexec_decl; rw [← hxmss]
    refine peval_binop (by decide) (by decide) ?_ (peval_var rfl) (evalPBinOp_mul_nat (by omega) hn (by omega))
    exact peval_binop (by decide) (by decide) (peval_var rfl) (peval_var rfl) (evalPBinOp_add_nat hlenM hhpM (by omega))
  -- 12. signatureBytes = (1 + k * (1 + a) + h + d * len) * n
  apply peval_stmts_cons_next (env1 := e12) (st1 := st)
  · apply pexec_decl; rw [← hsig]
    refine peval_binop (by decide) (by decide) ?_ (peval_var rfl) (evalPBinOp_mul_nat (by omega) hn (by omega))
    refine peval_binop (st1 := st) (by decide) (by decide) ?_ ?_ (evalPBinOp_add_nat (by omega) hdlenM (by omega))
    · refine peval_binop (by decide) (by decide) ?_ (peval_var rfl) (evalPBinOp_add_nat (by omega) hh (by omega))
      refine peval_binop (by decide) (by decide) peval_num ?_ (evalPBinOp_add_nat hMS.2.2.2.1 hk1aM (by omega))
      refine peval_binop (by decide) (by decide) (peval_var rfl) ?_ (evalPBinOp_mul_nat hk h1aM hk1aM)
      exact peval_binop (by decide) (by decide) peval_num (peval_var rfl) (evalPBinOp_add_nat hMS.2.2.2.1 ha h1aM)
    · exact peval_binop (by decide) (by decide) (peval_var rfl) (peval_var rfl) (evalPBinOp_mul_nat hd hlenM hdlenM)
  -- 13. publicKeyBytes = 2 * n
  apply peval_stmts_cons_next (env1 := e13) (st1 := st)
  · apply pexec_decl
    exact peval_binop (by decide) (by decide) peval_num (peval_var rfl) (evalPBinOp_mul_nat hMS.2.2.2.2.2.2.2 hn (by omega))
  -- 14. secretKeyBytes = 4 * n
  apply peval_stmts_cons_next (env1 := e14) (st1 := st)
  · apply pexec_decl
    exact peval_binop (by decide) (by decide) peval_num (peval_var rfl) (evalPBinOp_mul_nat hMS.1 hn (by omega))
  -- 15. return object
  apply peval_stmts_cons_ret
  apply pexec_ret
  apply peval_obj
  repeat (apply peval_fields_cons (peval_var rfl))
  exact peval_fields_nil

private theorem eval_frozen_buildParams (genv : PEnv)
    (hObj : pEnvLookup genv "Object" = some .objectObj)
    (hMath : pEnvLookup genv "Math" = some .mathObj)
    (st : PubState) (pid : Nat) (hpid : pid < 12) :
    let p := paramOfId pid
    PEvalTo publicDistProgram genv genv st
      (.mcall (.var "Object") "freeze"
        [.call "buildParameters"
          [.str (paramNameOfId pid), .str (paramFamilyStr p),
           .num p.n, .num p.h, .num p.d, .num p.a, .num p.k, .num p.m]])
      (.val (paramObjVal pid) st) := by
  apply peval_mcall_freeze (peval_var hObj)
  refine peval_call_user (by decide) (by decide) ?_ (buildParameters_verified genv hMath st pid hpid)
  exact peval_exprs_cons peval_str (peval_exprs_cons peval_str
    (peval_exprs_cons peval_num (peval_exprs_cons peval_num
    (peval_exprs_cons peval_num (peval_exprs_cons peval_num
    (peval_exprs_cons peval_num (peval_exprs_cons peval_num peval_exprs_nil)))))))

theorem publicDist_boots (rngTape : List (List (BitVec 8))) :
    PBootsTo publicDistProgram slhDsaWasmBitVecs rngTape
      (bootedGenv slhDsaWasmBitVecs) (bootedState rngTape) ∧
    PubStateOK (bootedState rngTape) := by
  have hok : PubStateOK (bootedState rngTape) := by
    dsimp only [PubStateOK, bootedState]
    exact ⟨rfl, initMem_slhDsa_pubMemInv⟩
  refine ⟨?_, hok⟩
  unfold PBootsTo bootPublicProgram
  suffices h : PConstsTo publicDistProgram (initialPubGlobals slhDsaWasmBitVecs)
      (emptyPubState rngTape) publicDistProgram.consts
      (bootedGenv slhDsaWasmBitVecs) (bootedState rngTape) from h
  unfold publicDistProgram; dsimp only
  -- 1..12: SLH_DSA_* parameter objects
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 0 (by decide))
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 1 (by decide))
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 2 (by decide))
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 3 (by decide))
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 4 (by decide))
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 5 (by decide))
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 6 (by decide))
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 7 (by decide))
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 8 (by decide))
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 9 (by decide))
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 10 (by decide))
  apply pconsts_cons (eval_frozen_buildParams _ rfl rfl _ 11 (by decide))
  -- 13: PARAMETER_NAMES
  apply pconsts_cons (v := .arr parameterNamesArr)
  · apply peval_mcall_freeze (peval_var rfl)
    apply peval_arr
    repeat (apply peval_exprs_cons peval_str)
    exact peval_exprs_nil
  -- 14: PARAMETERS
  apply pconsts_cons (v := .obj parametersTableFields)
  · apply peval_mcall_freeze (peval_var rfl)
    apply peval_obj
    repeat (apply peval_fields_cons (peval_var rfl))
    exact peval_fields_nil
  -- 15: PARAMETER_IDS
  apply pconsts_cons (v := .obj parameterIdsFields)
  · apply peval_mcall_freeze (peval_var rfl)
    apply peval_obj
    repeat (apply peval_fields_cons peval_num)
    exact peval_fields_nil
  -- 16: EMPTY
  apply pconsts_cons (v := .bytes [])
  · exact peval_newUint8Array_nat peval_num (by decide)
  -- 17..25: IO constants
  apply pconsts_cons peval_num
  apply pconsts_cons peval_num
  apply pconsts_cons peval_num
  apply pconsts_cons peval_num
  apply pconsts_cons peval_num
  apply pconsts_cons peval_num
  apply pconsts_cons peval_num
  apply pconsts_cons peval_num
  apply pconsts_cons peval_num
  -- 26: wasmModule
  apply pconsts_cons (v := .wasmMod slhDsaModule.stripNames)
  · exact peval_newWasmModule (peval_var rfl) slhDsaWasmBitVecs_roundtrip
  -- 27: wasmInstance
  apply pconsts_cons (v := .wasmInstance)
    (st1 := { emptyPubState rngTape with
      wasmMod := some slhDsaModule.stripNames,
      wasmMem := Wasm.initMem slhDsaModule.stripNames })
  · exact peval_newWasmInstance (peval_var rfl)
  -- 28: wasmExports
  apply pconsts_cons (v := .wasmExports)
  · exact peval_prop_wasmExports (peval_var rfl)
  -- 29: memView
  apply pconsts_cons (v := .memView)
  · exact peval_newUint8Array_buf (peval_prop_wasmMemBuffer (peval_prop_wasmMemory (peval_var rfl)))
  -- Done
  rw [initMem_stripNames]
  exact pconsts_nil

theorem parametersTable_get (pid : Nat) (hpid : pid < 12) :
    pObjGet parametersTableFields (paramNameOfId pid) = some (paramObjVal pid) := by
  match pid with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | _ + 12 => omega

theorem parameterIds_get (pid : Nat) (hpid : pid < 12) :
    pObjGet parameterIdsFields (paramNameOfId pid) = some (pNumOfNat pid) := by
  match pid with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | _ + 12 => omega

theorem paramObjFields_n (pid : Nat) : pObjGet (paramObjFields pid) "n" = some (pNumOfNat (paramOfId pid).n) := rfl
theorem paramObjFields_sigBytes (pid : Nat) : pObjGet (paramObjFields pid) "signatureBytes" = some (pNumOfNat (paramOfId pid).sigBytes) := rfl
theorem paramObjFields_pkBytes (pid : Nat) : pObjGet (paramObjFields pid) "publicKeyBytes" = some (pNumOfNat (2 * (paramOfId pid).n)) := rfl
theorem paramObjFields_skBytes (pid : Nat) : pObjGet (paramObjFields pid) "secretKeyBytes" = some (pNumOfNat (4 * (paramOfId pid).n)) := rfl

theorem paramOfId_bounds {pid : Nat} (hpid : pid < 12) :
    16 ≤ (paramOfId pid).n ∧ (paramOfId pid).n ≤ 32 ∧ (paramOfId pid).sigBytes ≤ 65536 := by
  match pid with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
  | 6 => decide | 7 => decide | 8 => decide | 9 => decide | 10 => decide | 11 => decide
  | _ + 12 => omega

/-! ## 5. getParameters and assertBytes Theorems -/

theorem bootedGenv_Object (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "Object" = some .objectObj := rfl
theorem bootedGenv_PARAMETERS (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "PARAMETERS" = some (.obj parametersTableFields) := rfl
theorem bootedGenv_PARAMETER_IDS (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "PARAMETER_IDS" = some (.obj parameterIdsFields) := rfl
theorem bootedGenv_EMPTY (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "EMPTY" = some (.bytes []) := rfl
theorem bootedGenv_memView (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "memView" = some .memView := rfl
theorem bootedGenv_wasmExports (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "wasmExports" = some .wasmExports := rfl
theorem bootedGenv_IO_BASE (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "IO_BASE" = some (pNumOfNat IO_BASE) := rfl
theorem bootedGenv_IO_CHUNK (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "IO_CHUNK" = some (pNumOfNat IO_CHUNK) := rfl
theorem bootedGenv_CHUNK_SIZE (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "CHUNK_SIZE" = some (pNumOfNat CHUNK_SIZE) := rfl
theorem bootedGenv_IO_SIG (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "IO_SIG" = some (pNumOfNat IO_SIG) := rfl
theorem bootedGenv_IO_SK (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "IO_SK" = some (pNumOfNat IO_SK) := rfl
theorem bootedGenv_IO_PK (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "IO_PK" = some (pNumOfNat IO_PK) := rfl
theorem bootedGenv_IO_RAND (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "IO_RAND" = some (pNumOfNat IO_RAND) := rfl
theorem bootedGenv_IO_CTX (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "IO_CTX" = some (pNumOfNat IO_CTX) := rfl
theorem bootedGenv_IO_END (wb : List (BitVec 8)) : pEnvLookup (bootedGenv wb) "IO_END" = some (pNumOfNat IO_END) := rfl

theorem getParameters_valid (wb : List (BitVec 8)) (st : PubState) (pid : Nat) (hpid : pid < 12) :
    PRunsTo publicDistProgram (bootedGenv wb) "getParameters" [.str (paramNameOfId pid)] st
      (.val (paramObjVal pid) st) := by
  let env0 := pEnvDecl (bootedGenv wb) "name" (.str (paramNameOfId pid))
  have lkObj : pEnvLookup env0 "Object" = some .objectObj := by
    rw [pEnvLookup_decl_other _ _ _ _ (by decide)]; exact bootedGenv_Object wb
  have lkPar : pEnvLookup env0 "PARAMETERS" = some (.obj parametersTableFields) := by
    rw [pEnvLookup_decl_other _ _ _ _ (by decide)]; exact bootedGenv_PARAMETERS wb
  have lkName : pEnvLookup env0 "name" = some (.str (paramNameOfId pid)) :=
    pEnvLookup_decl_same _ _ _
  apply pruns_of_body (fn := fn_getParameters) (env0 := env0)
    (st1 := st) (bodyRes := .ret (paramObjVal pid) st) rfl ⟨3, rfl⟩ _ rfl
  unfold fn_getParameters; dsimp only
  apply peval_stmts_cons_next
  · apply pexec_if_false
    · apply peval_unop
      · apply peval_mcall_hasOwn_str (peval_var lkObj)
        exact peval_exprs_cons (peval_var lkPar) (peval_exprs_cons (peval_var lkName) peval_exprs_nil)
      · simp [evalPUnOp, parametersTable_get pid hpid]
    · exact peval_stmts_nil
  · apply peval_stmts_cons_ret
    apply pexec_ret
    have hidx : PEvalTo publicDistProgram (bootedGenv wb) env0 st
        (.index (.var "PARAMETERS") (.var "name"))
        (.val ((pObjGet parametersTableFields (paramNameOfId pid)).getD .undef) st) :=
      peval_index_obj (peval_var lkPar) (peval_var lkName)
    rwa [parametersTable_get pid hpid] at hidx

theorem getParameters_unknown_str (wb : List (BitVec 8)) (st : PubState) (s : String)
    (hunk : pObjGet parametersTableFields s = none) :
    PRunsTo publicDistProgram (bootedGenv wb) "getParameters" [.str s] st
      (.thrown .rangeError ("Unknown SLH-DSA parameter set: " ++ s) st) := by
  let env0 := pEnvDecl (bootedGenv wb) "name" (.str s)
  have lkObj : pEnvLookup env0 "Object" = some .objectObj := by
    rw [pEnvLookup_decl_other _ _ _ _ (by decide)]; exact bootedGenv_Object wb
  have lkPar : pEnvLookup env0 "PARAMETERS" = some (.obj parametersTableFields) := by
    rw [pEnvLookup_decl_other _ _ _ _ (by decide)]; exact bootedGenv_PARAMETERS wb
  have lkName : pEnvLookup env0 "name" = some (.str s) :=
    pEnvLookup_decl_same _ _ _
  apply pruns_of_body (fn := fn_getParameters) (env0 := env0)
    (st1 := st) (bodyRes := .thrown .rangeError ("Unknown SLH-DSA parameter set: " ++ s) st) rfl ⟨3, rfl⟩ _ rfl
  unfold fn_getParameters; dsimp only
  apply peval_stmts_cons_thrown
  apply pexec_if_true
  · apply peval_unop
    · apply peval_mcall_hasOwn_str (peval_var lkObj)
      exact peval_exprs_cons (peval_var lkPar) (peval_exprs_cons (peval_var lkName) peval_exprs_nil)
    · simp [evalPUnOp, hunk]
  · apply peval_stmts_cons_thrown
    apply pexec_throwErr
    have ht : PEvalTo publicDistProgram (bootedGenv wb) env0 st
        (.template [.str "Unknown SLH-DSA parameter set: ", .call "String" [.var "name"]])
        (.val (.str ([PVal.str "Unknown SLH-DSA parameter set: ", .str (pvalToString (.str s))].foldl
          (fun acc v => acc ++ pvalToString v) "")) st) :=
      peval_template (peval_exprs_cons (peval_str (s := "Unknown SLH-DSA parameter set: "))
        (peval_exprs_cons (peval_call_String (peval_var lkName)) peval_exprs_nil))
    simpa [List.foldl, pvalToString] using ht

theorem assertBytes_ok_unbounded (wb : List (BitVec 8)) (st : PubState)
    (bs : List (BitVec 8)) (label : String) :
    PRunsTo publicDistProgram (bootedGenv wb) "assertBytes" [.bytes bs, .str label] st
      (.val .undef st) := by
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "value" (.bytes bs)) "label" (.str label)) "length" .undef
  have lkVal : pEnvLookup env0 "value" = some (.bytes bs) := by
    rw [pEnvLookup_decl_other _ _ _ _ (by decide), pEnvLookup_decl_other _ _ _ _ (by decide), pEnvLookup_decl_same]
  have lkLen : pEnvLookup env0 "length" = some .undef := pEnvLookup_decl_same _ _ _
  apply pruns_of_body (fn := fn_assertBytes) (env0 := env0) (st1 := st) (bodyRes := .next env0 st)
    rfl ⟨5, rfl⟩ _ rfl
  unfold fn_assertBytes; dsimp only
  apply peval_stmts_cons_next
  · apply pexec_if_false
    · exact peval_unop (peval_instanceofBytes (peval_var lkVal)) rfl
    · exact peval_stmts_nil
  · apply peval_stmts_cons_next
    · apply pexec_if_false
      · exact peval_logAnd_false (peval_binop (by decide) (by decide) (peval_var lkLen) peval_undef rfl)
      · exact peval_stmts_nil
    · exact peval_stmts_nil

theorem assertBytes_ok_exact (wb : List (BitVec 8)) (st : PubState)
    (bs : List (BitVec 8)) (label : String) (len : Nat)
    (hlen : bs.length = len) (hb : len ≤ MAX_SAFE) :
    PRunsTo publicDistProgram (bootedGenv wb) "assertBytes" [.bytes bs, .str label, pNumOfNat len] st
      (.val .undef st) := by
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "value" (.bytes bs)) "label" (.str label)) "length" (pNumOfNat len)
  have lkVal : pEnvLookup env0 "value" = some (.bytes bs) := by
    rw [pEnvLookup_decl_other _ _ _ _ (by decide), pEnvLookup_decl_other _ _ _ _ (by decide), pEnvLookup_decl_same]
  have lkLen : pEnvLookup env0 "length" = some (pNumOfNat len) := pEnvLookup_decl_same _ _ _
  apply pruns_of_body (fn := fn_assertBytes) (env0 := env0) (st1 := st) (bodyRes := .next env0 st)
    rfl ⟨5, rfl⟩ _ rfl
  unfold fn_assertBytes; dsimp only
  apply peval_stmts_cons_next
  · apply pexec_if_false
    · exact peval_unop (peval_instanceofBytes (peval_var lkVal)) rfl
    · exact peval_stmts_nil
  · apply peval_stmts_cons_next
    · apply pexec_if_false
      · apply peval_logAnd_true
        · exact peval_binop (by decide) (by decide) (peval_var lkLen) peval_undef rfl
        · apply peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var lkVal)) (peval_var lkLen)
          rw [evalPBinOp, pvalStrictEq_pNumOfNat (hlen ▸ hb) hb]
          simp [hlen]
      · exact peval_stmts_nil
    · exact peval_stmts_nil

theorem assertBytes_notBytes (wb : List (BitVec 8)) (st : PubState)
    (v : PVal) (label : String) (lenArgs : List PVal)
    (hnot : pvalIsBytes v = false) :
    PRunsTo publicDistProgram (bootedGenv wb) "assertBytes" (v :: .str label :: lenArgs) st
      (.thrown .typeError (label ++ " must be a Uint8Array") st) := by
  let lenVal := match lenArgs with | a :: _ => a | [] => .undef
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "value" v) "label" (.str label)) "length" lenVal
  have lkVal : pEnvLookup env0 "value" = some v := by
    rw [pEnvLookup_decl_other _ _ _ _ (by decide), pEnvLookup_decl_other _ _ _ _ (by decide), pEnvLookup_decl_same]
  have lkLab : pEnvLookup env0 "label" = some (.str label) := by
    rw [pEnvLookup_decl_other _ _ _ _ (by decide), pEnvLookup_decl_same]
  have hbind : ∃ f, bindPParams publicDistProgram (bootedGenv wb) f (bootedGenv wb) st
      fn_assertBytes.params (v :: .str label :: lenArgs) = .ok (.inl (env0, st)) := by
    refine ⟨5, ?_⟩
    cases v <;> cases lenArgs with
    | nil => rfl
    | cons a rest => cases a <;> rfl
  apply pruns_of_body (fn := fn_assertBytes) (env0 := env0) (st1 := st)
    (bodyRes := .thrown .typeError (label ++ " must be a Uint8Array") st) rfl hbind _ rfl
  unfold fn_assertBytes; dsimp only
  apply peval_stmts_cons_thrown
  apply pexec_if_true
  · exact peval_unop (peval_instanceofBytes (peval_var lkVal)) (by simp [evalPUnOp, hnot])
  · apply peval_stmts_cons_thrown
    apply pexec_throwErr
    have ht : PEvalTo publicDistProgram (bootedGenv wb) env0 st
        (.template [.var "label", .str " must be a Uint8Array"])
        (.val (.str ([PVal.str label, .str " must be a Uint8Array"].foldl
          (fun acc v => acc ++ pvalToString v) "")) st) :=
      peval_template (peval_exprs_cons (peval_var lkLab)
        (peval_exprs_cons (peval_str (s := " must be a Uint8Array")) peval_exprs_nil))
    simpa [List.foldl, pvalToString] using ht

theorem assertBytes_wrongLen (wb : List (BitVec 8)) (st : PubState)
    (bs : List (BitVec 8)) (label : String) (len : Nat)
    (hne : bs.length ≠ len) (hbs : bs.length ≤ MAX_SAFE) (hlen : len ≤ MAX_SAFE) :
    PRunsTo publicDistProgram (bootedGenv wb) "assertBytes" [.bytes bs, .str label, pNumOfNat len] st
      (.thrown .rangeError (label ++ " must be exactly " ++ toString (len : Int) ++ " bytes") st) := by
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "value" (.bytes bs)) "label" (.str label)) "length" (pNumOfNat len)
  have lkVal : pEnvLookup env0 "value" = some (.bytes bs) := by
    rw [pEnvLookup_decl_other _ _ _ _ (by decide), pEnvLookup_decl_other _ _ _ _ (by decide), pEnvLookup_decl_same]
  have lkLab : pEnvLookup env0 "label" = some (.str label) := by
    rw [pEnvLookup_decl_other _ _ _ _ (by decide), pEnvLookup_decl_same]
  have lkLen : pEnvLookup env0 "length" = some (pNumOfNat len) := pEnvLookup_decl_same _ _ _
  apply pruns_of_body (fn := fn_assertBytes) (env0 := env0) (st1 := st)
    (bodyRes := .thrown .rangeError (label ++ " must be exactly " ++ toString (len : Int) ++ " bytes") st)
    rfl ⟨5, rfl⟩ _ rfl
  unfold fn_assertBytes; dsimp only
  apply peval_stmts_cons_next
  · apply pexec_if_false
    · exact peval_unop (peval_instanceofBytes (peval_var lkVal)) rfl
    · exact peval_stmts_nil
  · apply peval_stmts_cons_thrown
    apply pexec_if_true
    · apply peval_logAnd_true
      · exact peval_binop (by decide) (by decide) (peval_var lkLen) peval_undef rfl
      · apply peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var lkVal)) (peval_var lkLen)
        simp [evalPBinOp, pvalStrictEq_pNumOfNat hbs hlen, hne]
    · apply peval_stmts_cons_thrown
      apply pexec_throwErr
      have h253 : (len : Int).natAbs ≤ 2 ^ 53 := by simp [MAX_SAFE] at hlen ⊢; omega
      have hstr : pvalToString (pNumOfNat len) = toString (len : Int) := by
        unfold pvalToString pNumOfNat
        change (match (Float64.ofSafeInt (len : Int)).toIntExact with
          | some z => toString z | none => "<number>") = toString (len : Int)
        rw [Float64.ofSafeInt_exact (len : Int) h253]
      have ht : PEvalTo publicDistProgram (bootedGenv wb) env0 st
          (.template [.var "label", .str " must be exactly ", .var "length", .str " bytes"])
          (.val (.str ([PVal.str label, .str " must be exactly ", pNumOfNat len, .str " bytes"].foldl
            (fun acc v => acc ++ pvalToString v) "")) st) :=
        peval_template (peval_exprs_cons (peval_var lkLab)
          (peval_exprs_cons (peval_str (s := " must be exactly "))
            (peval_exprs_cons (peval_var lkLen)
              (peval_exprs_cons (peval_str (s := " bytes")) peval_exprs_nil))))
      have hf : [PVal.str label, .str " must be exactly ", pNumOfNat len, .str " bytes"].foldl
          (fun acc v => acc ++ pvalToString v) "" =
          label ++ " must be exactly " ++ toString (len : Int) ++ " bytes" := by
        simp only [List.foldl, hstr]
        simp [pvalToString]
      rwa [hf] at ht

/-! ## 6. Unbounded Chunked Streaming (streamMessage) -/

def streamLoopTrace (stepTrace : Nat → Nat → List WasmLeak) (rem off totalLen : Nat) : List WasmLeak :=
  if 0 < rem ∧ off < totalLen then
    let chunkLen := min (totalLen - off) CHUNK_SIZE
    let rem' := min (rem - 1) (totalLen - (off + chunkLen))
    stepTrace off chunkLen ++ streamLoopTrace stepTrace rem' (off + chunkLen) totalLen
  else []
termination_by rem
decreasing_by omega

private theorem streamLoopTrace_step (stepTrace : Nat → Nat → List WasmLeak) (off totalLen : Nat)
    (hlt : off < totalLen) :
    let chunkLen := min (totalLen - off) CHUNK_SIZE
    streamLoopTrace stepTrace (totalLen - off) off totalLen =
      stepTrace off chunkLen ++ streamLoopTrace stepTrace (totalLen - (off + chunkLen)) (off + chunkLen) totalLen := by
  dsimp only
  rw [streamLoopTrace]
  have hcond : 0 < totalLen - off ∧ off < totalLen := ⟨by omega, hlt⟩
  simp only [hcond, and_self, ↓reduceIte]
  have hclPos : 0 < min (totalLen - off) CHUNK_SIZE := by simp [CHUNK_SIZE]; omega
  have hmin : min (totalLen - off - 1) (totalLen - (off + min (totalLen - off) CHUNK_SIZE)) =
      totalLen - (off + min (totalLen - off) CHUNK_SIZE) := by omega
  rw [hmin]

private def StreamEnvOK (pid : Nat) (msg : Spec.Bytes) (off : Nat) (env : PEnv) : Prop :=
  pEnvLookup env "off" = some (pNumOfNat off) ∧
  pEnvLookup env "msg" = some (.bytes msg) ∧
  pEnvLookup env "paramId" = some (pNumOfNat pid) ∧
  pEnvLookup env "CHUNK_SIZE" = some (pNumOfNat CHUNK_SIZE) ∧
  pEnvLookup env "IO_CHUNK" = some (pNumOfNat IO_CHUNK) ∧
  pEnvLookup env "memView" = some .memView ∧
  pEnvLookup env "wasmExports" = some .wasmExports

private theorem streamLoop_generic
    (wb : List (BitVec 8)) (pid : Nat) (hpid : pid < 12) (msg : Spec.Bytes)
    (hmsg : msg.length ≤ MAX_SAFE)
    (Inv : Spec.Bytes → Wasm.Mem → Prop)
    (stepTrace : Nat → Nat → List WasmLeak)
    (hframe : ∀ acc m m', Inv acc m → MemEqOutside m m' IO_BASE m.size → Inv acc m')
    (hstep : ∀ acc chunk m,
      SlhConstantsOK m → m.size = 4 * 65536 → Inv acc m →
      chunk.length ≤ CHUNK_SIZE → acc.length + chunk.length ≤ MAX_SAFE →
      readBytes m IO_CHUNK chunk.length = chunk →
      ∃ m',
        RunsExport slhDsaModule "slh_stream_update"
          ([pid, IO_CHUNK, chunk.length].map (fun n => .i32 (BitVec.ofNat 32 n)))
          m [] m' (stepTrace acc.length chunk.length) ∧
        SlhConstantsOK m' ∧ m'.size = 4 * 65536 ∧
        MemEqOutside m m' FULL_SCRATCH_BASE IO_BASE ∧
        Inv (acc ++ chunk) m')
    (st : PubState) (hmod : st.wasmMod = some slhDsaModule.stripNames)
    (hc : SlhConstantsOK st.wasmMem) (hsz : st.wasmMem.size = 4 * 65536)
    (hinv0 : Inv [] st.wasmMem) :
    ∃ mem',
      PRunsTo publicDistProgram (bootedGenv wb) "streamMessage" [pNumOfNat pid, .bytes msg] st
        (.val .undef { st with wasmMem := mem', leak := st.leak ++ streamLoopTrace stepTrace msg.length 0 msg.length }) ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      MemEqOutside st.wasmMem mem' FULL_SCRATCH_BASE IO_SIG ∧
      Inv msg mem' := by
  let envBase := pEnvDecl (pEnvDecl (bootedGenv wb) "paramId" (pNumOfNat pid)) "msg" (.bytes msg)
  let condE : PExpr := .binop .lt (.var "off") (.prop (.var "msg") "length")
  let bodyS : List PStmt := [
    .decl "rem" (.binop .sub (.prop (.var "msg") "length") (.var "off")),
    .decl "chunkLen" (.cond (.binop .lt (.var "rem") (.var "CHUNK_SIZE")) (.var "rem") (.var "CHUNK_SIZE")),
    .expr (.mcall (.var "memView") "set" [(.mcall (.var "msg") "subarray" [(.var "off"), (.binop .add (.var "off") (.var "chunkLen"))]), (.var "IO_CHUNK")]),
    .expr (.mcall (.var "wasmExports") "slh_stream_update" [(.var "paramId"), (.var "IO_CHUNK"), (.var "chunkLen")]),
    .assign "off" (.binop .add (.var "off") (.var "chunkLen"))
  ]
  have hloop : ∀ (rem off : Nat) (env : PEnv) (st0 : PubState),
      rem = msg.length - off → off ≤ msg.length →
      StreamEnvOK pid msg off env →
      st0.wasmMod = some slhDsaModule.stripNames →
      SlhConstantsOK st0.wasmMem → st0.wasmMem.size = 4 * 65536 →
      Inv (msg.take off) st0.wasmMem →
      ∃ envEnd mem',
        PExecStmt publicDistProgram (bootedGenv wb) env st0
          (.whileStmt condE bodyS)
          (.next envEnd { st0 with wasmMem := mem', leak := st0.leak ++ streamLoopTrace stepTrace rem off msg.length }) ∧
        SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
        MemEqOutside st0.wasmMem mem' FULL_SCRATCH_BASE IO_SIG ∧
        Inv msg mem' := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro off env st0 hrem hle henv hmod0 hc0 hsz0 hinv
      rcases henv with ⟨lkOff, lkMsg, lkPid, lkCS, lkIO, lkMV, lkWE⟩
      by_cases hlt : off < msg.length
      · let r := msg.length - off
        let chunkLen := min r CHUNK_SIZE
        have hchunkPos : 0 < chunkLen := by simp [chunkLen, r, CHUNK_SIZE]; omega
        have hchunkLe : chunkLen ≤ CHUNK_SIZE := Nat.min_le_right _ _
        have hchunkRem : chunkLen ≤ r := Nat.min_le_left _ _
        have hoffMax : off ≤ MAX_SAFE := by omega
        have hrMax : r ≤ MAX_SAFE := by omega
        have hcsMax : CHUNK_SIZE ≤ MAX_SAFE := by simp [CHUNK_SIZE, MAX_SAFE]
        have hclMax : chunkLen ≤ MAX_SAFE := by omega
        have hoffClMax : off + chunkLen ≤ MAX_SAFE := by omega
        have hoffClLe : off + chunkLen ≤ msg.length := by omega
        let chunk := (msg.drop off).take chunkLen
        have hchunkLenEq : chunk.length = chunkLen := by
          simp [chunk, List.length_take, List.length_drop]; omega
        have htakeApp : msg.take off ++ chunk = msg.take (off + chunkLen) := by
          have := List.take_add (l := msg) (i := off) (j := chunkLen)
          simpa [chunk] using this.symm
        have hfitSet : IO_CHUNK + chunk.length ≤ st0.wasmMem.size := by
          rw [hsz0, hchunkLenEq]; simp [IO_CHUNK, CHUNK_SIZE] at hchunkLe ⊢; omega
        let m1 := Wasm.writeBytes st0.wasmMem IO_CHUNK chunk
        have hwp1 := writeBytes_props st0.wasmMem IO_CHUNK chunk hfitSet
        have hsz1 : m1.size = 4 * 65536 := hwp1.1.trans hsz0
        have hc1 : SlhConstantsOK m1 :=
          writeBytes_preserves_slhConstantsOK hc0 (by simp [FULL_SCRATCH_BASE, IO_CHUNK]) hfitSet
        have hfrIO : MemEqOutside st0.wasmMem m1 IO_BASE st0.wasmMem.size := by
          refine ⟨hwp1.1.symm, fun k hk hlt1 hlt2 => ?_⟩
          have h1 : k < IO_CHUNK ∨ IO_CHUNK + chunk.length ≤ k := by
            rcases hk with h | h
            · exact Or.inl (by simp [IO_BASE, IO_CHUNK] at h ⊢; omega)
            · omega
          exact hwp1.2.1.2 k h1 hlt1 hlt2
        have hinv1 : Inv (msg.take off) m1 := hframe _ _ _ hinv hfrIO
        have hrb1 : readBytes m1 IO_CHUNK chunk.length = chunk := writeBytes_readBytes_eq _ _ _ hfitSet
        have haccLen : (msg.take off).length = off := by simp [List.length_take]; omega
        obtain ⟨m2, hrun2, hc2, hsz2, hfr2, hinv2⟩ :=
          hstep (msg.take off) chunk m1 hc1 hsz1 hinv1 (hchunkLenEq ▸ hchunkLe)
            (by rw [haccLen, hchunkLenEq]; exact hoffClMax) hrb1
        rw [haccLen, hchunkLenEq] at hrun2
        have hinv2' : Inv (msg.take (off + chunkLen)) m2 := htakeApp ▸ hinv2
        let env1 := pEnvDecl env "rem" (pNumOfNat r)
        let env2 := pEnvDecl env1 "chunkLen" (pNumOfNat chunkLen)
        let env3 := pEnvSet env2 "off" (pNumOfNat (off + chunkLen))
        have henv3 : StreamEnvOK pid msg (off + chunkLen) env3 := by
          refine ⟨pEnvLookup_set_same _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [pEnvLookup_set_other _ _ _ _ (by decide)]; simpa [env2, env1, pEnvDecl, pEnvLookup] using lkMsg
          · rw [pEnvLookup_set_other _ _ _ _ (by decide)]; simpa [env2, env1, pEnvDecl, pEnvLookup] using lkPid
          · rw [pEnvLookup_set_other _ _ _ _ (by decide)]; simpa [env2, env1, pEnvDecl, pEnvLookup] using lkCS
          · rw [pEnvLookup_set_other _ _ _ _ (by decide)]; simpa [env2, env1, pEnvDecl, pEnvLookup] using lkIO
          · rw [pEnvLookup_set_other _ _ _ _ (by decide)]; simpa [env2, env1, pEnvDecl, pEnvLookup] using lkMV
          · rw [pEnvLookup_set_other _ _ _ _ (by decide)]; simpa [env2, env1, pEnvDecl, pEnvLookup] using lkWE
        let st2 : PubState := { st0 with wasmMem := m2, leak := st0.leak ++ stepTrace off chunkLen }
        obtain ⟨envEnd, mem', hrest, hc', hsz', hfrRest, hinvEnd⟩ :=
          ih (msg.length - (off + chunkLen)) (by omega) (off + chunkLen) env3 st2 rfl hoffClLe henv3 hmod0 hc2 hsz2 hinv2'
        have htrEq :
            (st0.leak ++ stepTrace off chunkLen) ++
              streamLoopTrace stepTrace (msg.length - (off + chunkLen)) (off + chunkLen) msg.length =
            st0.leak ++ streamLoopTrace stepTrace rem off msg.length := by
          rw [hrem, streamLoopTrace_step stepTrace off msg.length hlt, List.append_assoc]
        have hfrStep : MemEqOutside st0.wasmMem m2 FULL_SCRATCH_BASE IO_SIG := by
          refine ⟨by omega, fun k hk hlt0 hlt2 => ?_⟩
          have hk1 : k < IO_CHUNK ∨ IO_CHUNK + chunk.length ≤ k := by
            rcases hk with h | h
            · exact Or.inl (by simp [FULL_SCRATCH_BASE, IO_CHUNK] at h ⊢; omega)
            · exact Or.inr (by simp [IO_CHUNK, IO_SIG, CHUNK_SIZE] at h hchunkLe ⊢; omega)
          have hk2 : k < FULL_SCRATCH_BASE ∨ IO_BASE ≤ k := by
            rcases hk with h | h
            · exact Or.inl h
            · exact Or.inr (by simp [IO_BASE, IO_SIG] at h ⊢; omega)
          have hlt1 : k < m1.size := by omega
          have e1 := hwp1.2.1.2 k hk1 hlt0 hlt1
          have e2 := hfr2.2 k hk2 hlt1 hlt2
          exact e1.trans e2
        have hfrAll : MemEqOutside st0.wasmMem mem' FULL_SCRATCH_BASE IO_SIG :=
          memEqOutside_trans hfrStep hfrRest
        refine ⟨envEnd, mem', ?_, hc', hsz', hfrAll, hinvEnd⟩
        rw [← htrEq]
        apply pexec_while_step (st1 := st0) (env1 := env3) (st2 := st2)
        · apply peval_binop (by decide) (by decide) (peval_var lkOff) (peval_prop_bytes_len (peval_var lkMsg))
          simp [evalPBinOp_lt_nat hoffMax hmsg, hlt]
        · apply peval_stmts_cons_next (env1 := env1) (st1 := st0)
          · apply pexec_decl
            apply peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var lkMsg)) (peval_var lkOff)
            exact evalPBinOp_sub_nat hmsg hoffMax hle
          apply peval_stmts_cons_next (env1 := env2) (st1 := st0)
          · apply pexec_decl
            have lkRem1 : pEnvLookup env1 "rem" = some (pNumOfNat r) := rfl
            have lkCS1 : pEnvLookup env1 "CHUNK_SIZE" = some (pNumOfNat CHUNK_SIZE) := by
              simpa [env1, pEnvDecl, pEnvLookup] using lkCS
            by_cases hrc : r < CHUNK_SIZE
            · have hmin : chunkLen = r := Nat.min_eq_left (by omega)
              rw [hmin]
              apply peval_cond_true
              · apply peval_binop (by decide) (by decide) (peval_var lkRem1) (peval_var lkCS1)
                simp [evalPBinOp_lt_nat hrMax hcsMax, hrc]
              · exact peval_var lkRem1
            · have hmin : chunkLen = CHUNK_SIZE := Nat.min_eq_right (by omega)
              rw [hmin]
              apply peval_cond_false
              · apply peval_binop (by decide) (by decide) (peval_var lkRem1) (peval_var lkCS1)
                simp [evalPBinOp_lt_nat hrMax hcsMax, hrc]
              · exact peval_var lkCS1
          have lkMV2 : pEnvLookup env2 "memView" = some .memView := by simpa [env2, env1, pEnvDecl, pEnvLookup] using lkMV
          have lkMsg2 : pEnvLookup env2 "msg" = some (.bytes msg) := by simpa [env2, env1, pEnvDecl, pEnvLookup] using lkMsg
          have lkOff2 : pEnvLookup env2 "off" = some (pNumOfNat off) := by simpa [env2, env1, pEnvDecl, pEnvLookup] using lkOff
          have lkCL2 : pEnvLookup env2 "chunkLen" = some (pNumOfNat chunkLen) := rfl
          have lkIO2 : pEnvLookup env2 "IO_CHUNK" = some (pNumOfNat IO_CHUNK) := by simpa [env2, env1, pEnvDecl, pEnvLookup] using lkIO
          have lkWE2 : pEnvLookup env2 "wasmExports" = some .wasmExports := by simpa [env2, env1, pEnvDecl, pEnvLookup] using lkWE
          have lkPid2 : pEnvLookup env2 "paramId" = some (pNumOfNat pid) := by simpa [env2, env1, pEnvDecl, pEnvLookup] using lkPid
          let st1 : PubState := { st0 with wasmMem := m1 }
          apply peval_stmts_cons_next (env1 := env2) (st1 := st1)
          · apply pexec_expr
            refine peval_mcall_memView_set (peval_var lkMV2) ?_ (by simp [IO_CHUNK, MAX_SAFE]) hfitSet
            apply peval_exprs_cons
            · have hsub : (msg.drop off).take (off + chunkLen - off) = chunk := by simp [chunk]
              rw [← hsub]
              refine peval_mcall_subarray (st2 := st0) (peval_var lkMsg2) ?_ hoffMax hoffClMax (by omega) hoffClLe
              apply peval_exprs_cons (peval_var lkOff2)
              apply peval_exprs_cons _ peval_exprs_nil
              exact peval_binop (by decide) (by decide) (peval_var lkOff2) (peval_var lkCL2)
                (evalPBinOp_add_nat hoffMax hclMax hoffClMax)
            · exact peval_exprs_cons (peval_var lkIO2) peval_exprs_nil
          apply peval_stmts_cons_next (env1 := env2) (st1 := st2)
          · apply pexec_expr
            have hbounds : ∀ n ∈ [pid, IO_CHUNK, chunkLen], n < U32_MOD := by
              intro n hn; simp [IO_CHUNK, CHUNK_SIZE, U32_MOD] at hn hchunkLe ⊢; omega
            have hmod1 : st1.wasmMod = some slhDsaModule.stripNames := hmod0
            exact peval_wasmExport_void (st := st1) (st1 := st1) (mod := slhDsaModule) (ns := [pid, IO_CHUNK, chunkLen])
              (peval_var lkWE2)
              (peval_exprs_cons (peval_var lkPid2) (peval_exprs_cons (peval_var lkIO2) (peval_exprs_cons (peval_var lkCL2) peval_exprs_nil)))
              hbounds hmod1 hrun2
          apply peval_stmts_cons_next (env1 := env3) (st1 := st2)
          · apply pexec_assign
            exact peval_binop (by decide) (by decide) (peval_var lkOff2) (peval_var lkCL2)
              (evalPBinOp_add_nat hoffMax hclMax hoffClMax)
          exact peval_stmts_nil
        · exact hrest
      · have heq : off = msg.length := by omega
        have hrem0 : rem = 0 := by omega
        refine ⟨env, st0.wasmMem, ?_, hc0, hsz0, memEqOutside_refl _ _ _, ?_⟩
        · rw [hrem0, streamLoopTrace]
          simp only [Nat.not_lt_zero, false_and, ↓reduceIte, List.append_nil]
          apply pexec_while_false
          apply peval_binop (by decide) (by decide) (peval_var lkOff) (peval_prop_bytes_len (peval_var lkMsg))
          rw [evalPBinOp_lt_nat (by omega) hmsg]; simp [hlt]
        · simpa [heq] using hinv
  have henv0 : StreamEnvOK pid msg 0 (pEnvDecl envBase "off" (pNumOfNat 0)) := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨envEnd, mem', hwh, hc', hsz', hfr, hinv'⟩ :=
    hloop msg.length 0 (pEnvDecl envBase "off" (pNumOfNat 0)) st (by omega) (Nat.zero_le _) henv0 hmod hc hsz (by simpa using hinv0)
  refine ⟨mem', ?_, hc', hsz', hfr, hinv'⟩
  apply pruns_of_body (fn := fn_streamMessage) (env0 := envBase) (st1 := st)
    (bodyRes := .next envEnd { st with wasmMem := mem', leak := st.leak ++ streamLoopTrace stepTrace msg.length 0 msg.length })
    rfl ⟨4, rfl⟩ _ rfl
  unfold fn_streamMessage; dsimp only
  apply peval_stmts_cons_next (pexec_decl peval_num)
  apply peval_stmts_cons_next hwh
  exact peval_stmts_nil

def streamPrfTrace (C : SlhDsaWasmContract) (pid ctxLen useCtx msgLen : Nat) : List WasmLeak :=
  streamLoopTrace (C.streamPrfUpdateTrace pid ctxLen useCtx) msgLen 0 msgLen

def streamHmsgTrace (C : SlhDsaWasmContract) (pid ctxLen useCtx msgLen : Nat) : List WasmLeak :=
  streamLoopTrace (C.streamHmsgUpdateTrace pid ctxLen useCtx) msgLen 0 msgLen

theorem streamMessage_prf_verified (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12) (sk rand ctx msg : Spec.Bytes) (useCtx : Nat)
    (hctx : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hmsg : msg.length ≤ MAX_SAFE)
    (st : PubState) (hmod : st.wasmMod = some slhDsaModule.stripNames)
    (hc : SlhConstantsOK st.wasmMem) (hsz : st.wasmMem.size = 4 * 65536)
    (hinv0 : C.StreamPrfInv pid sk rand ctx useCtx [] st.wasmMem) :
    ∃ mem',
      PRunsTo publicDistProgram (bootedGenv wb) "streamMessage" [pNumOfNat pid, .bytes msg] st
        (.val .undef { st with wasmMem := mem', leak := st.leak ++ streamPrfTrace C pid ctx.length useCtx msg.length }) ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      MemEqOutside st.wasmMem mem' FULL_SCRATCH_BASE IO_SIG ∧
      C.StreamPrfInv pid sk rand ctx useCtx msg mem' :=
  streamLoop_generic wb pid hpid msg hmsg
    (fun acc m => C.StreamPrfInv pid sk rand ctx useCtx acc m)
    (C.streamPrfUpdateTrace pid ctx.length useCtx)
    (fun _ _ _ hi hfr => C.streamPrfInv_frame hi hfr)
    (fun acc chunk m hc0 hsz0 hi hcl htot hrb =>
      C.stream_update_prf pid hpid m sk rand ctx acc chunk useCtx hc0 hsz0 hctx hi hcl htot hrb)
    st hmod hc hsz hinv0

theorem streamMessage_hmsg_verified (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12) (r pkSeed pkRoot ctx msg : Spec.Bytes) (useCtx : Nat)
    (hctx : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hmsg : msg.length ≤ MAX_SAFE)
    (st : PubState) (hmod : st.wasmMod = some slhDsaModule.stripNames)
    (hc : SlhConstantsOK st.wasmMem) (hsz : st.wasmMem.size = 4 * 65536)
    (hinv0 : C.StreamHmsgInv pid r pkSeed pkRoot ctx useCtx [] st.wasmMem) :
    ∃ mem',
      PRunsTo publicDistProgram (bootedGenv wb) "streamMessage" [pNumOfNat pid, .bytes msg] st
        (.val .undef { st with wasmMem := mem', leak := st.leak ++ streamHmsgTrace C pid ctx.length useCtx msg.length }) ∧
      SlhConstantsOK mem' ∧ mem'.size = 4 * 65536 ∧
      MemEqOutside st.wasmMem mem' FULL_SCRATCH_BASE IO_SIG ∧
      C.StreamHmsgInv pid r pkSeed pkRoot ctx useCtx msg mem' :=
  streamLoop_generic wb pid hpid msg hmsg
    (fun acc m => C.StreamHmsgInv pid r pkSeed pkRoot ctx useCtx acc m)
    (C.streamHmsgUpdateTrace pid ctx.length useCtx)
    (fun _ _ _ hi hfr => C.streamHmsgInv_frame hi hfr)
    (fun acc chunk m hc0 hsz0 hi hcl htot hrb =>
      C.stream_update_hmsg pid hpid m r pkSeed pkRoot ctx acc chunk useCtx hc0 hsz0 hctx hi hcl htot hrb)
    st hmod hc hsz hinv0

/-! ## 7. finally Scratch + I/O Wipe Helper -/

def finallyWipeStmts : List PStmt := [
  .expr (.mcall (.var "wasmExports") "slh_zero_scratch" []),
  .expr (.mcall (.var "memView") "fill" [(.num 0), (.var "IO_BASE"), (.var "IO_END")])
]

theorem finallyWipe_verified (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (env : PEnv) (st : PubState)
    (lkWE : pEnvLookup env "wasmExports" = some .wasmExports)
    (lkMV : pEnvLookup env "memView" = some .memView)
    (lkIB : pEnvLookup env "IO_BASE" = some (pNumOfNat IO_BASE))
    (lkIE : pEnvLookup env "IO_END" = some (pNumOfNat IO_END))
    (hmod : st.wasmMod = some slhDsaModule.stripNames)
    (hc : SlhConstantsOK st.wasmMem) (hsz : st.wasmMem.size = 4 * 65536) :
    ∃ mem'',
      PExecStmts publicDistProgram (bootedGenv wb) env st finallyWipeStmts
        (.next env { st with wasmMem := mem'', leak := st.leak ++ C.zeroScratchTrace }) ∧
      PubMemInv mem'' := by
  obtain ⟨mem1, hzero, hc1, hsz1, _, hsc1⟩ := C.zero_scratch st.wasmMem hc hsz
  have hfitFill : IO_BASE + (IO_END - IO_BASE) ≤ mem1.size := by
    rw [hsz1]; simp [IO_BASE, IO_END]
  obtain ⟨mem2, hfill, hsz2, hfrFill, hio2⟩ := memFill_ok (m := mem1) (dst := IO_BASE) (b := 0#8) (len := IO_END - IO_BASE) hfitFill
  have hsz2' : mem2.size = 4 * 65536 := hsz2.trans hsz1
  have hc2 : SlhConstantsOK mem2 :=
    hc1.preserve hfrFill (by simp [FULL_SCRATCH_BASE, IO_BASE])
  have hsc2 : ScratchZeroFull mem2 := by
    intro k hk1 hk2
    have hlt1 : k < mem1.size := by rw [hsz1]; simp [IO_BASE] at hk2; omega
    have hlt2 : k < mem2.size := by rw [hsz2]; exact hlt1
    have heq := hfrFill.2 k (Or.inl hk2) hlt1 hlt2
    rw [getElem?_pos mem2 k hlt2, ← heq, ← getElem?_pos mem1 k hlt1]
    exact hsc1 k hk1 hk2
  have hio2' : IOZero mem2 := by
    intro k hk1 hk2
    have hz := hio2 k hk1 (by simp [IO_BASE, IO_END] at hk2 ⊢; omega)
    unfold memLoad8 at hz; split at hz
    · injection hz with hz; rw [getElem?_pos mem2 k ‹_›, hz]
    · cases hz
  refine ⟨mem2, ?_, ⟨hc2, hsc2, hio2', hsz2'⟩⟩
  let st1 : PubState := { st with wasmMem := mem1, leak := st.leak ++ C.zeroScratchTrace }
  apply peval_stmts_cons_next (env1 := env) (st1 := st1)
  · apply pexec_expr
    exact peval_wasmExport_void (mod := slhDsaModule) (ns := [])
      (peval_var lkWE) peval_exprs_nil (by simp) hmod hzero
  apply peval_stmts_cons_next (env1 := env) (st1 := { st1 with wasmMem := mem2 })
  · apply pexec_expr
    have hfill' : memFill st1.wasmMem IO_BASE (BitVec.ofNat 8 (0 % 256)) (IO_END - IO_BASE) = .ok mem2 := hfill
    exact peval_mcall_memView_fill (peval_var lkMV)
      (peval_exprs_cons peval_num (peval_exprs_cons (peval_var lkIB) (peval_exprs_cons (peval_var lkIE) peval_exprs_nil)))
      (by simp [MAX_SAFE]) (by simp [IO_BASE, MAX_SAFE]) (by simp [IO_END, MAX_SAFE])
      (by simp [IO_BASE, IO_END]) (by dsimp only [st1]; rw [hsz1]; simp [IO_END]) hfill'
  exact peval_stmts_nil

/-- Convert an optional optRand byte list to a PVal. -/
def optRandVal : Option Spec.Bytes → PVal
  | none => .undef
  | some r => .bytes r

/-! ## 8. Verified Public API: keygenInternal, keygen, signInternal, sign, verifyInternal, verify -/

private theorem readBytes_writeBytes_disjoint {m : Wasm.Mem} {dst src len : Nat}
    {bs : List (BitVec 8)} (hfit : dst + bs.length ≤ m.size)
    (hdisj : src + len ≤ dst ∨ dst + bs.length ≤ src) :
    readBytes (Wasm.writeBytes m dst bs) src len = readBytes m src len :=
  Wasm.Rules.readBytes_frame (writeBytes_props m dst bs hfit).2.1 hdisj

private theorem block2_eq_subarray (p : Spec.Params) (sk : Spec.Bytes) :
    (sk.drop (2 * p.n)).take (3 * p.n - 2 * p.n) = Spec.block p sk 2 := by
  simp only [Spec.block, show 3 * p.n - 2 * p.n = p.n by omega]

private theorem evalPBinOp_eq_undef_true :
    evalPBinOp .eq .undef .undef = .ok (.bool true) := rfl

private theorem evalPBinOp_eq_bytes_undef (bs : List (BitVec 8)) :
    evalPBinOp .eq (.bytes bs) .undef = .ok (.bool false) := rfl

private theorem evalPBinOp_eq_str_str (s1 s2 : String) :
    evalPBinOp .eq (.str s1) (.str s2) = .ok (.bool (s1 == s2)) := rfl

private theorem evalPBinOp_eq_undef_str (s : String) :
    evalPBinOp .eq .undef (.str s) = .ok (.bool false) := rfl

private theorem evalPBinOp_eq_bytes_str (bs : List (BitVec 8)) (s : String) :
    evalPBinOp .eq (.bytes bs) (.str s) = .ok (.bool false) := rfl

private theorem evalPBinOp_eq_nat {a b : Nat} (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) :
    evalPBinOp .eq (pNumOfNat a) (pNumOfNat b) = .ok (.bool (decide (a = b))) := by
  simp [evalPBinOp, pvalStrictEq_pNumOfNat ha hb]

private theorem evalPBinOp_neq_nat {a b : Nat} (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) :
    evalPBinOp .neq (pNumOfNat a) (pNumOfNat b) = .ok (.bool (!decide (a = b))) := by
  simp [evalPBinOp, pvalStrictEq_pNumOfNat ha hb]

private theorem peval_binop_add_nat {prog genv env st e1 e2 a b st1 st2}
    (h1 : PEvalTo prog genv env st e1 (.val (pNumOfNat a) st1))
    (h2 : PEvalTo prog genv env st1 e2 (.val (pNumOfNat b) st2))
    (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) (hab : a + b ≤ MAX_SAFE) :
    PEvalTo prog genv env st (.binop .add e1 e2) (.val (pNumOfNat (a + b)) st2) :=
  peval_binop (by decide) (by decide) h1 h2 (evalPBinOp_add_nat ha hb hab)

private theorem peval_binop_mul_nat {prog genv env st e1 e2 a b st1 st2}
    (h1 : PEvalTo prog genv env st e1 (.val (pNumOfNat a) st1))
    (h2 : PEvalTo prog genv env st1 e2 (.val (pNumOfNat b) st2))
    (ha : a ≤ MAX_SAFE) (hb : b ≤ MAX_SAFE) (hab : a * b ≤ MAX_SAFE) :
    PEvalTo prog genv env st (.binop .mul e1 e2) (.val (pNumOfNat (a * b)) st2) :=
  peval_binop (by decide) (by decide) h1 h2 (evalPBinOp_mul_nat ha hb hab)

/-! ### Public Constant-Time Traces -/

def keygenInternalTrace (C : SlhDsaWasmContract) (pid : Nat) : List WasmLeak :=
  C.keygenTrace pid ++ C.zeroScratchTrace

def signInternalTrace (C : SlhDsaWasmContract) (pid msgLen : Nat) : List WasmLeak :=
  C.prfInitTrace pid 0 0 ++
  streamPrfTrace C pid 0 0 msgLen ++
  C.prfFinalTrace pid 0 0 msgLen ++
  C.hmsgInitSignTrace pid 0 0 ++
  streamHmsgTrace C pid 0 0 msgLen ++
  C.hmsgFinalTrace pid 0 0 msgLen ++
  C.signFinishTrace pid ++
  C.zeroScratchTrace

def signTrace (C : SlhDsaWasmContract) (pid ctxLen msgLen : Nat) : List WasmLeak :=
  C.prfInitTrace pid ctxLen 1 ++
  streamPrfTrace C pid ctxLen 1 msgLen ++
  C.prfFinalTrace pid ctxLen 1 msgLen ++
  C.hmsgInitSignTrace pid ctxLen 1 ++
  streamHmsgTrace C pid ctxLen 1 msgLen ++
  C.hmsgFinalTrace pid ctxLen 1 msgLen ++
  C.signFinishTrace pid ++
  C.zeroScratchTrace

/-! ### 8.1 keygenInternal and keygen -/

private theorem bindPParams_step_none (prog : PProgram) (genv : PEnv) (f : Nat)
    (env : PEnv) (st : PubState) (nm : String) (ps : List PParam) (v : PVal) (rest : List PVal) :
    bindPParams prog genv (f + 1) env st ({ name := nm, defaultVal := none } :: ps) (v :: rest) =
    bindPParams prog genv f (pEnvDecl env nm v) st ps rest := by
  cases v <;> rfl

private theorem bindPParams_step_some_ne_undef (prog : PProgram) (genv : PEnv) (f : Nat)
    (env : PEnv) (st : PubState) (nm : String) (d : PExpr) (ps : List PParam)
    (v : PVal) (rest : List PVal) (hv : v ≠ .undef) :
    bindPParams prog genv (f + 1) env st ({ name := nm, defaultVal := some d } :: ps) (v :: rest) =
    bindPParams prog genv f (pEnvDecl env nm v) st ps rest := by
  cases v <;> first | exact absurd rfl hv | rfl

theorem keygenInternal_verified (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12)
    (skSeed skPrf pkSeed : Spec.Bytes)
    (h1 : skSeed.length = (paramOfId pid).n)
    (h2 : skPrf.length = (paramOfId pid).n)
    (h3 : pkSeed.length = (paramOfId pid).n)
    (st : PubState) (hst : PubStateOK st) :
    ∃ mem',
      let kp := Spec.slhKeygenInternal (paramOfId pid) skSeed skPrf pkSeed
      PRunsTo publicDistProgram (bootedGenv wb) "keygenInternal"
        [.str (paramNameOfId pid), .bytes skSeed, .bytes skPrf, .bytes pkSeed] st
        (.val (.obj [("secretKey", .bytes kp.1), ("publicKey", .bytes kp.2)])
          { st with wasmMem := mem', leak := st.leak ++ keygenInternalTrace C pid }) ∧
      PubStateOK { st with wasmMem := mem', leak := st.leak ++ keygenInternalTrace C pid } := by
  rcases hst with ⟨hmod, hc, _, _, hsz⟩
  have ⟨hnLo, hnHi, _⟩ := paramOfId_bounds hpid
  let p := paramOfId pid
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpsig_eq : (paramOfId pid).sigBytes = p.sigBytes := rfl
  have hnS : p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have h2nS : 2 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have h4nS : 4 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hIC : IO_CHUNK ≤ MAX_SAFE := by simp [IO_CHUNK, MAX_SAFE]
  have hIC1 : IO_CHUNK + p.n ≤ MAX_SAFE := by simp [IO_CHUNK, MAX_SAFE]; omega
  have hIC2 : IO_CHUNK + 2 * p.n ≤ MAX_SAFE := by simp [IO_CHUNK, MAX_SAFE]; omega
  have hISK : IO_SK ≤ MAX_SAFE := by simp [IO_SK, MAX_SAFE]
  have hISK4 : IO_SK + 4 * p.n ≤ MAX_SAFE := by simp [IO_SK, MAX_SAFE]; omega
  have hIPK : IO_PK ≤ MAX_SAFE := by simp [IO_PK, MAX_SAFE]
  have hIPK2 : IO_PK + 2 * p.n ≤ MAX_SAFE := by simp [IO_PK, MAX_SAFE]; omega
  have hfit1 : IO_CHUNK + skSeed.length ≤ st.wasmMem.size := by rw [hsz, h1]; simp [IO_CHUNK]; omega
  let m1 := Wasm.writeBytes st.wasmMem IO_CHUNK skSeed
  have hsz1 : m1.size = 4 * 65536 := (writeBytes_preserves_size hfit1).trans hsz
  have hc1 : SlhConstantsOK m1 := writeBytes_preserves_slhConstantsOK hc (by decide) hfit1
  have hfit2 : IO_CHUNK + p.n + skPrf.length ≤ m1.size := by rw [hsz1, h2]; simp [IO_CHUNK]; omega
  let m2 := Wasm.writeBytes m1 (IO_CHUNK + p.n) skPrf
  have hsz2 : m2.size = 4 * 65536 := (writeBytes_preserves_size hfit2).trans hsz1
  have hc2 : SlhConstantsOK m2 := writeBytes_preserves_slhConstantsOK hc1 (by simp [FULL_SCRATCH_BASE, IO_CHUNK]; omega) hfit2
  have hfit3 : IO_CHUNK + 2 * p.n + pkSeed.length ≤ m2.size := by rw [hsz2, h3]; simp [IO_CHUNK]; omega
  let m3 := Wasm.writeBytes m2 (IO_CHUNK + 2 * p.n) pkSeed
  have hsz3 : m3.size = 4 * 65536 := (writeBytes_preserves_size hfit3).trans hsz2
  have hc3 : SlhConstantsOK m3 := writeBytes_preserves_slhConstantsOK hc2 (by simp [FULL_SCRATCH_BASE, IO_CHUNK]; omega) hfit3
  have h1p : skSeed.length = p.n := h1
  have h2p : skPrf.length = p.n := h2
  have h3p : pkSeed.length = p.n := h3
  have hrb1 : readBytes m3 IO_CHUNK p.n = skSeed := by
    rw [readBytes_writeBytes_disjoint hfit3 (Or.inl (by omega)),
        readBytes_writeBytes_disjoint hfit2 (Or.inl (by omega)),
        ← h1p, writeBytes_readBytes_eq _ _ _ hfit1]
  have hrb2 : readBytes m3 (IO_CHUNK + p.n) p.n = skPrf := by
    rw [readBytes_writeBytes_disjoint hfit3 (Or.inl (by omega))]
    have h := writeBytes_readBytes_eq m1 (IO_CHUNK + p.n) skPrf hfit2
    rw [h2p] at h; exact h
  have hrb3 : readBytes m3 (IO_CHUNK + 2 * p.n) p.n = pkSeed := by
    have h := writeBytes_readBytes_eq m2 (IO_CHUNK + 2 * p.n) pkSeed hfit3
    rw [h3p] at h; exact h
  obtain ⟨m4, hkg, hc4, hsz4, hskOut, hpkOut⟩ :=
    C.keygen_internal pid hpid m3 skSeed skPrf pkSeed hc3 hsz3 h1 h2 h3 hrb1 hrb2 hrb3
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "name" (.str (paramNameOfId pid)))
    "skSeed" (.bytes skSeed)) "skPrf" (.bytes skPrf)) "pkSeed" (.bytes pkSeed)
  let env1 := pEnvDecl env0 "p" (paramObjVal pid)
  let env2 := pEnvDecl env1 "pid" (pNumOfNat pid)
  let st4 : PubState := { st with wasmMem := m4, leak := st.leak ++ C.keygenTrace pid }
  obtain ⟨m5, hfin, hinv5⟩ := finallyWipe_verified C wb env2 st4 rfl rfl rfl rfl hmod hc4 hsz4
  refine ⟨m5, ?_, ⟨hmod, hinv5⟩⟩
  have hst5eq : ({ st4 with wasmMem := m5, leak := st4.leak ++ C.zeroScratchTrace } : PubState) =
      { st with wasmMem := m5, leak := st.leak ++ keygenInternalTrace C pid } := by
    simp [st4, keygenInternalTrace, List.append_assoc]
  refine pruns_of_body (fn := fn_keygenInternal) (env0 := env0) (st1 := st)
    (bodyRes := .ret (.obj [("secretKey", .bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).1),
                            ("publicKey", .bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).2)])
      { st with wasmMem := m5, leak := st.leak ++ keygenInternalTrace C pid }) ?_ ?_ ?_ ?_
  · rfl
  · exact ⟨6, rfl⟩
  · unfold fn_keygenInternal; dsimp only
    apply peval_stmts_cons_next (env1 := env1) (st1 := st)
    · apply pexec_decl
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .str (paramNameOfId pid)) rfl) peval_exprs_nil)
        (getParameters_valid wb st pid hpid)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_decl
      have hidx := peval_index_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env1) (st := st)
        (peval_var (name := "PARAMETER_IDS") (v := .obj parameterIdsFields) rfl)
        (peval_var (name := "name") (v := .str (paramNameOfId pid)) rfl)
      simpa [parameterIds_get pid hpid] using hidx
    have hpn : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "n") (.val (pNumOfNat p.n) st) := by
      simpa [paramObjVal, paramObjFields_n] using
        peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
          (field := "n") (peval_var (v := paramObjVal pid) rfl)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_expr
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes skSeed) rfl)
          (peval_exprs_cons peval_str (peval_exprs_cons hpn peval_exprs_nil)))
        (assertBytes_ok_exact wb st skSeed "skSeed" p.n h1 hnS)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_expr
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes skPrf) rfl)
          (peval_exprs_cons peval_str (peval_exprs_cons hpn peval_exprs_nil)))
        (assertBytes_ok_exact wb st skPrf "skPrf" p.n h2 hnS)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_expr
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes pkSeed) rfl)
          (peval_exprs_cons peval_str (peval_exprs_cons hpn peval_exprs_nil)))
        (assertBytes_ok_exact wb st pkSeed "pkSeed" p.n h3 hnS)
    apply peval_stmts_cons_ret
    apply pexec_tryFinally_ret (st1 := st4) (envFin2 := env2)
      (st2 := { st with wasmMem := m5, leak := st.leak ++ keygenInternalTrace C pid })
    · let st1 : PubState := { st with wasmMem := m1 }
      let st2 : PubState := { st with wasmMem := m2 }
      let st3 : PubState := { st with wasmMem := m3 }
      have hpnAt : ∀ stX, PEvalTo publicDistProgram (bootedGenv wb) env2 stX (.prop (.var "p") "n") (.val (pNumOfNat p.n) stX) := by
        intro stX
        simpa [paramObjVal, paramObjFields_n] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := stX)
            (field := "n") (peval_var (v := paramObjVal pid) rfl)
      have hOff1 : ∀ stX, PEvalTo publicDistProgram (bootedGenv wb) env2 stX
          (.binop .add (.var "IO_CHUNK") (.prop (.var "p") "n")) (.val (pNumOfNat (IO_CHUNK + p.n)) stX) :=
        fun stX => peval_binop_add_nat (peval_var (v := pNumOfNat IO_CHUNK) rfl) (hpnAt stX) hIC hnS hIC1
      have hOff2 : ∀ stX, PEvalTo publicDistProgram (bootedGenv wb) env2 stX
          (.binop .add (.var "IO_CHUNK") (.binop .mul (.num 2) (.prop (.var "p") "n")))
          (.val (pNumOfNat (IO_CHUNK + 2 * p.n)) stX) :=
        fun stX => peval_binop_add_nat (peval_var (v := pNumOfNat IO_CHUNK) rfl)
          (peval_binop_mul_nat peval_num (hpnAt stX) (by simp [MAX_SAFE]) hnS h2nS) hIC h2nS hIC2
      apply peval_stmts_cons_next (env1 := env2) (st1 := st1)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes skSeed) rfl)
            (peval_exprs_cons (peval_var (v := pNumOfNat IO_CHUNK) rfl) peval_exprs_nil))
          hIC hfit1
      apply peval_stmts_cons_next (env1 := env2) (st1 := st2)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes skPrf) rfl)
            (peval_exprs_cons (hOff1 st1) peval_exprs_nil))
          hIC1 hfit2
      apply peval_stmts_cons_next (env1 := env2) (st1 := st3)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes pkSeed) rfl)
            (peval_exprs_cons (hOff2 st2) peval_exprs_nil))
          hIC2 hfit3
      apply peval_stmts_cons_next (env1 := env2) (st1 := st4)
      · apply pexec_expr
        have h4 := peval_wasmExport_void (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env2) (st := st3)
          (ns := [pid, IO_CHUNK, IO_CHUNK + p.n, IO_CHUNK + 2 * p.n, IO_SK, IO_PK])
          (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (name := "IO_CHUNK") (v := pNumOfNat IO_CHUNK) rfl)
              (peval_exprs_cons (hOff1 st3)
                (peval_exprs_cons (hOff2 st3)
                  (peval_exprs_cons (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl)
                    (peval_exprs_cons (peval_var (name := "IO_PK") (v := pNumOfNat IO_PK) rfl) peval_exprs_nil))))))
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [U32_MOD, IO_CHUNK, IO_SK, IO_PK] <;> omega)
          hmod hkg
        simpa [st3, st4] using h4
      let env3 := pEnvDecl env2 "secretKey" (.bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).1)
      let env4 := pEnvDecl env3 "publicKey" (.bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).2)
      apply peval_stmts_cons_next (env1 := env3) (st1 := st4)
      · apply pexec_decl
        have hskB : PEvalTo publicDistProgram (bootedGenv wb) env2 st4 (.prop (.var "p") "secretKeyBytes")
            (.val (pNumOfNat (4 * p.n)) st4) := by
          simpa [paramObjVal, paramObjFields_skBytes] using
            peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st4)
              (field := "secretKeyBytes") (peval_var (v := paramObjVal pid) rfl)
        have hEnd := peval_binop_add_nat (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl) hskB hISK h4nS hISK4
        have hsl := peval_mcall_memView_slice (peval_var (name := "memView") (v := .memView) rfl)
          (peval_exprs_cons (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl) (peval_exprs_cons hEnd peval_exprs_nil))
          hISK hISK4 (by omega) (by dsimp only [st4]; rw [hsz4]; simp [IO_SK]; omega)
        simpa [st4, p, Nat.add_sub_cancel_left, hskOut] using hsl
      apply peval_stmts_cons_next (env1 := env4) (st1 := st4)
      · apply pexec_decl
        have hpkB : PEvalTo publicDistProgram (bootedGenv wb) env3 st4 (.prop (.var "p") "publicKeyBytes")
            (.val (pNumOfNat (2 * p.n)) st4) := by
          simpa [paramObjVal, paramObjFields_pkBytes] using
            peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env3) (st := st4)
              (field := "publicKeyBytes") (peval_var (v := paramObjVal pid) rfl)
        have hEnd := peval_binop_add_nat (peval_var (name := "IO_PK") (v := pNumOfNat IO_PK) rfl) hpkB hIPK h2nS hIPK2
        have hsl := peval_mcall_memView_slice (peval_var (name := "memView") (v := .memView) rfl)
          (peval_exprs_cons (peval_var (name := "IO_PK") (v := pNumOfNat IO_PK) rfl) (peval_exprs_cons hEnd peval_exprs_nil))
          hIPK hIPK2 (by omega) (by dsimp only [st4]; rw [hsz4]; simp [IO_PK]; omega)
        simpa [st4, p, Nat.add_sub_cancel_left, hpkOut] using hsl
      apply peval_stmts_cons_ret
      apply pexec_ret
      exact peval_obj_pair
        (peval_var (v := .bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).1) rfl)
        (peval_var (v := .bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).2) rfl)
    · simpa [finallyWipeStmts, hst5eq] using hfin
  · rfl

theorem keygen_verified (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12)
    (skSeed skPrf pkSeed : Spec.Bytes) (restRng : List (List (BitVec 8)))
    (h1 : skSeed.length = (paramOfId pid).n)
    (h2 : skPrf.length = (paramOfId pid).n)
    (h3 : pkSeed.length = (paramOfId pid).n)
    (st : PubState) (hst : PubStateOK st)
    (htape : st.rngTape = skSeed :: skPrf :: pkSeed :: restRng) :
    ∃ mem',
      let kp := Spec.slhKeygenInternal (paramOfId pid) skSeed skPrf pkSeed
      let st' : PubState := { st with wasmMem := mem', rngTape := restRng, leak := st.leak ++ keygenInternalTrace C pid }
      PRunsTo publicDistProgram (bootedGenv wb) "keygen" [.str (paramNameOfId pid)] st
        (.val (.obj [("secretKey", .bytes kp.1), ("publicKey", .bytes kp.2)]) st') ∧
      PubStateOK st' := by
  rcases hst with ⟨hmod, hc, _, _, hsz⟩
  have ⟨hnLo, hnHi, _⟩ := paramOfId_bounds hpid
  let p := paramOfId pid
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpsig_eq : (paramOfId pid).sigBytes = p.sigBytes := rfl
  have hnS : p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have h2nS : 2 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have h4nS : 4 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hIC : IO_CHUNK ≤ MAX_SAFE := by simp [IO_CHUNK, MAX_SAFE]
  have hIC1 : IO_CHUNK + p.n ≤ MAX_SAFE := by simp [IO_CHUNK, MAX_SAFE]; omega
  have hIC2 : IO_CHUNK + 2 * p.n ≤ MAX_SAFE := by simp [IO_CHUNK, MAX_SAFE]; omega
  have hISK : IO_SK ≤ MAX_SAFE := by simp [IO_SK, MAX_SAFE]
  have hISK4 : IO_SK + 4 * p.n ≤ MAX_SAFE := by simp [IO_SK, MAX_SAFE]; omega
  have hIPK : IO_PK ≤ MAX_SAFE := by simp [IO_PK, MAX_SAFE]
  have hIPK2 : IO_PK + 2 * p.n ≤ MAX_SAFE := by simp [IO_PK, MAX_SAFE]; omega
  have hfit1 : IO_CHUNK + skSeed.length ≤ st.wasmMem.size := by rw [hsz, h1]; simp [IO_CHUNK]; omega
  let m1 := Wasm.writeBytes st.wasmMem IO_CHUNK skSeed
  have hsz1 : m1.size = 4 * 65536 := (writeBytes_preserves_size hfit1).trans hsz
  have hc1 : SlhConstantsOK m1 := writeBytes_preserves_slhConstantsOK hc (by decide) hfit1
  have hfit2 : IO_CHUNK + p.n + skPrf.length ≤ m1.size := by rw [hsz1, h2]; simp [IO_CHUNK]; omega
  let m2 := Wasm.writeBytes m1 (IO_CHUNK + p.n) skPrf
  have hsz2 : m2.size = 4 * 65536 := (writeBytes_preserves_size hfit2).trans hsz1
  have hc2 : SlhConstantsOK m2 := writeBytes_preserves_slhConstantsOK hc1 (by simp [FULL_SCRATCH_BASE, IO_CHUNK]; omega) hfit2
  have hfit3 : IO_CHUNK + 2 * p.n + pkSeed.length ≤ m2.size := by rw [hsz2, h3]; simp [IO_CHUNK]; omega
  let m3 := Wasm.writeBytes m2 (IO_CHUNK + 2 * p.n) pkSeed
  have hsz3 : m3.size = 4 * 65536 := (writeBytes_preserves_size hfit3).trans hsz2
  have hc3 : SlhConstantsOK m3 := writeBytes_preserves_slhConstantsOK hc2 (by simp [FULL_SCRATCH_BASE, IO_CHUNK]; omega) hfit3
  have h1p : skSeed.length = p.n := h1
  have h2p : skPrf.length = p.n := h2
  have h3p : pkSeed.length = p.n := h3
  have hrb1 : readBytes m3 IO_CHUNK p.n = skSeed := by
    rw [readBytes_writeBytes_disjoint hfit3 (Or.inl (by omega)),
        readBytes_writeBytes_disjoint hfit2 (Or.inl (by omega)),
        ← h1p, writeBytes_readBytes_eq _ _ _ hfit1]
  have hrb2 : readBytes m3 (IO_CHUNK + p.n) p.n = skPrf := by
    rw [readBytes_writeBytes_disjoint hfit3 (Or.inl (by omega))]
    have h := writeBytes_readBytes_eq m1 (IO_CHUNK + p.n) skPrf hfit2
    rw [h2p] at h; exact h
  have hrb3 : readBytes m3 (IO_CHUNK + 2 * p.n) p.n = pkSeed := by
    have h := writeBytes_readBytes_eq m2 (IO_CHUNK + 2 * p.n) pkSeed hfit3
    rw [h3p] at h; exact h
  obtain ⟨m4, hkg, hc4, hsz4, hskOut, hpkOut⟩ :=
    C.keygen_internal pid hpid m3 skSeed skPrf pkSeed hc3 hsz3 h1 h2 h3 hrb1 hrb2 hrb3
  let env0 := pEnvDecl (bootedGenv wb) "name" (.str (paramNameOfId pid))
  let env1 := pEnvDecl env0 "p" (paramObjVal pid)
  let env2 := pEnvDecl env1 "pid" (pNumOfNat pid)
  let st4 : PubState := { st with wasmMem := m4, rngTape := restRng, leak := st.leak ++ C.keygenTrace pid }
  obtain ⟨m5, hfin, hinv5⟩ := finallyWipe_verified C wb env2 st4 rfl rfl rfl rfl hmod hc4 hsz4
  refine ⟨m5, ?_, ⟨hmod, hinv5⟩⟩
  have hst5eq : ({ st4 with wasmMem := m5, leak := st4.leak ++ C.zeroScratchTrace } : PubState) =
      { st with wasmMem := m5, rngTape := restRng, leak := st.leak ++ keygenInternalTrace C pid } := by
    simp [st4, keygenInternalTrace, List.append_assoc]
  refine pruns_of_body (fn := fn_keygen) (env0 := env0) (st1 := st)
    (bodyRes := .ret (.obj [("secretKey", .bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).1),
                            ("publicKey", .bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).2)])
      { st with wasmMem := m5, rngTape := restRng, leak := st.leak ++ keygenInternalTrace C pid }) ?_ ?_ ?_ ?_
  · rfl
  · exact ⟨3, rfl⟩
  · unfold fn_keygen; dsimp only
    apply peval_stmts_cons_next (env1 := env1) (st1 := st)
    · apply pexec_decl
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .str (paramNameOfId pid)) rfl) peval_exprs_nil)
        (getParameters_valid wb st pid hpid)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_decl
      have hidx := peval_index_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env1) (st := st)
        (peval_var (name := "PARAMETER_IDS") (v := .obj parameterIdsFields) rfl)
        (peval_var (name := "name") (v := .str (paramNameOfId pid)) rfl)
      simpa [parameterIds_get pid hpid] using hidx
    apply peval_stmts_cons_ret
    apply pexec_tryFinally_ret (st1 := st4) (envFin2 := env2)
      (st2 := { st with wasmMem := m5, rngTape := restRng, leak := st.leak ++ keygenInternalTrace C pid })
    · let st1 : PubState := { st with wasmMem := m1, rngTape := skPrf :: pkSeed :: restRng }
      let st2 : PubState := { st with wasmMem := m2, rngTape := pkSeed :: restRng }
      let st3 : PubState := { st with wasmMem := m3, rngTape := restRng }
      have hpnAt : ∀ stX, PEvalTo publicDistProgram (bootedGenv wb) env2 stX (.prop (.var "p") "n") (.val (pNumOfNat p.n) stX) := by
        intro stX
        simpa [paramObjVal, paramObjFields_n] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := stX)
            (field := "n") (peval_var (v := paramObjVal pid) rfl)
      have hOff1 : ∀ stX, PEvalTo publicDistProgram (bootedGenv wb) env2 stX
          (.binop .add (.var "IO_CHUNK") (.prop (.var "p") "n")) (.val (pNumOfNat (IO_CHUNK + p.n)) stX) :=
        fun stX => peval_binop_add_nat (peval_var (v := pNumOfNat IO_CHUNK) rfl) (hpnAt stX) hIC hnS hIC1
      have hOff2 : ∀ stX, PEvalTo publicDistProgram (bootedGenv wb) env2 stX
          (.binop .add (.var "IO_CHUNK") (.binop .mul (.num 2) (.prop (.var "p") "n")))
          (.val (pNumOfNat (IO_CHUNK + 2 * p.n)) stX) :=
        fun stX => peval_binop_add_nat (peval_var (v := pNumOfNat IO_CHUNK) rfl)
          (peval_binop_mul_nat peval_num (hpnAt stX) (by simp [MAX_SAFE]) hnS h2nS) hIC h2nS hIC2
      apply peval_stmts_cons_next (env1 := env2) (st1 := st1)
      · apply pexec_expr
        exact peval_call_randomFillSync
          (peval_exprs_cons (peval_var (v := .memView) rfl)
            (peval_exprs_cons (peval_var (v := pNumOfNat IO_CHUNK) rfl)
              (peval_exprs_cons (hpnAt st) peval_exprs_nil)))
          hIC hnS htape h1 (by rw [← h1p]; exact hfit1)
      apply peval_stmts_cons_next (env1 := env2) (st1 := st2)
      · apply pexec_expr
        exact peval_call_randomFillSync
          (peval_exprs_cons (peval_var (v := .memView) rfl)
            (peval_exprs_cons (hOff1 st1)
              (peval_exprs_cons (hpnAt st1) peval_exprs_nil)))
          hIC1 hnS rfl h2 (by dsimp only [st1]; omega)
      apply peval_stmts_cons_next (env1 := env2) (st1 := st3)
      · apply pexec_expr
        exact peval_call_randomFillSync
          (peval_exprs_cons (peval_var (v := .memView) rfl)
            (peval_exprs_cons (hOff2 st2)
              (peval_exprs_cons (hpnAt st2) peval_exprs_nil)))
          hIC2 hnS rfl h3 (by dsimp only [st2]; omega)
      apply peval_stmts_cons_next (env1 := env2) (st1 := st4)
      · apply pexec_expr
        have h4 := peval_wasmExport_void (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env2) (st := st3)
          (ns := [pid, IO_CHUNK, IO_CHUNK + p.n, IO_CHUNK + 2 * p.n, IO_SK, IO_PK])
          (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (name := "IO_CHUNK") (v := pNumOfNat IO_CHUNK) rfl)
              (peval_exprs_cons (hOff1 st3)
                (peval_exprs_cons (hOff2 st3)
                  (peval_exprs_cons (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl)
                    (peval_exprs_cons (peval_var (name := "IO_PK") (v := pNumOfNat IO_PK) rfl) peval_exprs_nil))))))
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [U32_MOD, IO_CHUNK, IO_SK, IO_PK] <;> omega)
          hmod hkg
        simpa [st3, st4] using h4
      let env3 := pEnvDecl env2 "secretKey" (.bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).1)
      let env4 := pEnvDecl env3 "publicKey" (.bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).2)
      apply peval_stmts_cons_next (env1 := env3) (st1 := st4)
      · apply pexec_decl
        have hskB : PEvalTo publicDistProgram (bootedGenv wb) env2 st4 (.prop (.var "p") "secretKeyBytes")
            (.val (pNumOfNat (4 * p.n)) st4) := by
          simpa [paramObjVal, paramObjFields_skBytes] using
            peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st4)
              (field := "secretKeyBytes") (peval_var (v := paramObjVal pid) rfl)
        have hEnd := peval_binop_add_nat (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl) hskB hISK h4nS hISK4
        have hsl := peval_mcall_memView_slice (peval_var (name := "memView") (v := .memView) rfl)
          (peval_exprs_cons (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl) (peval_exprs_cons hEnd peval_exprs_nil))
          hISK hISK4 (by omega) (by dsimp only [st4]; rw [hsz4]; simp [IO_SK]; omega)
        simpa [st4, p, Nat.add_sub_cancel_left, hskOut] using hsl
      apply peval_stmts_cons_next (env1 := env4) (st1 := st4)
      · apply pexec_decl
        have hpkB : PEvalTo publicDistProgram (bootedGenv wb) env3 st4 (.prop (.var "p") "publicKeyBytes")
            (.val (pNumOfNat (2 * p.n)) st4) := by
          simpa [paramObjVal, paramObjFields_pkBytes] using
            peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env3) (st := st4)
              (field := "publicKeyBytes") (peval_var (v := paramObjVal pid) rfl)
        have hEnd := peval_binop_add_nat (peval_var (name := "IO_PK") (v := pNumOfNat IO_PK) rfl) hpkB hIPK h2nS hIPK2
        have hsl := peval_mcall_memView_slice (peval_var (name := "memView") (v := .memView) rfl)
          (peval_exprs_cons (peval_var (name := "IO_PK") (v := pNumOfNat IO_PK) rfl) (peval_exprs_cons hEnd peval_exprs_nil))
          hIPK hIPK2 (by omega) (by dsimp only [st4]; rw [hsz4]; simp [IO_PK]; omega)
        simpa [st4, p, Nat.add_sub_cancel_left, hpkOut] using hsl
      apply peval_stmts_cons_ret
      apply pexec_ret
      exact peval_obj_pair
        (peval_var (v := .bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).1) rfl)
        (peval_var (v := .bytes (Spec.slhKeygenInternal p skSeed skPrf pkSeed).2) rfl)
    · simpa [finallyWipeStmts, hst5eq] using hfin
  · rfl

/-! ### 8.2 signInternal and sign -/

theorem signInternal_verified (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12)
    (msg sk : Spec.Bytes) (optRand : Option Spec.Bytes)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hsk : sk.length = 4 * (paramOfId pid).n)
    (hrand : ∀ r, optRand = some r → r.length = (paramOfId pid).n)
    (st : PubState) (hst : PubStateOK st) :
    let p := paramOfId pid
    let addrnd := optRand.getD (Spec.block p sk 2)
    let optArg : PVal := optRandVal optRand
    ∃ mem',
      let st' : PubState := { st with wasmMem := mem', leak := st.leak ++ signInternalTrace C pid msg.length }
      PRunsTo publicDistProgram (bootedGenv wb) "signInternal"
        [.str (paramNameOfId pid), .bytes msg, .bytes sk, optArg] st
        (.val (.bytes (Spec.slhSignInternal p msg sk addrnd)) st') ∧
      PubStateOK st' := by
  rcases hst with ⟨hmod, hc, _, _, hsz⟩
  have ⟨hnLo, hnHi, hsigHi⟩ := paramOfId_bounds hpid
  let p := paramOfId pid
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpsig_eq : (paramOfId pid).sigBytes = p.sigBytes := rfl
  let addrnd := optRand.getD (Spec.block p sk 2)
  let optArg : PVal := optRandVal optRand
  have haddrndLen : addrnd.length = p.n := by
    cases optRand with
    | none => simp [addrnd, Spec.block, hsk]; omega
    | some r => exact hrand r rfl
  have hnS : p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have h2nS : 2 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have h3nS : 3 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have h4nS : 4 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hsigS : p.sigBytes ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hISK : IO_SK ≤ MAX_SAFE := by simp [IO_SK, MAX_SAFE]
  have hIRAND : IO_RAND ≤ MAX_SAFE := by simp [IO_RAND, MAX_SAFE]
  have hISIG : IO_SIG ≤ MAX_SAFE := by simp [IO_SIG, MAX_SAFE]
  have hISIGe : IO_SIG + p.sigBytes ≤ MAX_SAFE := by simp [IO_SIG, MAX_SAFE]; omega
  have hfitSk : IO_SK + sk.length ≤ st.wasmMem.size := by rw [hsz, hsk]; simp [IO_SK]; omega
  let m1 := Wasm.writeBytes st.wasmMem IO_SK sk
  have hsz1 : m1.size = 4 * 65536 := (writeBytes_preserves_size hfitSk).trans hsz
  have hc1 : SlhConstantsOK m1 := writeBytes_preserves_slhConstantsOK hc (by decide) hfitSk
  have hfitRand : IO_RAND + addrnd.length ≤ m1.size := by rw [hsz1, haddrndLen]; simp [IO_RAND]; omega
  let m2 := Wasm.writeBytes m1 IO_RAND addrnd
  have hsz2 : m2.size = 4 * 65536 := (writeBytes_preserves_size hfitRand).trans hsz1
  have hc2 : SlhConstantsOK m2 := writeBytes_preserves_slhConstantsOK hc1 (by decide) hfitRand
  have hrbSk2 : readBytes m2 IO_SK (4 * p.n) = sk := by
    rw [readBytes_writeBytes_disjoint hfitRand (Or.inl (by simp [IO_SK, IO_RAND]; omega)),
        ← hsk, writeBytes_readBytes_eq _ _ _ hfitSk]
  have hrbRand2 : readBytes m2 IO_RAND p.n = addrnd := by
    rw [← haddrndLen, writeBytes_readBytes_eq _ _ _ hfitRand]
  have hctx0 : (0 = 0 ∧ ([] : Spec.Bytes) = [] ∨ 0 = 1 ∧ ([] : Spec.Bytes).length ≤ 255) := Or.inl ⟨rfl, rfl⟩
  obtain ⟨m3, hprfInit, hc3, hsz3, hfr3, hprfInv3⟩ :=
    C.prfmsg_init pid hpid m2 sk addrnd [] 0 hc2 hsz2 hctx0 hsk haddrndLen hrbSk2 hrbRand2 (by intro h; cases h)
  let st3 : PubState := { st with wasmMem := m3, leak := st.leak ++ C.prfInitTrace pid 0 0 }
  obtain ⟨m4, hstrPrf, hc4, hsz4, hfr4, hprfInv4⟩ :=
    streamMessage_prf_verified C wb pid hpid sk addrnd [] msg 0 hctx0 hmsg st3 hmod hc3 hsz3 hprfInv3
  obtain ⟨m5, hprfFin, hc5, hsz5, hfr5, hprfDone5⟩ :=
    C.prfmsg_final pid hpid m4 sk addrnd [] msg 0 hc4 hsz4 hctx0 hmsg hprfInv4
  have hrbSk5 : readBytes m5 IO_SK (4 * p.n) = sk := by
    rw [Wasm.Rules.readBytes_frame hfr5 (Or.inr (by simp [IO_BASE, IO_SK])),
        Wasm.Rules.readBytes_frame hfr4 (Or.inr (by simp [IO_SIG, IO_SK])),
        Wasm.Rules.readBytes_frame hfr3 (Or.inr (by simp [IO_BASE, IO_SK])),
        hrbSk2]
  have hrLen : (Spec.PRFmsg p (Spec.block p sk 1) addrnd msg).length = p.n :=
    Proofs.Hashes.PRFmsg_length (paramOfId_valid hpid) _ _ _
  obtain ⟨m6, hhmsgInit, hc6, hsz6, hfr6, hhmsgInv6⟩ :=
    C.hmsg_init_sign pid hpid m5 (Spec.PRFmsg p (Spec.block p sk 1) addrnd msg) sk [] 0
      hc5 hsz5 hctx0 hrLen hsk (by simpa using hprfDone5) hrbSk5 (by intro h; cases h)
  let st6 : PubState := { st with
    wasmMem := m6,
    leak := st.leak ++ C.prfInitTrace pid 0 0 ++ streamPrfTrace C pid 0 0 msg.length ++
            C.prfFinalTrace pid 0 0 msg.length ++ C.hmsgInitSignTrace pid 0 0 }
  obtain ⟨m7, hstrHmsg, hc7, hsz7, hfr7, hhmsgInv7⟩ :=
    streamMessage_hmsg_verified C wb pid hpid (Spec.PRFmsg p (Spec.block p sk 1) addrnd msg)
      (Spec.block p sk 2) (Spec.block p sk 3) [] msg 0 hctx0 hmsg st6 hmod hc6 hsz6 hhmsgInv6
  obtain ⟨m8, hhmsgFin, hc8, hsz8, hfr8, hhmsgDone8⟩ :=
    C.hmsg_final pid hpid m7 (Spec.PRFmsg p (Spec.block p sk 1) addrnd msg)
      (Spec.block p sk 2) (Spec.block p sk 3) [] msg 0 hc7 hsz7 hctx0 hmsg hhmsgInv7
  have hrbSk8 : readBytes m8 IO_SK (4 * p.n) = sk := by
    rw [Wasm.Rules.readBytes_frame hfr8 (Or.inr (by simp [IO_BASE, IO_SK])),
        Wasm.Rules.readBytes_frame hfr7 (Or.inr (by simp [IO_SIG, IO_SK])),
        Wasm.Rules.readBytes_frame hfr6 (Or.inr (by simp [IO_BASE, IO_SK])),
        hrbSk5]
  obtain ⟨m9, hsignFin, hc9, hsz9, hsigOut9⟩ :=
    C.sign_finish pid hpid m8 sk addrnd msg hc8 hsz8 hsk haddrndLen (by simpa using hhmsgDone8) hrbSk8
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "name" (.str (paramNameOfId pid)))
    "message" (.bytes msg)) "secretKey" (.bytes sk)) "optRand" optArg
  let env1 := pEnvDecl env0 "p" (paramObjVal pid)
  let env2 := pEnvDecl env1 "pid" (pNumOfNat pid)
  let env3 := pEnvDecl env2 "randomness" (.bytes addrnd)
  let st9 : PubState := { st with
    wasmMem := m9,
    leak := st.leak ++ C.prfInitTrace pid 0 0 ++ streamPrfTrace C pid 0 0 msg.length ++
            C.prfFinalTrace pid 0 0 msg.length ++ C.hmsgInitSignTrace pid 0 0 ++
            streamHmsgTrace C pid 0 0 msg.length ++ C.hmsgFinalTrace pid 0 0 msg.length ++
            C.signFinishTrace pid }
  obtain ⟨m10, hfin, hinv10⟩ := finallyWipe_verified C wb env3 st9 rfl rfl rfl rfl hmod hc9 hsz9
  refine ⟨m10, ?_, ⟨hmod, hinv10⟩⟩
  have hst10eq : ({ st9 with wasmMem := m10, leak := st9.leak ++ C.zeroScratchTrace } : PubState) =
      { st with wasmMem := m10, leak := st.leak ++ signInternalTrace C pid msg.length } := by
    simp [st9, signInternalTrace, List.append_assoc]
  refine pruns_of_body (fn := fn_signInternal) (env0 := env0) (st1 := st)
    (bodyRes := .ret (.bytes (Spec.slhSignInternal p msg sk addrnd))
      { st with wasmMem := m10, leak := st.leak ++ signInternalTrace C pid msg.length }) ?_ ?_ ?_ ?_
  · rfl
  · exact ⟨6, by simp only [fn_signInternal, bindPParams_step_none]; rfl⟩
  · unfold fn_signInternal; dsimp only
    apply peval_stmts_cons_next (env1 := env1) (st1 := st)
    · apply pexec_decl
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .str (paramNameOfId pid)) rfl) peval_exprs_nil)
        (getParameters_valid wb st pid hpid)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_decl
      have hidx := peval_index_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env1) (st := st)
        (peval_var (name := "PARAMETER_IDS") (v := .obj parameterIdsFields) rfl)
        (peval_var (name := "name") (v := .str (paramNameOfId pid)) rfl)
      simpa [parameterIds_get pid hpid] using hidx
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_expr
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes msg) rfl) (peval_exprs_cons peval_str peval_exprs_nil))
        (assertBytes_ok_unbounded wb st msg "message")
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_expr
      have hskB : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "secretKeyBytes")
          (.val (pNumOfNat (4 * p.n)) st) := by
        simpa [paramObjVal, paramObjFields_skBytes] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
            (field := "secretKeyBytes") (peval_var (v := paramObjVal pid) rfl)
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes sk) rfl)
          (peval_exprs_cons peval_str (peval_exprs_cons hskB peval_exprs_nil)))
        (assertBytes_ok_exact wb st sk "secretKey" (4 * p.n) hsk h4nS)
    apply peval_stmts_cons_next (env1 := env3) (st1 := st)
    · apply pexec_decl
      cases optRand with
      | none =>
          have hpn : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "n") (.val (pNumOfNat p.n) st) := by
            simpa [paramObjVal, paramObjFields_n] using
              peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
                (field := "n") (peval_var (v := paramObjVal pid) rfl)
          have hsub := peval_mcall_subarray (peval_var (name := "secretKey") (v := .bytes sk) rfl)
            (peval_exprs_cons (peval_binop_mul_nat peval_num hpn (by simp [MAX_SAFE]) hnS h2nS)
              (peval_exprs_cons (peval_binop_mul_nat peval_num hpn (by simp [MAX_SAFE]) hnS h3nS) peval_exprs_nil))
            h2nS h3nS (by omega) (by omega)
          apply peval_cond_true
          · exact peval_binop (by decide) (by decide) (peval_var (v := .undef) rfl) peval_undef evalPBinOp_eq_undef_true
          · simpa [addrnd, block2_eq_subarray] using hsub
      | some r =>
          apply peval_cond_false
          · exact peval_binop (by decide) (by decide) (peval_var (v := .bytes r) rfl) peval_undef (evalPBinOp_eq_bytes_undef r)
          · exact peval_var (v := .bytes r) rfl
    apply peval_stmts_cons_next (env1 := env3) (st1 := st)
    · apply pexec_expr
      have hpn : PEvalTo publicDistProgram (bootedGenv wb) env3 st (.prop (.var "p") "n") (.val (pNumOfNat p.n) st) := by
        simpa [paramObjVal, paramObjFields_n] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env3) (st := st)
            (field := "n") (peval_var (v := paramObjVal pid) rfl)
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes addrnd) rfl)
          (peval_exprs_cons peval_str (peval_exprs_cons hpn peval_exprs_nil)))
        (assertBytes_ok_exact wb st addrnd "optRand" p.n haddrndLen hnS)
    apply peval_stmts_cons_ret
    apply pexec_tryFinally_ret (st1 := st9) (envFin2 := env3)
      (st2 := { st with wasmMem := m10, leak := st.leak ++ signInternalTrace C pid msg.length })
    · let st1 : PubState := { st with wasmMem := m1 }
      let st2 : PubState := { st with wasmMem := m2 }
      let st4 : PubState := { st3 with wasmMem := m4, leak := st3.leak ++ streamPrfTrace C pid 0 0 msg.length }
      let st5 : PubState := { st4 with wasmMem := m5, leak := st4.leak ++ C.prfFinalTrace pid 0 0 msg.length }
      let st7 : PubState := { st6 with wasmMem := m7, leak := st6.leak ++ streamHmsgTrace C pid 0 0 msg.length }
      let st8 : PubState := { st7 with wasmMem := m8, leak := st7.leak ++ C.hmsgFinalTrace pid 0 0 msg.length }
      apply peval_stmts_cons_next (env1 := env3) (st1 := st1)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes sk) rfl)
            (peval_exprs_cons (peval_var (v := pNumOfNat IO_SK) rfl) peval_exprs_nil))
          hISK hfitSk
      apply peval_stmts_cons_next (env1 := env3) (st1 := st2)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes addrnd) rfl)
            (peval_exprs_cons (peval_var (v := pNumOfNat IO_RAND) rfl) peval_exprs_nil))
          hIRAND hfitRand
      apply peval_stmts_cons_next (env1 := env3) (st1 := st3)
      · apply pexec_expr
        have h3 := peval_wasmExport_void (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env3) (st := st2)
          (ns := [pid, IO_SK, IO_RAND, IO_CTX, 0, 0])
          (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl)
              (peval_exprs_cons (peval_var (name := "IO_RAND") (v := pNumOfNat IO_RAND) rfl)
                (peval_exprs_cons (peval_var (name := "IO_CTX") (v := pNumOfNat IO_CTX) rfl)
                  (peval_exprs_cons peval_num (peval_exprs_cons peval_num peval_exprs_nil))))))
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [U32_MOD, IO_SK, IO_RAND, IO_CTX] <;> omega)
          hmod (by simpa using hprfInit)
        simpa [st2, st3] using h3
      apply peval_stmts_cons_next (env1 := env3) (st1 := st4)
      · apply pexec_expr
        exact peval_call_user (by decide) (by decide)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (v := .bytes msg) rfl) peval_exprs_nil))
          hstrPrf
      apply peval_stmts_cons_next (env1 := env3) (st1 := st5)
      · apply pexec_expr
        exact peval_wasmExport_void (mod := slhDsaModule) (ns := [pid])
          (peval_var (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl) peval_exprs_nil)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; simp [U32_MOD]; omega)
          hmod hprfFin
      apply peval_stmts_cons_next (env1 := env3) (st1 := st6)
      · apply pexec_expr
        have h6 := peval_wasmExport_void (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env3) (st := st5)
          (ns := [pid, 0, IO_SK, IO_CTX, 0, 0, 1])
          (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
            (peval_exprs_cons peval_num
              (peval_exprs_cons (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl)
                (peval_exprs_cons (peval_var (name := "IO_CTX") (v := pNumOfNat IO_CTX) rfl)
                  (peval_exprs_cons peval_num (peval_exprs_cons peval_num (peval_exprs_cons peval_num peval_exprs_nil)))))))
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [U32_MOD, IO_SK, IO_CTX] <;> omega)
          hmod (by simpa using hhmsgInit)
        simpa [st5, st4, st3, st6, List.append_assoc] using h6
      apply peval_stmts_cons_next (env1 := env3) (st1 := st7)
      · apply pexec_expr
        exact peval_call_user (by decide) (by decide)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (v := .bytes msg) rfl) peval_exprs_nil))
          hstrHmsg
      apply peval_stmts_cons_next (env1 := env3) (st1 := st8)
      · apply pexec_expr
        exact peval_wasmExport_void (mod := slhDsaModule) (ns := [pid])
          (peval_var (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl) peval_exprs_nil)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; simp [U32_MOD]; omega)
          hmod hhmsgFin
      apply peval_stmts_cons_next (env1 := env3) (st1 := st9)
      · apply pexec_expr
        have h9 := peval_wasmExport_void (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env3) (st := st8)
          (ns := [pid, IO_SK, IO_SIG])
          (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl)
              (peval_exprs_cons (peval_var (name := "IO_SIG") (v := pNumOfNat IO_SIG) rfl) peval_exprs_nil)))
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl <;> simp [U32_MOD, IO_SK, IO_SIG] <;> omega)
          hmod hsignFin
        simpa [st8, st7, st6, st9, List.append_assoc] using h9
      apply peval_stmts_cons_ret
      apply pexec_ret
      have hsigB : PEvalTo publicDistProgram (bootedGenv wb) env3 st9 (.prop (.var "p") "signatureBytes")
          (.val (pNumOfNat p.sigBytes) st9) := by
        simpa [paramObjVal, paramObjFields_sigBytes] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env3) (st := st9)
            (field := "signatureBytes") (peval_var (v := paramObjVal pid) rfl)
      have hEnd := peval_binop_add_nat (peval_var (name := "IO_SIG") (v := pNumOfNat IO_SIG) rfl) hsigB hISIG hsigS hISIGe
      have hsl := peval_mcall_memView_slice (peval_var (name := "memView") (v := .memView) rfl)
        (peval_exprs_cons (peval_var (name := "IO_SIG") (v := pNumOfNat IO_SIG) rfl) (peval_exprs_cons hEnd peval_exprs_nil))
        hISIG hISIGe (by omega) (by dsimp only [st9]; rw [hsz9]; simp [IO_SIG]; omega)
      simpa [st9, p, Nat.add_sub_cancel_left, hsigOut9] using hsl
    · simpa [finallyWipeStmts, hst10eq] using hfin
  · rfl

inductive SignRandMode where
  | deterministic
  | hedged (rng : Spec.Bytes) (restRng : List (List (BitVec 8)))
  | explicit (rand : Spec.Bytes)

def SignRandMode.val : SignRandMode → Option PVal
  | .deterministic => some (.str "deterministic")
  | .hedged _ _ => none
  | .explicit r => some (.bytes r)

def SignRandMode.addrnd (p : Spec.Params) (sk : Spec.Bytes) : SignRandMode → Spec.Bytes
  | .deterministic => Spec.block p sk 2
  | .hedged rng _ => rng
  | .explicit r => r

def SignRandMode.nextRng (st : PubState) : SignRandMode → List (List (BitVec 8))
  | .deterministic => st.rngTape
  | .hedged _ rest => rest
  | .explicit _ => st.rngTape

def SignRandMode.Valid (p : Spec.Params) (st : PubState) : SignRandMode → Prop
  | .deterministic => True
  | .hedged rng rest => st.rngTape = rng :: rest ∧ rng.length = p.n
  | .explicit r => r.length = p.n

theorem sign_verified (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12)
    (msg sk : Spec.Bytes) (ctxOpt : Option Spec.Bytes) (rmode : SignRandMode)
    (optsFields : List (String × PVal))
    (hOptCtx : pObjGet optsFields "context" = ctxOpt.map PVal.bytes)
    (hOptRand : pObjGet optsFields "randomness" = rmode.val)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hsk : sk.length = 4 * (paramOfId pid).n)
    (hctx : (ctxOpt.getD []).length ≤ 255)
    (st : PubState) (hst : PubStateOK st)
    (hrm : rmode.Valid (paramOfId pid) st) :
    let p := paramOfId pid
    let ctx := ctxOpt.getD []
    let addrnd := rmode.addrnd p sk
    ∃ mem' sig,
      Spec.slhSign p msg ctx sk addrnd = some sig ∧
      let st' : PubState := { st with
        wasmMem := mem',
        rngTape := rmode.nextRng st,
        leak := st.leak ++ signTrace C pid ctx.length msg.length }
      PRunsTo publicDistProgram (bootedGenv wb) "sign"
        [.str (paramNameOfId pid), .bytes msg, .bytes sk, .obj optsFields] st
        (.val (.bytes sig) st') ∧
      PubStateOK st' := by
  rcases hst with ⟨hmod, hc, _, _, hsz⟩
  have ⟨hnLo, hnHi, hsigHi⟩ := paramOfId_bounds hpid
  let p := paramOfId pid
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpsig_eq : (paramOfId pid).sigBytes = p.sigBytes := rfl
  let ctx := ctxOpt.getD []
  have hctx_eq : ctx.length = (ctxOpt.getD []).length := rfl
  let addrnd := rmode.addrnd p sk
  let fullMsg := Spec.withContext msg ctx
  have haddrndLen : addrnd.length = p.n := by
    cases rmode with
    | deterministic => simp [addrnd, SignRandMode.addrnd, Spec.block, hsk]; omega
    | hedged rng rest => exact hrm.2
    | explicit r => exact hrm
  have hspec : Spec.slhSign p msg ctx sk addrnd = some (Spec.slhSignInternal p fullMsg sk addrnd) := by
    simp [Spec.slhSign, fullMsg, show ¬ ctx.length > 255 by omega]
  have hnS : p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have h2nS : 2 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have h3nS : 3 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have h4nS : 4 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hsigS : p.sigBytes ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hctxS : ctx.length ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hISK : IO_SK ≤ MAX_SAFE := by simp [IO_SK, MAX_SAFE]
  have hIRAND : IO_RAND ≤ MAX_SAFE := by simp [IO_RAND, MAX_SAFE]
  have hICTX : IO_CTX ≤ MAX_SAFE := by simp [IO_CTX, MAX_SAFE]
  have hISIG : IO_SIG ≤ MAX_SAFE := by simp [IO_SIG, MAX_SAFE]
  have hISIGe : IO_SIG + p.sigBytes ≤ MAX_SAFE := by simp [IO_SIG, MAX_SAFE]; omega
  let stR : PubState := { st with rngTape := rmode.nextRng st }
  have hfitSk : IO_SK + sk.length ≤ stR.wasmMem.size := by dsimp only [stR]; rw [hsz, hsk]; simp [IO_SK]; omega
  let m1 := Wasm.writeBytes stR.wasmMem IO_SK sk
  have hsz1 : m1.size = 4 * 65536 := (writeBytes_preserves_size hfitSk).trans hsz
  have hc1 : SlhConstantsOK m1 := writeBytes_preserves_slhConstantsOK hc (by decide) hfitSk
  have hfitRand : IO_RAND + addrnd.length ≤ m1.size := by rw [hsz1, haddrndLen]; simp [IO_RAND]; omega
  let m2 := Wasm.writeBytes m1 IO_RAND addrnd
  have hsz2 : m2.size = 4 * 65536 := (writeBytes_preserves_size hfitRand).trans hsz1
  have hc2 : SlhConstantsOK m2 := writeBytes_preserves_slhConstantsOK hc1 (by decide) hfitRand
  have hfitCtx : IO_CTX + ctx.length ≤ m2.size := by rw [hsz2]; simp [IO_CTX]; omega
  let m3 := Wasm.writeBytes m2 IO_CTX ctx
  have hsz3 : m3.size = 4 * 65536 := (writeBytes_preserves_size hfitCtx).trans hsz2
  have hc3 : SlhConstantsOK m3 := writeBytes_preserves_slhConstantsOK hc2 (by decide) hfitCtx
  have hrbSk3 : readBytes m3 IO_SK (4 * p.n) = sk := by
    rw [readBytes_writeBytes_disjoint hfitCtx (Or.inl (by simp [IO_SK, IO_CTX]; omega)),
        readBytes_writeBytes_disjoint hfitRand (Or.inl (by simp [IO_SK, IO_RAND]; omega)),
        ← hsk, writeBytes_readBytes_eq _ _ _ hfitSk]
  have hrbRand3 : readBytes m3 IO_RAND p.n = addrnd := by
    rw [readBytes_writeBytes_disjoint hfitCtx (Or.inl (by simp [IO_RAND, IO_CTX]; omega)),
        ← haddrndLen, writeBytes_readBytes_eq _ _ _ hfitRand]
  have hrbCtx3 : readBytes m3 IO_CTX ctx.length = ctx := writeBytes_readBytes_eq _ _ _ hfitCtx
  have hctx1 : (1 = 0 ∧ ctx = [] ∨ 1 = 1 ∧ ctx.length ≤ 255) := Or.inr ⟨rfl, hctx⟩
  obtain ⟨m4, hprfInit, hc4, hsz4, hfr4, hprfInv4⟩ :=
    C.prfmsg_init pid hpid m3 sk addrnd ctx 1 hc3 hsz3 hctx1 hsk haddrndLen hrbSk3 hrbRand3 (fun _ => hrbCtx3)
  let st4 : PubState := { stR with wasmMem := m4, leak := st.leak ++ C.prfInitTrace pid ctx.length 1 }
  obtain ⟨m5, hstrPrf, hc5, hsz5, hfr5, hprfInv5⟩ :=
    streamMessage_prf_verified C wb pid hpid sk addrnd ctx msg 1 hctx1 hmsg st4 hmod hc4 hsz4 hprfInv4
  obtain ⟨m6, hprfFin, hc6, hsz6, hfr6, hprfDone6⟩ :=
    C.prfmsg_final pid hpid m5 sk addrnd ctx msg 1 hc5 hsz5 hctx1 hmsg hprfInv5
  have hrbSk6 : readBytes m6 IO_SK (4 * p.n) = sk := by
    rw [Wasm.Rules.readBytes_frame hfr6 (Or.inr (by simp [IO_BASE, IO_SK])),
        Wasm.Rules.readBytes_frame hfr5 (Or.inr (by simp [IO_SIG, IO_SK])),
        Wasm.Rules.readBytes_frame hfr4 (Or.inr (by simp [IO_BASE, IO_SK])),
        hrbSk3]
  have hrbCtx6 : readBytes m6 IO_CTX ctx.length = ctx := by
    rw [Wasm.Rules.readBytes_frame hfr6 (Or.inr (by simp [IO_BASE, IO_CTX])),
        Wasm.Rules.readBytes_frame hfr5 (Or.inr (by simp [IO_SIG, IO_CTX])),
        Wasm.Rules.readBytes_frame hfr4 (Or.inr (by simp [IO_BASE, IO_CTX])),
        hrbCtx3]
  have hrLen : (Spec.PRFmsg p (Spec.block p sk 1) addrnd fullMsg).length = p.n :=
    Proofs.Hashes.PRFmsg_length (paramOfId_valid hpid) _ _ _
  obtain ⟨m7, hhmsgInit, hc7, hsz7, hfr7, hhmsgInv7⟩ :=
    C.hmsg_init_sign pid hpid m6 (Spec.PRFmsg p (Spec.block p sk 1) addrnd fullMsg) sk ctx 1
      hc6 hsz6 hctx1 hrLen hsk (by simpa [fullMsg] using hprfDone6) hrbSk6 (fun _ => hrbCtx6)
  let st7 : PubState := { stR with
    wasmMem := m7,
    leak := st.leak ++ C.prfInitTrace pid ctx.length 1 ++ streamPrfTrace C pid ctx.length 1 msg.length ++
            C.prfFinalTrace pid ctx.length 1 msg.length ++ C.hmsgInitSignTrace pid ctx.length 1 }
  obtain ⟨m8, hstrHmsg, hc8, hsz8, hfr8, hhmsgInv8⟩ :=
    streamMessage_hmsg_verified C wb pid hpid (Spec.PRFmsg p (Spec.block p sk 1) addrnd fullMsg)
      (Spec.block p sk 2) (Spec.block p sk 3) ctx msg 1 hctx1 hmsg st7 hmod hc7 hsz7 hhmsgInv7
  obtain ⟨m9, hhmsgFin, hc9, hsz9, hfr9, hhmsgDone9⟩ :=
    C.hmsg_final pid hpid m8 (Spec.PRFmsg p (Spec.block p sk 1) addrnd fullMsg)
      (Spec.block p sk 2) (Spec.block p sk 3) ctx msg 1 hc8 hsz8 hctx1 hmsg hhmsgInv8
  have hrbSk9 : readBytes m9 IO_SK (4 * p.n) = sk := by
    rw [Wasm.Rules.readBytes_frame hfr9 (Or.inr (by simp [IO_BASE, IO_SK])),
        Wasm.Rules.readBytes_frame hfr8 (Or.inr (by simp [IO_SIG, IO_SK])),
        Wasm.Rules.readBytes_frame hfr7 (Or.inr (by simp [IO_BASE, IO_SK])),
        hrbSk6]
  obtain ⟨m10, hsignFin, hc10, hsz10, hsigOut10⟩ :=
    C.sign_finish pid hpid m9 sk addrnd fullMsg hc9 hsz9 hsk haddrndLen (by simpa [fullMsg] using hhmsgDone9) hrbSk9
  let isHedgedB : Bool := match rmode with | .hedged _ _ => true | _ => false
  let randJsVal : PVal := match rmode with | .hedged _ _ => .bytes [] | _ => .bytes addrnd
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "name" (.str (paramNameOfId pid)))
    "message" (.bytes msg)) "secretKey" (.bytes sk)) "options" (.obj optsFields)
  let env1 := pEnvDecl env0 "p" (paramObjVal pid)
  let env2 := pEnvDecl env1 "pid" (pNumOfNat pid)
  let env3 := pEnvDecl env2 "context" (.bytes ctx)
  let env3h := pEnvDecl env3 "isHedged" (.bool isHedgedB)
  let env4 := pEnvDecl env3h "randomness" randJsVal
  let st10 : PubState := { stR with
    wasmMem := m10,
    leak := st.leak ++ C.prfInitTrace pid ctx.length 1 ++ streamPrfTrace C pid ctx.length 1 msg.length ++
            C.prfFinalTrace pid ctx.length 1 msg.length ++ C.hmsgInitSignTrace pid ctx.length 1 ++
            streamHmsgTrace C pid ctx.length 1 msg.length ++ C.hmsgFinalTrace pid ctx.length 1 msg.length ++
            C.signFinishTrace pid }
  obtain ⟨m11, hfin, hinv11⟩ := finallyWipe_verified C wb env4 st10 rfl rfl rfl rfl hmod hc10 hsz10
  refine ⟨m11, Spec.slhSignInternal p fullMsg sk addrnd, hspec, ?_, ⟨hmod, hinv11⟩⟩
  have hst11eq : ({ st10 with wasmMem := m11, leak := st10.leak ++ C.zeroScratchTrace } : PubState) =
      { st with wasmMem := m11, rngTape := rmode.nextRng st, leak := st.leak ++ signTrace C pid ctx.length msg.length } := by
    simp [st10, stR, signTrace, List.append_assoc]
  refine pruns_of_body (fn := fn_sign) (env0 := env0) (st1 := st)
    (bodyRes := .ret (.bytes (Spec.slhSignInternal p fullMsg sk addrnd))
      { st with wasmMem := m11, rngTape := rmode.nextRng st, leak := st.leak ++ signTrace C pid ctx.length msg.length }) ?_ ?_ ?_ ?_
  · rfl
  · exact ⟨6, rfl⟩
  · unfold fn_sign; dsimp only
    apply peval_stmts_cons_next (env1 := env1) (st1 := st)
    · apply pexec_decl
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .str (paramNameOfId pid)) rfl) peval_exprs_nil)
        (getParameters_valid wb st pid hpid)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_decl
      have hidx := peval_index_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env1) (st := st)
        (peval_var (name := "PARAMETER_IDS") (v := .obj parameterIdsFields) rfl)
        (peval_var (name := "name") (v := .str (paramNameOfId pid)) rfl)
      simpa [parameterIds_get pid hpid] using hidx
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_expr
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes msg) rfl) (peval_exprs_cons peval_str peval_exprs_nil))
        (assertBytes_ok_unbounded wb st msg "message")
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_expr
      have hskB : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "secretKeyBytes")
          (.val (pNumOfNat (4 * p.n)) st) := by
        simpa [paramObjVal, paramObjFields_skBytes] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
            (field := "secretKeyBytes") (peval_var (v := paramObjVal pid) rfl)
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes sk) rfl)
          (peval_exprs_cons peval_str (peval_exprs_cons hskB peval_exprs_nil)))
        (assertBytes_ok_exact wb st sk "secretKey" (4 * p.n) hsk h4nS)
    apply peval_stmts_cons_next (env1 := env3) (st1 := st)
    · apply pexec_decl
      cases ctxOpt with
      | none =>
          have hprop : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "options") "context") (.val .undef st) := by
            simpa [hOptCtx] using
              peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
                (field := "context") (peval_var (v := .obj optsFields) rfl)
          apply peval_cond_true (peval_binop (by decide) (by decide) hprop peval_undef evalPBinOp_eq_undef_true)
          simpa [ctx] using peval_var (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st) (name := "EMPTY") (v := .bytes []) rfl
      | some c =>
          have hprop : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "options") "context") (.val (.bytes c) st) := by
            simpa [hOptCtx] using
              peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
                (field := "context") (peval_var (v := .obj optsFields) rfl)
          apply peval_cond_false (peval_binop (by decide) (by decide) hprop peval_undef (evalPBinOp_eq_bytes_undef c))
          simpa [ctx] using hprop
    apply peval_stmts_cons_next (env1 := env3) (st1 := st)
    · apply pexec_expr
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes ctx) rfl) (peval_exprs_cons peval_str peval_exprs_nil))
        (assertBytes_ok_unbounded wb st ctx "context")
    apply peval_stmts_cons_next (env1 := env3) (st1 := st)
    · have hgt : evalPBinOp .gt (pNumOfNat ctx.length) (pNumOfNat 255) = .ok (.bool false) := by
        rw [evalPBinOp_gt_nat hctxS (by simp [MAX_SAFE])]
        simp [show ¬ ctx.length > 255 by omega]
      apply pexec_if_false (peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes ctx) rfl)) peval_num hgt)
      exact peval_stmts_nil
    apply peval_stmts_cons_next (env1 := env3h) (st1 := st)
    · apply pexec_decl
      cases rmode with
      | deterministic =>
          have hprop : PEvalTo publicDistProgram (bootedGenv wb) env3 st (.prop (.var "options") "randomness") (.val (.str "deterministic") st) := by
            simpa [hOptRand, SignRandMode.val] using
              peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env3) (st := st)
                (field := "randomness") (peval_var (v := .obj optsFields) rfl)
          exact peval_binop (by decide) (by decide) hprop peval_undef (by rfl)
      | hedged rng rest =>
          have hprop : PEvalTo publicDistProgram (bootedGenv wb) env3 st (.prop (.var "options") "randomness") (.val .undef st) := by
            simpa [hOptRand, SignRandMode.val] using
              peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env3) (st := st)
                (field := "randomness") (peval_var (v := .obj optsFields) rfl)
          exact peval_binop (by decide) (by decide) hprop peval_undef evalPBinOp_eq_undef_true
      | explicit r =>
          have hprop : PEvalTo publicDistProgram (bootedGenv wb) env3 st (.prop (.var "options") "randomness") (.val (.bytes r) st) := by
            simpa [hOptRand, SignRandMode.val] using
              peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env3) (st := st)
                (field := "randomness") (peval_var (v := .obj optsFields) rfl)
          exact peval_binop (by decide) (by decide) hprop peval_undef (evalPBinOp_eq_bytes_undef r)
    apply peval_stmts_cons_next (env1 := env4) (st1 := st)
    · apply pexec_decl
      cases rmode with
      | deterministic =>
          have hprop : PEvalTo publicDistProgram (bootedGenv wb) env3h st (.prop (.var "options") "randomness") (.val (.str "deterministic") st) := by
            simpa [hOptRand, SignRandMode.val] using
              peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env3h) (st := st)
                (field := "randomness") (peval_var (v := .obj optsFields) rfl)
          have hpn : PEvalTo publicDistProgram (bootedGenv wb) env3h st (.prop (.var "p") "n") (.val (pNumOfNat p.n) st) := by
            simpa [paramObjVal, paramObjFields_n] using
              peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env3h) (st := st)
                (field := "n") (peval_var (v := paramObjVal pid) rfl)
          have hsub := peval_mcall_subarray (peval_var (name := "secretKey") (v := .bytes sk) rfl)
            (peval_exprs_cons (peval_binop_mul_nat peval_num hpn (by simp [MAX_SAFE]) hnS h2nS)
              (peval_exprs_cons (peval_binop_mul_nat peval_num hpn (by simp [MAX_SAFE]) hnS h3nS) peval_exprs_nil))
            h2nS h3nS (by omega) (by omega)
          apply peval_cond_true (peval_binop (by decide) (by decide) hprop peval_str (by rfl))
          simpa [randJsVal, addrnd, SignRandMode.addrnd, block2_eq_subarray] using hsub
      | hedged rng rest =>
          have hprop : PEvalTo publicDistProgram (bootedGenv wb) env3h st (.prop (.var "options") "randomness") (.val .undef st) := by
            simpa [hOptRand, SignRandMode.val] using
              peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env3h) (st := st)
                (field := "randomness") (peval_var (v := .obj optsFields) rfl)
          apply peval_cond_false (peval_binop (by decide) (by decide) hprop peval_str (evalPBinOp_eq_undef_str "deterministic"))
          apply peval_cond_true (peval_var (name := "isHedged") (v := .bool true) rfl)
          exact peval_var (name := "EMPTY") (v := .bytes []) rfl
      | explicit r =>
          have hprop : PEvalTo publicDistProgram (bootedGenv wb) env3h st (.prop (.var "options") "randomness") (.val (.bytes r) st) := by
            simpa [hOptRand, SignRandMode.val] using
              peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env3h) (st := st)
                (field := "randomness") (peval_var (v := .obj optsFields) rfl)
          apply peval_cond_false (peval_binop (by decide) (by decide) hprop peval_str (evalPBinOp_eq_bytes_str r "deterministic"))
          apply peval_cond_false (peval_var (name := "isHedged") (v := .bool false) rfl)
          simpa [randJsVal, addrnd, SignRandMode.addrnd] using hprop
    apply peval_stmts_cons_next (env1 := env4) (st1 := st)
    · cases rmode with
      | hedged rng rest =>
          apply pexec_if_false (peval_unop (peval_var (name := "isHedged") (v := .bool true) rfl) rfl)
          exact peval_stmts_nil
      | deterministic =>
          apply pexec_if_true (peval_unop (peval_var (name := "isHedged") (v := .bool false) rfl) rfl)
          apply peval_stmts_cons_next (env1 := env4) (st1 := st)
          · apply pexec_expr
            have hpn : PEvalTo publicDistProgram (bootedGenv wb) env4 st (.prop (.var "p") "n") (.val (pNumOfNat p.n) st) := by
              simpa [paramObjVal, paramObjFields_n] using
                peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env4) (st := st)
                  (field := "n") (peval_var (v := paramObjVal pid) rfl)
            exact peval_call_user (by decide) (by decide)
              (peval_exprs_cons (peval_var (name := "randomness") (v := .bytes addrnd) rfl)
                (peval_exprs_cons peval_str (peval_exprs_cons hpn peval_exprs_nil)))
              (assertBytes_ok_exact wb st addrnd "randomness" p.n haddrndLen hnS)
          exact peval_stmts_nil
      | explicit r =>
          apply pexec_if_true (peval_unop (peval_var (name := "isHedged") (v := .bool false) rfl) rfl)
          apply peval_stmts_cons_next (env1 := env4) (st1 := st)
          · apply pexec_expr
            have hpn : PEvalTo publicDistProgram (bootedGenv wb) env4 st (.prop (.var "p") "n") (.val (pNumOfNat p.n) st) := by
              simpa [paramObjVal, paramObjFields_n] using
                peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env4) (st := st)
                  (field := "n") (peval_var (v := paramObjVal pid) rfl)
            exact peval_call_user (by decide) (by decide)
              (peval_exprs_cons (peval_var (name := "randomness") (v := .bytes addrnd) rfl)
                (peval_exprs_cons peval_str (peval_exprs_cons hpn peval_exprs_nil)))
              (assertBytes_ok_exact wb st addrnd "randomness" p.n haddrndLen hnS)
          exact peval_stmts_nil
    apply peval_stmts_cons_ret
    apply pexec_tryFinally_ret (st1 := st10) (envFin2 := env4)
      (st2 := { st with wasmMem := m11, rngTape := rmode.nextRng st, leak := st.leak ++ signTrace C pid ctx.length msg.length })
    · let st1 : PubState := { st with wasmMem := m1 }
      let st2 : PubState := { stR with wasmMem := m2 }
      let st3 : PubState := { stR with wasmMem := m3 }
      let st5 : PubState := { st4 with wasmMem := m5, leak := st4.leak ++ streamPrfTrace C pid ctx.length 1 msg.length }
      let st6 : PubState := { st5 with wasmMem := m6, leak := st5.leak ++ C.prfFinalTrace pid ctx.length 1 msg.length }
      let st8 : PubState := { st7 with wasmMem := m8, leak := st7.leak ++ streamHmsgTrace C pid ctx.length 1 msg.length }
      let st9 : PubState := { st8 with wasmMem := m9, leak := st8.leak ++ C.hmsgFinalTrace pid ctx.length 1 msg.length }
      apply peval_stmts_cons_next (env1 := env4) (st1 := st1)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes sk) rfl)
            (peval_exprs_cons (peval_var (v := pNumOfNat IO_SK) rfl) peval_exprs_nil))
          hISK hfitSk
      apply peval_stmts_cons_next (env1 := env4) (st1 := st2)
      · cases rmode with
        | hedged rng rest =>
            apply pexec_if_true (peval_var (name := "isHedged") (v := .bool true) rfl)
            apply peval_stmts_cons_next (env1 := env4) (st1 := st2)
            · apply pexec_expr
              have hpn : PEvalTo publicDistProgram (bootedGenv wb) env4 st1 (.prop (.var "p") "n") (.val (pNumOfNat p.n) st1) := by
                simpa [paramObjVal, paramObjFields_n] using
                  peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env4) (st := st1)
                    (field := "n") (peval_var (v := paramObjVal pid) rfl)
              have hfillR := peval_call_randomFillSync (st := st1) (st1 := st1)
                (peval_exprs_cons (peval_var (name := "memView") (v := .memView) rfl)
                  (peval_exprs_cons (peval_var (name := "IO_RAND") (v := pNumOfNat IO_RAND) rfl)
                    (peval_exprs_cons hpn peval_exprs_nil)))
                hIRAND hnS hrm.1 hrm.2 (by dsimp only [st1]; omega)
              simpa [st1, st2, stR, m2, addrnd, SignRandMode.addrnd, SignRandMode.nextRng] using hfillR
            exact peval_stmts_nil
        | deterministic =>
            apply pexec_if_false (peval_var (name := "isHedged") (v := .bool false) rfl)
            apply peval_stmts_cons_next (env1 := env4) (st1 := st2)
            · apply pexec_expr
              have hset := peval_mcall_memView_set (prog := publicDistProgram) (genv := bootedGenv wb) (env := env4) (st := st1) (st1 := st1) (st2 := st1)
                (peval_var (name := "memView") (v := .memView) rfl)
                (peval_exprs_cons (peval_var (name := "randomness") (v := .bytes addrnd) rfl)
                  (peval_exprs_cons (peval_var (name := "IO_RAND") (v := pNumOfNat IO_RAND) rfl) peval_exprs_nil))
                hIRAND hfitRand
              simpa [st1, st2, stR, m2, SignRandMode.nextRng] using hset
            exact peval_stmts_nil
        | explicit r =>
            apply pexec_if_false (peval_var (name := "isHedged") (v := .bool false) rfl)
            apply peval_stmts_cons_next (env1 := env4) (st1 := st2)
            · apply pexec_expr
              have hset := peval_mcall_memView_set (prog := publicDistProgram) (genv := bootedGenv wb) (env := env4) (st := st1) (st1 := st1) (st2 := st1)
                (peval_var (name := "memView") (v := .memView) rfl)
                (peval_exprs_cons (peval_var (name := "randomness") (v := .bytes addrnd) rfl)
                  (peval_exprs_cons (peval_var (name := "IO_RAND") (v := pNumOfNat IO_RAND) rfl) peval_exprs_nil))
                hIRAND hfitRand
              simpa [st1, st2, stR, m2, SignRandMode.nextRng] using hset
            exact peval_stmts_nil
      apply peval_stmts_cons_next (env1 := env4) (st1 := st3)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes ctx) rfl)
            (peval_exprs_cons (peval_var (v := pNumOfNat IO_CTX) rfl) peval_exprs_nil))
          hICTX hfitCtx
      apply peval_stmts_cons_next (env1 := env4) (st1 := st4)
      · apply pexec_expr
        have h4 := peval_wasmExport_void (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env4) (st := st3)
          (ns := [pid, IO_SK, IO_RAND, IO_CTX, ctx.length, 1])
          (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl)
              (peval_exprs_cons (peval_var (name := "IO_RAND") (v := pNumOfNat IO_RAND) rfl)
                (peval_exprs_cons (peval_var (name := "IO_CTX") (v := pNumOfNat IO_CTX) rfl)
                  (peval_exprs_cons (peval_prop_bytes_len (peval_var (name := "context") (v := .bytes ctx) rfl))
                    (peval_exprs_cons peval_num peval_exprs_nil))))))
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [U32_MOD, IO_SK, IO_RAND, IO_CTX] <;> omega)
          hmod hprfInit
        simpa [st3, st4] using h4
      apply peval_stmts_cons_next (env1 := env4) (st1 := st5)
      · apply pexec_expr
        exact peval_call_user (by decide) (by decide)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (v := .bytes msg) rfl) peval_exprs_nil))
          hstrPrf
      apply peval_stmts_cons_next (env1 := env4) (st1 := st6)
      · apply pexec_expr
        exact peval_wasmExport_void (mod := slhDsaModule) (ns := [pid])
          (peval_var (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl) peval_exprs_nil)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; simp [U32_MOD]; omega)
          hmod hprfFin
      apply peval_stmts_cons_next (env1 := env4) (st1 := st7)
      · apply pexec_expr
        have h7 := peval_wasmExport_void (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env4) (st := st6)
          (ns := [pid, 0, IO_SK, IO_CTX, ctx.length, 1, 1])
          (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
            (peval_exprs_cons peval_num
              (peval_exprs_cons (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl)
                (peval_exprs_cons (peval_var (name := "IO_CTX") (v := pNumOfNat IO_CTX) rfl)
                  (peval_exprs_cons (peval_prop_bytes_len (peval_var (name := "context") (v := .bytes ctx) rfl))
                    (peval_exprs_cons peval_num (peval_exprs_cons peval_num peval_exprs_nil)))))))
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [U32_MOD, IO_SK, IO_CTX] <;> omega)
          hmod hhmsgInit
        simpa [st6, st5, st4, st7, List.append_assoc] using h7
      apply peval_stmts_cons_next (env1 := env4) (st1 := st8)
      · apply pexec_expr
        exact peval_call_user (by decide) (by decide)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (v := .bytes msg) rfl) peval_exprs_nil))
          hstrHmsg
      apply peval_stmts_cons_next (env1 := env4) (st1 := st9)
      · apply pexec_expr
        exact peval_wasmExport_void (mod := slhDsaModule) (ns := [pid])
          (peval_var (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl) peval_exprs_nil)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; simp [U32_MOD]; omega)
          hmod hhmsgFin
      apply peval_stmts_cons_next (env1 := env4) (st1 := st10)
      · apply pexec_expr
        have h10 := peval_wasmExport_void (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env4) (st := st9)
          (ns := [pid, IO_SK, IO_SIG])
          (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (name := "IO_SK") (v := pNumOfNat IO_SK) rfl)
              (peval_exprs_cons (peval_var (name := "IO_SIG") (v := pNumOfNat IO_SIG) rfl) peval_exprs_nil)))
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl <;> simp [U32_MOD, IO_SK, IO_SIG] <;> omega)
          hmod hsignFin
        simpa [st9, st8, st7, st10, List.append_assoc] using h10
      apply peval_stmts_cons_ret
      apply pexec_ret
      have hsigB : PEvalTo publicDistProgram (bootedGenv wb) env4 st10 (.prop (.var "p") "signatureBytes")
          (.val (pNumOfNat p.sigBytes) st10) := by
        simpa [paramObjVal, paramObjFields_sigBytes] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env4) (st := st10)
            (field := "signatureBytes") (peval_var (v := paramObjVal pid) rfl)
      have hEnd := peval_binop_add_nat (peval_var (name := "IO_SIG") (v := pNumOfNat IO_SIG) rfl) hsigB hISIG hsigS hISIGe
      have hsl := peval_mcall_memView_slice (peval_var (name := "memView") (v := .memView) rfl)
        (peval_exprs_cons (peval_var (name := "IO_SIG") (v := pNumOfNat IO_SIG) rfl) (peval_exprs_cons hEnd peval_exprs_nil))
        hISIG hISIGe (by omega) (by dsimp only [st10]; rw [hsz10]; simp [IO_SIG]; omega)
      simpa [st10, p, Nat.add_sub_cancel_left, hsigOut10] using hsl
    · simpa [finallyWipeStmts, hst11eq] using hfin
  · rfl

theorem sign_context_too_long (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12)
    (msg sk ctx : Spec.Bytes) (optsFields : List (String × PVal))
    (hOptCtx : pObjGet optsFields "context" = some (.bytes ctx))
    (hsk : sk.length = 4 * (paramOfId pid).n)
    (hctxS : ctx.length ≤ MAX_SAFE) (hctxBig : ctx.length > 255)
    (st : PubState) :
    PRunsTo publicDistProgram (bootedGenv wb) "sign"
      [.str (paramNameOfId pid), .bytes msg, .bytes sk, .obj optsFields] st
      (.thrown .rangeError "context must contain at most 255 bytes" st) := by
  have ⟨_, hnHi, _⟩ := paramOfId_bounds hpid
  let p := paramOfId pid
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpsig_eq : (paramOfId pid).sigBytes = p.sigBytes := rfl
  have h4nS : 4 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "name" (.str (paramNameOfId pid)))
    "message" (.bytes msg)) "secretKey" (.bytes sk)) "options" (.obj optsFields)
  let env1 := pEnvDecl env0 "p" (paramObjVal pid)
  let env2 := pEnvDecl env1 "pid" (pNumOfNat pid)
  let env3 := pEnvDecl env2 "context" (.bytes ctx)
  refine pruns_of_body (fn := fn_sign) (env0 := env0) (st1 := st)
    (bodyRes := .thrown .rangeError "context must contain at most 255 bytes" st) ?_ ?_ ?_ ?_
  · rfl
  · exact ⟨6, rfl⟩
  · unfold fn_sign; dsimp only
    apply peval_stmts_cons_next (env1 := env1) (st1 := st)
    · apply pexec_decl
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .str (paramNameOfId pid)) rfl) peval_exprs_nil)
        (getParameters_valid wb st pid hpid)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_decl
      have hidx := peval_index_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env1) (st := st)
        (peval_var (name := "PARAMETER_IDS") (v := .obj parameterIdsFields) rfl)
        (peval_var (name := "name") (v := .str (paramNameOfId pid)) rfl)
      simpa [parameterIds_get pid hpid] using hidx
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_expr
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes msg) rfl) (peval_exprs_cons peval_str peval_exprs_nil))
        (assertBytes_ok_unbounded wb st msg "message")
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_expr
      have hskB : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "secretKeyBytes")
          (.val (pNumOfNat (4 * p.n)) st) := by
        simpa [paramObjVal, paramObjFields_skBytes] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
            (field := "secretKeyBytes") (peval_var (v := paramObjVal pid) rfl)
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes sk) rfl)
          (peval_exprs_cons peval_str (peval_exprs_cons hskB peval_exprs_nil)))
        (assertBytes_ok_exact wb st sk "secretKey" (4 * p.n) hsk h4nS)
    apply peval_stmts_cons_next (env1 := env3) (st1 := st)
    · apply pexec_decl
      have hprop : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "options") "context") (.val (.bytes ctx) st) := by
        simpa [hOptCtx] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
            (field := "context") (peval_var (v := .obj optsFields) rfl)
      exact peval_cond_false (peval_binop (by decide) (by decide) hprop peval_undef (evalPBinOp_eq_bytes_undef ctx)) hprop
    apply peval_stmts_cons_next (env1 := env3) (st1 := st)
    · apply pexec_expr
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .bytes ctx) rfl) (peval_exprs_cons peval_str peval_exprs_nil))
        (assertBytes_ok_unbounded wb st ctx "context")
    apply peval_stmts_cons_thrown
    have hgt : evalPBinOp .gt (pNumOfNat ctx.length) (pNumOfNat 255) = .ok (.bool true) := by
      rw [evalPBinOp_gt_nat hctxS (by simp [MAX_SAFE])]
      simp [hctxBig]
    apply pexec_if_true (peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes ctx) rfl)) peval_num hgt)
    apply peval_stmts_cons_thrown
    exact pexec_throwErr peval_str
  · rfl

/-! ### 8.3 verifyInternal and verify -/

theorem verifyInternal_verified (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12)
    (msg sig pk : Spec.Bytes)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hsig : sig.length = (paramOfId pid).sigBytes)
    (hpk : pk.length = 2 * (paramOfId pid).n)
    (st : PubState) (hst : PubStateOK st) :
    let p := paramOfId pid
    ∃ mem' tr,
      let st' : PubState := { st with wasmMem := mem', leak := st.leak ++ tr }
      PRunsTo publicDistProgram (bootedGenv wb) "verifyInternal"
        [.str (paramNameOfId pid), .bytes msg, .bytes sig, .bytes pk] st
        (.val (.bool (Spec.slhVerifyInternal p msg sig pk)) st') ∧
      PubStateOK st' := by
  rcases hst with ⟨hmod, hc, _, _, hsz⟩
  have ⟨hnLo, hnHi, hsigHi⟩ := paramOfId_bounds hpid
  let p := paramOfId pid
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpsig_eq : (paramOfId pid).sigBytes = p.sigBytes := rfl
  have h2nS : 2 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hsigS : p.sigBytes ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hISIG : IO_SIG ≤ MAX_SAFE := by simp [IO_SIG, MAX_SAFE]
  have hIPK : IO_PK ≤ MAX_SAFE := by simp [IO_PK, MAX_SAFE]
  have hfitSig : IO_SIG + sig.length ≤ st.wasmMem.size := by rw [hsz, hsig]; simp [IO_SIG]; omega
  let m1 := Wasm.writeBytes st.wasmMem IO_SIG sig
  have hsz1 : m1.size = 4 * 65536 := (writeBytes_preserves_size hfitSig).trans hsz
  have hc1 : SlhConstantsOK m1 := writeBytes_preserves_slhConstantsOK hc (by decide) hfitSig
  have hfitPk : IO_PK + pk.length ≤ m1.size := by rw [hsz1, hpk]; simp [IO_PK]; omega
  let m2 := Wasm.writeBytes m1 IO_PK pk
  have hsz2 : m2.size = 4 * 65536 := (writeBytes_preserves_size hfitPk).trans hsz1
  have hc2 : SlhConstantsOK m2 := writeBytes_preserves_slhConstantsOK hc1 (by decide) hfitPk
  have hrbSig2 : readBytes m2 IO_SIG p.sigBytes = sig := by
    rw [readBytes_writeBytes_disjoint hfitPk (Or.inl (by simp [IO_SIG, IO_PK]; omega)),
        ← hsig, writeBytes_readBytes_eq _ _ _ hfitSig]
  have hrbPk2 : readBytes m2 IO_PK (2 * p.n) = pk := by
    rw [← hpk, writeBytes_readBytes_eq _ _ _ hfitPk]
  have hctx0 : (0 = 0 ∧ ([] : Spec.Bytes) = [] ∨ 0 = 1 ∧ ([] : Spec.Bytes).length ≤ 255) := Or.inl ⟨rfl, rfl⟩
  obtain ⟨m3, trInit, hhmsgInit, hc3, hsz3, hfr3, hhmsgInv3⟩ :=
    C.hmsg_init_verify pid hpid m2 sig pk [] 0 hc2 hsz2 hctx0 hsig hpk hrbSig2 hrbPk2 (by intro h; cases h)
  let st3 : PubState := { st with wasmMem := m3, leak := st.leak ++ trInit }
  obtain ⟨m4, hstrHmsg, hc4, hsz4, hfr4, hhmsgInv4⟩ :=
    streamMessage_hmsg_verified C wb pid hpid (sig.take p.n) (Spec.block p pk 0) (Spec.block p pk 1) [] msg 0
      hctx0 hmsg st3 hmod hc3 hsz3 hhmsgInv3
  obtain ⟨m5, hhmsgFin, hc5, hsz5, hfr5, hhmsgDone5⟩ :=
    C.hmsg_final pid hpid m4 (sig.take p.n) (Spec.block p pk 0) (Spec.block p pk 1) [] msg 0
      hc4 hsz4 hctx0 hmsg hhmsgInv4
  have hrbSig5 : readBytes m5 IO_SIG p.sigBytes = sig := by
    rw [Wasm.Rules.readBytes_frame hfr5 (Or.inr (by simp [IO_BASE, IO_SIG])),
        Wasm.Rules.readBytes_frame hfr4 (Or.inr (by simp [IO_SIG])),
        Wasm.Rules.readBytes_frame hfr3 (Or.inr (by simp [IO_BASE, IO_SIG])),
        hrbSig2]
  have hrbPk5 : readBytes m5 IO_PK (2 * p.n) = pk := by
    rw [Wasm.Rules.readBytes_frame hfr5 (Or.inr (by simp [IO_BASE, IO_PK])),
        Wasm.Rules.readBytes_frame hfr4 (Or.inr (by simp [IO_SIG, IO_PK])),
        Wasm.Rules.readBytes_frame hfr3 (Or.inr (by simp [IO_BASE, IO_PK])),
        hrbPk2]
  obtain ⟨m6, trVer, hverFin, hc6, hsz6⟩ :=
    C.verify_finish pid hpid m5 sig pk msg hc5 hsz5 hsig hpk (by simpa using hhmsgDone5) hrbSig5 hrbPk5
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "name" (.str (paramNameOfId pid)))
    "message" (.bytes msg)) "signature" (.bytes sig)) "publicKey" (.bytes pk)
  let env1 := pEnvDecl env0 "p" (paramObjVal pid)
  let env2 := pEnvDecl env1 "pid" (pNumOfNat pid)
  let trPre := trInit ++ streamHmsgTrace C pid 0 0 msg.length ++ C.hmsgFinalTrace pid 0 0 msg.length ++ trVer
  let st6 : PubState := { st with wasmMem := m6, leak := st.leak ++ trPre }
  obtain ⟨m7, hfin, hinv7⟩ := finallyWipe_verified C wb env2 st6 rfl rfl rfl rfl hmod hc6 hsz6
  refine ⟨m7, trPre ++ C.zeroScratchTrace, ?_, ⟨hmod, hinv7⟩⟩
  have hst7eq : ({ st6 with wasmMem := m7, leak := st6.leak ++ C.zeroScratchTrace } : PubState) =
      { st with wasmMem := m7, leak := st.leak ++ (trPre ++ C.zeroScratchTrace) } := by
    simp [st6, List.append_assoc]
  refine pruns_of_body (fn := fn_verifyInternal) (env0 := env0) (st1 := st)
    (bodyRes := .ret (.bool (Spec.slhVerifyInternal p msg sig pk))
      { st with wasmMem := m7, leak := st.leak ++ (trPre ++ C.zeroScratchTrace) }) ?_ ?_ ?_ ?_
  · rfl
  · exact ⟨6, rfl⟩
  · unfold fn_verifyInternal; dsimp only
    apply peval_stmts_cons_next (env1 := env1) (st1 := st)
    · apply pexec_decl
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .str (paramNameOfId pid)) rfl) peval_exprs_nil)
        (getParameters_valid wb st pid hpid)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_decl
      have hidx := peval_index_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env1) (st := st)
        (peval_var (name := "PARAMETER_IDS") (v := .obj parameterIdsFields) rfl)
        (peval_var (name := "name") (v := .str (paramNameOfId pid)) rfl)
      simpa [parameterIds_get pid hpid] using hidx
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · have hnotMsg : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "message"))) (.val (.bool false) st) :=
        peval_unop (peval_instanceofBytes (peval_var (v := .bytes msg) rfl)) rfl
      have hnotSig : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "signature"))) (.val (.bool false) st) :=
        peval_unop (peval_instanceofBytes (peval_var (v := .bytes sig) rfl)) rfl
      have hnotPk : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "publicKey"))) (.val (.bool false) st) :=
        peval_unop (peval_instanceofBytes (peval_var (v := .bytes pk) rfl)) rfl
      have hpkB : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "publicKeyBytes") (.val (pNumOfNat (2 * p.n)) st) := by
        simpa [paramObjVal, paramObjFields_pkBytes] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
            (field := "publicKeyBytes") (peval_var (v := paramObjVal pid) rfl)
      have hsigB : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "signatureBytes") (.val (pNumOfNat p.sigBytes) st) := by
        simpa [paramObjVal, paramObjFields_sigBytes] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
            (field := "signatureBytes") (peval_var (v := paramObjVal pid) rfl)
      have hneqPk : PEvalTo publicDistProgram (bootedGenv wb) env2 st
          (.binop .neq (.prop (.var "publicKey") "length") (.prop (.var "p") "publicKeyBytes")) (.val (.bool false) st) :=
        peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes pk) rfl)) hpkB
          (by rw [hpk, evalPBinOp_neq_nat h2nS h2nS]; simp)
      have hneqSig : PEvalTo publicDistProgram (bootedGenv wb) env2 st
          (.binop .neq (.prop (.var "signature") "length") (.prop (.var "p") "signatureBytes")) (.val (.bool false) st) :=
        peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes sig) rfl)) hsigB
          (by rw [hsig, evalPBinOp_neq_nat hsigS hsigS]; simp)
      have hcond := peval_logOr_false
        (peval_logOr_false (peval_logOr_false (peval_logOr_false hnotMsg hnotSig) hnotPk) hneqPk) hneqSig
      exact pexec_if_false hcond peval_stmts_nil
    apply peval_stmts_cons_ret
    apply pexec_tryFinally_ret (st1 := st6) (envFin2 := env2)
      (st2 := { st with wasmMem := m7, leak := st.leak ++ (trPre ++ C.zeroScratchTrace) })
    · let st1 : PubState := { st with wasmMem := m1 }
      let st2 : PubState := { st with wasmMem := m2 }
      let st4 : PubState := { st3 with wasmMem := m4, leak := st3.leak ++ streamHmsgTrace C pid 0 0 msg.length }
      let st5 : PubState := { st4 with wasmMem := m5, leak := st4.leak ++ C.hmsgFinalTrace pid 0 0 msg.length }
      apply peval_stmts_cons_next (env1 := env2) (st1 := st1)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes sig) rfl)
            (peval_exprs_cons (peval_var (v := pNumOfNat IO_SIG) rfl) peval_exprs_nil))
          hISIG hfitSig
      apply peval_stmts_cons_next (env1 := env2) (st1 := st2)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes pk) rfl)
            (peval_exprs_cons (peval_var (v := pNumOfNat IO_PK) rfl) peval_exprs_nil))
          hIPK hfitPk
      apply peval_stmts_cons_next (env1 := env2) (st1 := st3)
      · apply pexec_expr
        have h3 := peval_wasmExport_void (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env2) (st := st2)
          (ns := [pid, IO_SIG, IO_PK, IO_CTX, 0, 0, 0])
          (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (name := "IO_SIG") (v := pNumOfNat IO_SIG) rfl)
              (peval_exprs_cons (peval_var (name := "IO_PK") (v := pNumOfNat IO_PK) rfl)
                (peval_exprs_cons (peval_var (name := "IO_CTX") (v := pNumOfNat IO_CTX) rfl)
                  (peval_exprs_cons peval_num (peval_exprs_cons peval_num (peval_exprs_cons peval_num peval_exprs_nil)))))))
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [U32_MOD, IO_SIG, IO_PK, IO_CTX] <;> omega)
          hmod (by simpa using hhmsgInit)
        simpa [st2, st3] using h3
      apply peval_stmts_cons_next (env1 := env2) (st1 := st4)
      · apply pexec_expr
        exact peval_call_user (by decide) (by decide)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (v := .bytes msg) rfl) peval_exprs_nil))
          hstrHmsg
      apply peval_stmts_cons_next (env1 := env2) (st1 := st5)
      · apply pexec_expr
        exact peval_wasmExport_void (mod := slhDsaModule) (ns := [pid])
          (peval_var (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl) peval_exprs_nil)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; simp [U32_MOD]; omega)
          hmod hhmsgFin
      apply peval_stmts_cons_ret
      apply pexec_ret
      have hcall := peval_wasmExport_i32 (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env2) (st := st5)
        (ns := [pid, IO_SIG, IO_PK])
        (r := if Spec.slhVerifyInternal p msg sig pk then 1#32 else 0#32)
        (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
        (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
          (peval_exprs_cons (peval_var (name := "IO_SIG") (v := pNumOfNat IO_SIG) rfl)
            (peval_exprs_cons (peval_var (name := "IO_PK") (v := pNumOfNat IO_PK) rfl) peval_exprs_nil)))
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> simp [U32_MOD, IO_SIG, IO_PK] <;> omega)
        hmod hverFin
      have hcall' : PEvalTo publicDistProgram (bootedGenv wb) env2 st5
          (.mcall (.var "wasmExports") "slh_verify_finish" [(.var "pid"), (.var "IO_SIG"), (.var "IO_PK")])
          (.val (pNumOfNat (if Spec.slhVerifyInternal p msg sig pk then 1#32 else 0#32).toNat) st6) := by
        simpa [st5, st4, st3, st6, trPre, List.append_assoc] using hcall
      apply peval_binop (by decide) (by decide) hcall' peval_num
      cases hb : Spec.slhVerifyInternal p msg sig pk
      · rw [evalPBinOp_eq_nat (by simp [MAX_SAFE]) (by simp [MAX_SAFE])]; rfl
      · rw [evalPBinOp_eq_nat (by simp [MAX_SAFE]) (by simp [MAX_SAFE])]; rfl
    · simpa [finallyWipeStmts, hst7eq] using hfin
  · rfl

theorem verifyInternal_rejects_bad_inputs (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12)
    (vMsg vSig vPk : PVal)
    (hbad :
      (∀ bs, vMsg ≠ .bytes bs) ∨
      (∀ bs, vSig ≠ .bytes bs) ∨
      (∀ bs, vPk ≠ .bytes bs) ∨
      (∃ bs, vPk = .bytes bs ∧ bs.length ≤ MAX_SAFE ∧ bs.length ≠ 2 * (paramOfId pid).n) ∨
      (∃ bs, vSig = .bytes bs ∧ bs.length ≤ MAX_SAFE ∧ bs.length ≠ (paramOfId pid).sigBytes))
    (hPkS : ∀ bs, vPk = .bytes bs → bs.length ≤ MAX_SAFE)
    (hSigS : ∀ bs, vSig = .bytes bs → bs.length ≤ MAX_SAFE)
    (hNoMV : vMsg ≠ .memView ∧ vSig ≠ .memView ∧ vPk ≠ .memView)
    (st : PubState) :
    PRunsTo publicDistProgram (bootedGenv wb) "verifyInternal"
      [.str (paramNameOfId pid), vMsg, vSig, vPk] st
      (.val (.bool false) st) := by
  have ⟨_, hnHi, hsigHi⟩ := paramOfId_bounds hpid
  let p := paramOfId pid
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpsig_eq : (paramOfId pid).sigBytes = p.sigBytes := rfl
  have h2nS : 2 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hsigS : p.sigBytes ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "name" (.str (paramNameOfId pid)))
    "message" vMsg) "signature" vSig) "publicKey" vPk
  let env1 := pEnvDecl env0 "p" (paramObjVal pid)
  let env2 := pEnvDecl env1 "pid" (pNumOfNat pid)
  have hnotB : ∀ (nm : String) (v : PVal), pEnvLookup env2 nm = some v → v ≠ .memView →
      PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var nm)))
        (.val (.bool (match v with | .bytes _ => false | _ => true)) st) := by
    intro nm v hlk hnmv
    cases v <;> first | exact absurd rfl hnmv | exact peval_unop (peval_instanceofBytes (peval_var hlk)) rfl
  have hcondTrue : PEvalTo publicDistProgram (bootedGenv wb) env2 st
      (.binop .logOr (.binop .logOr (.binop .logOr (.binop .logOr
        (.unop .logNot (.instanceofBytes (.var "message")))
        (.unop .logNot (.instanceofBytes (.var "signature"))))
        (.unop .logNot (.instanceofBytes (.var "publicKey"))))
        (.binop .neq (.prop (.var "publicKey") "length") (.prop (.var "p") "publicKeyBytes")))
        (.binop .neq (.prop (.var "signature") "length") (.prop (.var "p") "signatureBytes")))
      (.val (.bool true) st) := by
    cases hvM : vMsg with
    | bytes msg =>
        have hM : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "message"))) (.val (.bool false) st) :=
          peval_unop (peval_instanceofBytes (peval_var (v := .bytes msg) (by simp [env2, env1, env0, hvM, pEnvDecl, pEnvLookup]))) rfl
        cases hvS : vSig with
        | bytes sig =>
            have hS : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "signature"))) (.val (.bool false) st) :=
              peval_unop (peval_instanceofBytes (peval_var (v := .bytes sig) (by simp [env2, env1, env0, hvS, pEnvDecl, pEnvLookup]))) rfl
            cases hvP : vPk with
            | bytes pk =>
                have hP : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "publicKey"))) (.val (.bool false) st) :=
                  peval_unop (peval_instanceofBytes (peval_var (v := .bytes pk) (by simp [env2, env1, env0, hvP, pEnvDecl, pEnvLookup]))) rfl
                have hpkB : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "publicKeyBytes") (.val (pNumOfNat (2 * p.n)) st) := by
                  simpa [paramObjVal, paramObjFields_pkBytes] using
                    peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
                      (field := "publicKeyBytes") (peval_var (v := paramObjVal pid) rfl)
                have hsigB : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "signatureBytes") (.val (pNumOfNat p.sigBytes) st) := by
                  simpa [paramObjVal, paramObjFields_sigBytes] using
                    peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
                      (field := "signatureBytes") (peval_var (v := paramObjVal pid) rfl)
                by_cases hpkEq : pk.length = 2 * p.n
                · have hneqPk : PEvalTo publicDistProgram (bootedGenv wb) env2 st
                      (.binop .neq (.prop (.var "publicKey") "length") (.prop (.var "p") "publicKeyBytes")) (.val (.bool false) st) :=
                    peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes pk) (by simp [env2, env1, env0, hvP, pEnvDecl, pEnvLookup]))) hpkB
                      (by rw [hpkEq, evalPBinOp_neq_nat h2nS h2nS]; simp)
                  have hsigNe : sig.length ≠ p.sigBytes := by
                    rcases hbad with h | h | h | ⟨bs, hbs, _, hne⟩ | ⟨bs, hbs, _, hne⟩
                    · exact absurd hvM (h msg)
                    · exact absurd hvS (h sig)
                    · exact absurd hvP (h pk)
                    · rw [hvP] at hbs; injection hbs with hbs; subst hbs; exact absurd hpkEq hne
                    · rw [hvS] at hbs; injection hbs with hbs; subst hbs; exact hne
                  have hneqSig : PEvalTo publicDistProgram (bootedGenv wb) env2 st
                      (.binop .neq (.prop (.var "signature") "length") (.prop (.var "p") "signatureBytes")) (.val (.bool true) st) :=
                    peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes sig) (by simp [env2, env1, env0, hvS, pEnvDecl, pEnvLookup]))) hsigB
                      (by rw [evalPBinOp_neq_nat (hSigS sig hvS) hsigS]; simp [hsigNe])
                  exact peval_logOr_false (peval_logOr_false (peval_logOr_false (peval_logOr_false hM hS) hP) hneqPk) hneqSig
                · have hneqPk : PEvalTo publicDistProgram (bootedGenv wb) env2 st
                      (.binop .neq (.prop (.var "publicKey") "length") (.prop (.var "p") "publicKeyBytes")) (.val (.bool true) st) :=
                    peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes pk) (by simp [env2, env1, env0, hvP, pEnvDecl, pEnvLookup]))) hpkB
                      (by rw [evalPBinOp_neq_nat (hPkS pk hvP) h2nS]; simp [hpkEq])
                  exact peval_logOr_true (peval_logOr_false (peval_logOr_false (peval_logOr_false hM hS) hP) hneqPk)
            | _ =>
                have hP := hnotB "publicKey" vPk (by simp [env2, env1, env0, pEnvDecl, pEnvLookup]) hNoMV.2.2
                simp only [hvP] at hP
                exact peval_logOr_true (peval_logOr_true (peval_logOr_false (peval_logOr_false hM hS) hP))
        | _ =>
            have hS := hnotB "signature" vSig (by simp [env2, env1, env0, pEnvDecl, pEnvLookup]) hNoMV.2.1
            simp only [hvS] at hS
            exact peval_logOr_true (peval_logOr_true (peval_logOr_true (peval_logOr_false hM hS)))
    | _ =>
        have hM := hnotB "message" vMsg (by simp [env2, env1, env0, pEnvDecl, pEnvLookup]) hNoMV.1
        simp only [hvM] at hM
        exact peval_logOr_true (peval_logOr_true (peval_logOr_true (peval_logOr_true hM)))
  refine pruns_of_body (fn := fn_verifyInternal) (env0 := env0) (st1 := st)
    (bodyRes := .ret (.bool false) st) ?_ ?_ ?_ ?_
  · rfl
  · exact ⟨6, by simp only [fn_verifyInternal, bindPParams_step_none]; rfl⟩
  · unfold fn_verifyInternal; dsimp only
    apply peval_stmts_cons_next (env1 := env1) (st1 := st)
    · apply pexec_decl
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .str (paramNameOfId pid)) rfl) peval_exprs_nil)
        (getParameters_valid wb st pid hpid)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_decl
      have hidx := peval_index_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env1) (st := st)
        (peval_var (name := "PARAMETER_IDS") (v := .obj parameterIdsFields) rfl)
        (peval_var (name := "name") (v := .str (paramNameOfId pid)) rfl)
      simpa [parameterIds_get pid hpid] using hidx
    apply peval_stmts_cons_ret
    apply pexec_if_true hcondTrue
    apply peval_stmts_cons_ret
    exact pexec_ret peval_bool
  · rfl

theorem verify_verified (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12)
    (msg sig pk ctx : Spec.Bytes)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hsig : sig.length = (paramOfId pid).sigBytes)
    (hpk : pk.length = 2 * (paramOfId pid).n)
    (hctx : ctx.length ≤ 255)
    (st : PubState) (hst : PubStateOK st) :
    let p := paramOfId pid
    ∃ mem' tr,
      let st' : PubState := { st with wasmMem := mem', leak := st.leak ++ tr }
      PRunsTo publicDistProgram (bootedGenv wb) "verify"
        [.str (paramNameOfId pid), .bytes msg, .bytes sig, .bytes pk, .bytes ctx] st
        (.val (.bool (Spec.slhVerify p msg sig ctx pk)) st') ∧
      PubStateOK st' := by
  rcases hst with ⟨hmod, hc, _, _, hsz⟩
  have ⟨hnLo, hnHi, hsigHi⟩ := paramOfId_bounds hpid
  let p := paramOfId pid
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpsig_eq : (paramOfId pid).sigBytes = p.sigBytes := rfl
  let fullMsg := Spec.withContext msg ctx
  have hspec : Spec.slhVerify p msg sig ctx pk = Spec.slhVerifyInternal p fullMsg sig pk := by
    simp [Spec.slhVerify, fullMsg, show ¬ ctx.length > 255 by omega]
  have h2nS : 2 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hsigS : p.sigBytes ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hctxS : ctx.length ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hISIG : IO_SIG ≤ MAX_SAFE := by simp [IO_SIG, MAX_SAFE]
  have hIPK : IO_PK ≤ MAX_SAFE := by simp [IO_PK, MAX_SAFE]
  have hICTX : IO_CTX ≤ MAX_SAFE := by simp [IO_CTX, MAX_SAFE]
  have hfitSig : IO_SIG + sig.length ≤ st.wasmMem.size := by rw [hsz, hsig]; simp [IO_SIG]; omega
  let m1 := Wasm.writeBytes st.wasmMem IO_SIG sig
  have hsz1 : m1.size = 4 * 65536 := (writeBytes_preserves_size hfitSig).trans hsz
  have hc1 : SlhConstantsOK m1 := writeBytes_preserves_slhConstantsOK hc (by decide) hfitSig
  have hfitPk : IO_PK + pk.length ≤ m1.size := by rw [hsz1, hpk]; simp [IO_PK]; omega
  let m2 := Wasm.writeBytes m1 IO_PK pk
  have hsz2 : m2.size = 4 * 65536 := (writeBytes_preserves_size hfitPk).trans hsz1
  have hc2 : SlhConstantsOK m2 := writeBytes_preserves_slhConstantsOK hc1 (by decide) hfitPk
  have hfitCtx : IO_CTX + ctx.length ≤ m2.size := by rw [hsz2]; simp [IO_CTX]; omega
  let m3 := Wasm.writeBytes m2 IO_CTX ctx
  have hsz3 : m3.size = 4 * 65536 := (writeBytes_preserves_size hfitCtx).trans hsz2
  have hc3 : SlhConstantsOK m3 := writeBytes_preserves_slhConstantsOK hc2 (by decide) hfitCtx
  have hrbSig3 : readBytes m3 IO_SIG p.sigBytes = sig := by
    rw [readBytes_writeBytes_disjoint hfitCtx (Or.inl (by simp [IO_SIG, IO_CTX]; omega)),
        readBytes_writeBytes_disjoint hfitPk (Or.inl (by simp [IO_SIG, IO_PK]; omega)),
        ← hsig, writeBytes_readBytes_eq _ _ _ hfitSig]
  have hrbPk3 : readBytes m3 IO_PK (2 * p.n) = pk := by
    rw [readBytes_writeBytes_disjoint hfitCtx (Or.inl (by simp [IO_PK, IO_CTX]; omega)),
        ← hpk, writeBytes_readBytes_eq _ _ _ hfitPk]
  have hrbCtx3 : readBytes m3 IO_CTX ctx.length = ctx := writeBytes_readBytes_eq _ _ _ hfitCtx
  have hctx1 : (1 = 0 ∧ ctx = [] ∨ 1 = 1 ∧ ctx.length ≤ 255) := Or.inr ⟨rfl, hctx⟩
  obtain ⟨m4, trInit, hhmsgInit, hc4, hsz4, hfr4, hhmsgInv4⟩ :=
    C.hmsg_init_verify pid hpid m3 sig pk ctx 1 hc3 hsz3 hctx1 hsig hpk hrbSig3 hrbPk3 (fun _ => hrbCtx3)
  let st4 : PubState := { st with wasmMem := m4, leak := st.leak ++ trInit }
  obtain ⟨m5, hstrHmsg, hc5, hsz5, hfr5, hhmsgInv5⟩ :=
    streamMessage_hmsg_verified C wb pid hpid (sig.take p.n) (Spec.block p pk 0) (Spec.block p pk 1) ctx msg 1
      hctx1 hmsg st4 hmod hc4 hsz4 hhmsgInv4
  obtain ⟨m6, hhmsgFin, hc6, hsz6, hfr6, hhmsgDone6⟩ :=
    C.hmsg_final pid hpid m5 (sig.take p.n) (Spec.block p pk 0) (Spec.block p pk 1) ctx msg 1
      hc5 hsz5 hctx1 hmsg hhmsgInv5
  have hrbSig6 : readBytes m6 IO_SIG p.sigBytes = sig := by
    rw [Wasm.Rules.readBytes_frame hfr6 (Or.inr (by simp [IO_BASE, IO_SIG])),
        Wasm.Rules.readBytes_frame hfr5 (Or.inr (by simp [IO_SIG])),
        Wasm.Rules.readBytes_frame hfr4 (Or.inr (by simp [IO_BASE, IO_SIG])),
        hrbSig3]
  have hrbPk6 : readBytes m6 IO_PK (2 * p.n) = pk := by
    rw [Wasm.Rules.readBytes_frame hfr6 (Or.inr (by simp [IO_BASE, IO_PK])),
        Wasm.Rules.readBytes_frame hfr5 (Or.inr (by simp [IO_SIG, IO_PK])),
        Wasm.Rules.readBytes_frame hfr4 (Or.inr (by simp [IO_BASE, IO_PK])),
        hrbPk3]
  obtain ⟨m7, trVer, hverFin, hc7, hsz7⟩ :=
    C.verify_finish pid hpid m6 sig pk fullMsg hc6 hsz6 hsig hpk (by simpa [fullMsg] using hhmsgDone6) hrbSig6 hrbPk6
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "name" (.str (paramNameOfId pid)))
    "message" (.bytes msg)) "signature" (.bytes sig)) "publicKey" (.bytes pk)) "context" (.bytes ctx)
  let env1 := pEnvDecl env0 "p" (paramObjVal pid)
  let env2 := pEnvDecl env1 "pid" (pNumOfNat pid)
  let trPre := trInit ++ streamHmsgTrace C pid ctx.length 1 msg.length ++ C.hmsgFinalTrace pid ctx.length 1 msg.length ++ trVer
  let st7 : PubState := { st with wasmMem := m7, leak := st.leak ++ trPre }
  obtain ⟨m8, hfin, hinv8⟩ := finallyWipe_verified C wb env2 st7 rfl rfl rfl rfl hmod hc7 hsz7
  refine ⟨m8, trPre ++ C.zeroScratchTrace, ?_, ⟨hmod, hinv8⟩⟩
  have hst8eq : ({ st7 with wasmMem := m8, leak := st7.leak ++ C.zeroScratchTrace } : PubState) =
      { st with wasmMem := m8, leak := st.leak ++ (trPre ++ C.zeroScratchTrace) } := by
    simp [st7, List.append_assoc]
  rw [hspec]
  refine pruns_of_body (fn := fn_verify) (env0 := env0) (st1 := st)
    (bodyRes := .ret (.bool (Spec.slhVerifyInternal p fullMsg sig pk))
      { st with wasmMem := m8, leak := st.leak ++ (trPre ++ C.zeroScratchTrace) }) ?_ ?_ ?_ ?_
  · rfl
  · exact ⟨7, rfl⟩
  · unfold fn_verify; dsimp only
    apply peval_stmts_cons_next (env1 := env1) (st1 := st)
    · apply pexec_decl
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .str (paramNameOfId pid)) rfl) peval_exprs_nil)
        (getParameters_valid wb st pid hpid)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_decl
      have hidx := peval_index_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env1) (st := st)
        (peval_var (name := "PARAMETER_IDS") (v := .obj parameterIdsFields) rfl)
        (peval_var (name := "name") (v := .str (paramNameOfId pid)) rfl)
      simpa [parameterIds_get pid hpid] using hidx
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · have hnotMsg : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "message"))) (.val (.bool false) st) :=
        peval_unop (peval_instanceofBytes (peval_var (v := .bytes msg) rfl)) rfl
      have hnotSig : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "signature"))) (.val (.bool false) st) :=
        peval_unop (peval_instanceofBytes (peval_var (v := .bytes sig) rfl)) rfl
      have hnotPk : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "publicKey"))) (.val (.bool false) st) :=
        peval_unop (peval_instanceofBytes (peval_var (v := .bytes pk) rfl)) rfl
      have hnotCtx : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "context"))) (.val (.bool false) st) :=
        peval_unop (peval_instanceofBytes (peval_var (v := .bytes ctx) rfl)) rfl
      have hpkB : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "publicKeyBytes") (.val (pNumOfNat (2 * p.n)) st) := by
        simpa [paramObjVal, paramObjFields_pkBytes] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
            (field := "publicKeyBytes") (peval_var (v := paramObjVal pid) rfl)
      have hsigB : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "signatureBytes") (.val (pNumOfNat p.sigBytes) st) := by
        simpa [paramObjVal, paramObjFields_sigBytes] using
          peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
            (field := "signatureBytes") (peval_var (v := paramObjVal pid) rfl)
      have hneqPk : PEvalTo publicDistProgram (bootedGenv wb) env2 st
          (.binop .neq (.prop (.var "publicKey") "length") (.prop (.var "p") "publicKeyBytes")) (.val (.bool false) st) :=
        peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes pk) rfl)) hpkB
          (by rw [hpk, evalPBinOp_neq_nat h2nS h2nS]; simp)
      have hneqSig : PEvalTo publicDistProgram (bootedGenv wb) env2 st
          (.binop .neq (.prop (.var "signature") "length") (.prop (.var "p") "signatureBytes")) (.val (.bool false) st) :=
        peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes sig) rfl)) hsigB
          (by rw [hsig, evalPBinOp_neq_nat hsigS hsigS]; simp)
      have hgtCtx : PEvalTo publicDistProgram (bootedGenv wb) env2 st
          (.binop .gt (.prop (.var "context") "length") (.num 255)) (.val (.bool false) st) :=
        peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes ctx) rfl)) peval_num
          (by rw [evalPBinOp_gt_nat hctxS (by simp [MAX_SAFE])]; simp [show ¬ ctx.length > 255 by omega])
      have hcond := peval_logOr_false
        (peval_logOr_false (peval_logOr_false (peval_logOr_false
          (peval_logOr_false (peval_logOr_false hnotMsg hnotSig) hnotPk) hnotCtx) hneqPk) hneqSig) hgtCtx
      exact pexec_if_false hcond peval_stmts_nil
    apply peval_stmts_cons_ret
    apply pexec_tryFinally_ret (st1 := st7) (envFin2 := env2)
      (st2 := { st with wasmMem := m8, leak := st.leak ++ (trPre ++ C.zeroScratchTrace) })
    · let st1 : PubState := { st with wasmMem := m1 }
      let st2 : PubState := { st with wasmMem := m2 }
      let st3 : PubState := { st with wasmMem := m3 }
      let st5 : PubState := { st4 with wasmMem := m5, leak := st4.leak ++ streamHmsgTrace C pid ctx.length 1 msg.length }
      let st6 : PubState := { st5 with wasmMem := m6, leak := st5.leak ++ C.hmsgFinalTrace pid ctx.length 1 msg.length }
      apply peval_stmts_cons_next (env1 := env2) (st1 := st1)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes sig) rfl)
            (peval_exprs_cons (peval_var (v := pNumOfNat IO_SIG) rfl) peval_exprs_nil))
          hISIG hfitSig
      apply peval_stmts_cons_next (env1 := env2) (st1 := st2)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes pk) rfl)
            (peval_exprs_cons (peval_var (v := pNumOfNat IO_PK) rfl) peval_exprs_nil))
          hIPK hfitPk
      apply peval_stmts_cons_next (env1 := env2) (st1 := st3)
      · apply pexec_expr
        exact peval_mcall_memView_set (peval_var (v := .memView) rfl)
          (peval_exprs_cons (peval_var (v := .bytes ctx) rfl)
            (peval_exprs_cons (peval_var (v := pNumOfNat IO_CTX) rfl) peval_exprs_nil))
          hICTX hfitCtx
      apply peval_stmts_cons_next (env1 := env2) (st1 := st4)
      · apply pexec_expr
        have h4 := peval_wasmExport_void (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env2) (st := st3)
          (ns := [pid, IO_SIG, IO_PK, IO_CTX, ctx.length, 1, 0])
          (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (name := "IO_SIG") (v := pNumOfNat IO_SIG) rfl)
              (peval_exprs_cons (peval_var (name := "IO_PK") (v := pNumOfNat IO_PK) rfl)
                (peval_exprs_cons (peval_var (name := "IO_CTX") (v := pNumOfNat IO_CTX) rfl)
                  (peval_exprs_cons (peval_prop_bytes_len (peval_var (name := "context") (v := .bytes ctx) rfl))
                    (peval_exprs_cons peval_num (peval_exprs_cons peval_num peval_exprs_nil)))))))
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [U32_MOD, IO_SIG, IO_PK, IO_CTX] <;> omega)
          hmod hhmsgInit
        simpa [st3, st4] using h4
      apply peval_stmts_cons_next (env1 := env2) (st1 := st5)
      · apply pexec_expr
        exact peval_call_user (by decide) (by decide)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl)
            (peval_exprs_cons (peval_var (v := .bytes msg) rfl) peval_exprs_nil))
          hstrHmsg
      apply peval_stmts_cons_next (env1 := env2) (st1 := st6)
      · apply pexec_expr
        exact peval_wasmExport_void (mod := slhDsaModule) (ns := [pid])
          (peval_var (v := .wasmExports) rfl)
          (peval_exprs_cons (peval_var (v := pNumOfNat pid) rfl) peval_exprs_nil)
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; simp [U32_MOD]; omega)
          hmod hhmsgFin
      apply peval_stmts_cons_ret
      apply pexec_ret
      have hcall := peval_wasmExport_i32 (prog := publicDistProgram) (genv := bootedGenv wb) (mod := slhDsaModule) (env := env2) (st := st6)
        (ns := [pid, IO_SIG, IO_PK])
        (r := if Spec.slhVerifyInternal p fullMsg sig pk then 1#32 else 0#32)
        (peval_var (name := "wasmExports") (v := .wasmExports) rfl)
        (peval_exprs_cons (peval_var (name := "pid") (v := pNumOfNat pid) rfl)
          (peval_exprs_cons (peval_var (name := "IO_SIG") (v := pNumOfNat IO_SIG) rfl)
            (peval_exprs_cons (peval_var (name := "IO_PK") (v := pNumOfNat IO_PK) rfl) peval_exprs_nil)))
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> simp [U32_MOD, IO_SIG, IO_PK] <;> omega)
        hmod hverFin
      have hcall' : PEvalTo publicDistProgram (bootedGenv wb) env2 st6
          (.mcall (.var "wasmExports") "slh_verify_finish" [(.var "pid"), (.var "IO_SIG"), (.var "IO_PK")])
          (.val (pNumOfNat (if Spec.slhVerifyInternal p fullMsg sig pk then 1#32 else 0#32).toNat) st7) := by
        simpa [st6, st5, st4, st7, trPre, List.append_assoc] using hcall
      apply peval_binop (by decide) (by decide) hcall' peval_num
      cases hb : Spec.slhVerifyInternal p fullMsg sig pk
      · rw [evalPBinOp_eq_nat (by simp [MAX_SAFE]) (by simp [MAX_SAFE])]; rfl
      · rw [evalPBinOp_eq_nat (by simp [MAX_SAFE]) (by simp [MAX_SAFE])]; rfl
    · simpa [finallyWipeStmts, hst8eq] using hfin
  · rfl

theorem verify_rejects_bad_inputs (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12)
    (vMsg vSig vPk vCtx : PVal)
    (hbad :
      (∀ bs, vMsg ≠ .bytes bs) ∨
      (∀ bs, vSig ≠ .bytes bs) ∨
      (∀ bs, vPk ≠ .bytes bs) ∨
      (∀ bs, vCtx ≠ .bytes bs) ∨
      (∃ bs, vPk = .bytes bs ∧ bs.length ≤ MAX_SAFE ∧ bs.length ≠ 2 * (paramOfId pid).n) ∨
      (∃ bs, vSig = .bytes bs ∧ bs.length ≤ MAX_SAFE ∧ bs.length ≠ (paramOfId pid).sigBytes) ∨
      (∃ bs, vCtx = .bytes bs ∧ bs.length ≤ MAX_SAFE ∧ bs.length > 255))
    (hPkS : ∀ bs, vPk = .bytes bs → bs.length ≤ MAX_SAFE)
    (hSigS : ∀ bs, vSig = .bytes bs → bs.length ≤ MAX_SAFE)
    (hCtxS : ∀ bs, vCtx = .bytes bs → bs.length ≤ MAX_SAFE)
    (hCtxNotUndef : vCtx ≠ .undef)
    (hNoMV : vMsg ≠ .memView ∧ vSig ≠ .memView ∧ vPk ≠ .memView ∧ vCtx ≠ .memView)
    (st : PubState) :
    PRunsTo publicDistProgram (bootedGenv wb) "verify"
      [.str (paramNameOfId pid), vMsg, vSig, vPk, vCtx] st
      (.val (.bool false) st) := by
  have ⟨_, hnHi, hsigHi⟩ := paramOfId_bounds hpid
  let p := paramOfId pid
  have hpn_eq : (paramOfId pid).n = p.n := rfl
  have hpsig_eq : (paramOfId pid).sigBytes = p.sigBytes := rfl
  have h2nS : 2 * p.n ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  have hsigS : p.sigBytes ≤ MAX_SAFE := by simp [MAX_SAFE]; omega
  let env0 := pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (pEnvDecl (bootedGenv wb) "name" (.str (paramNameOfId pid)))
    "message" vMsg) "signature" vSig) "publicKey" vPk) "context" vCtx
  let env1 := pEnvDecl env0 "p" (paramObjVal pid)
  let env2 := pEnvDecl env1 "pid" (pNumOfNat pid)
  have hnotB : ∀ (nm : String) (v : PVal), pEnvLookup env2 nm = some v → v ≠ .memView →
      PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var nm)))
        (.val (.bool (match v with | .bytes _ => false | _ => true)) st) := by
    intro nm v hlk hnmv
    cases v <;> first | exact absurd rfl hnmv | exact peval_unop (peval_instanceofBytes (peval_var hlk)) rfl
  have hcondTrue : PEvalTo publicDistProgram (bootedGenv wb) env2 st
      (.binop .logOr (.binop .logOr (.binop .logOr (.binop .logOr (.binop .logOr (.binop .logOr
        (.unop .logNot (.instanceofBytes (.var "message")))
        (.unop .logNot (.instanceofBytes (.var "signature"))))
        (.unop .logNot (.instanceofBytes (.var "publicKey"))))
        (.unop .logNot (.instanceofBytes (.var "context"))))
        (.binop .neq (.prop (.var "publicKey") "length") (.prop (.var "p") "publicKeyBytes")))
        (.binop .neq (.prop (.var "signature") "length") (.prop (.var "p") "signatureBytes")))
        (.binop .gt (.prop (.var "context") "length") (.num 255)))
      (.val (.bool true) st) := by
    cases hvM : vMsg with
    | bytes msg =>
        have hM : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "message"))) (.val (.bool false) st) :=
          peval_unop (peval_instanceofBytes (peval_var (v := .bytes msg) (by simp [env2, env1, env0, hvM, pEnvDecl, pEnvLookup]))) rfl
        cases hvS : vSig with
        | bytes sig =>
            have hS : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "signature"))) (.val (.bool false) st) :=
              peval_unop (peval_instanceofBytes (peval_var (v := .bytes sig) (by simp [env2, env1, env0, hvS, pEnvDecl, pEnvLookup]))) rfl
            cases hvP : vPk with
            | bytes pk =>
                have hP : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "publicKey"))) (.val (.bool false) st) :=
                  peval_unop (peval_instanceofBytes (peval_var (v := .bytes pk) (by simp [env2, env1, env0, hvP, pEnvDecl, pEnvLookup]))) rfl
                cases hvC : vCtx with
                | bytes ctx =>
                    have hC : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.unop .logNot (.instanceofBytes (.var "context"))) (.val (.bool false) st) :=
                      peval_unop (peval_instanceofBytes (peval_var (v := .bytes ctx) (by simp [env2, env1, env0, hvC, pEnvDecl, pEnvLookup]))) rfl
                    have hpkB : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "publicKeyBytes") (.val (pNumOfNat (2 * p.n)) st) := by
                      simpa [paramObjVal, paramObjFields_pkBytes] using
                        peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
                          (field := "publicKeyBytes") (peval_var (v := paramObjVal pid) rfl)
                    have hsigB : PEvalTo publicDistProgram (bootedGenv wb) env2 st (.prop (.var "p") "signatureBytes") (.val (pNumOfNat p.sigBytes) st) := by
                      simpa [paramObjVal, paramObjFields_sigBytes] using
                        peval_prop_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env2) (st := st)
                          (field := "signatureBytes") (peval_var (v := paramObjVal pid) rfl)
                    by_cases hpkEq : pk.length = 2 * p.n
                    · have hneqPk : PEvalTo publicDistProgram (bootedGenv wb) env2 st
                          (.binop .neq (.prop (.var "publicKey") "length") (.prop (.var "p") "publicKeyBytes")) (.val (.bool false) st) :=
                        peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes pk) (by simp [env2, env1, env0, hvP, pEnvDecl, pEnvLookup]))) hpkB
                          (by rw [hpkEq, evalPBinOp_neq_nat h2nS h2nS]; simp)
                      by_cases hsigEq : sig.length = p.sigBytes
                      · have hneqSig : PEvalTo publicDistProgram (bootedGenv wb) env2 st
                            (.binop .neq (.prop (.var "signature") "length") (.prop (.var "p") "signatureBytes")) (.val (.bool false) st) :=
                          peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes sig) (by simp [env2, env1, env0, hvS, pEnvDecl, pEnvLookup]))) hsigB
                            (by rw [hsigEq, evalPBinOp_neq_nat hsigS hsigS]; simp)
                        have hctxBig : ctx.length > 255 := by
                          rcases hbad with h | h | h | h | ⟨bs, hbs, _, hne⟩ | ⟨bs, hbs, _, hne⟩ | ⟨bs, hbs, _, hgt⟩
                          · exact absurd hvM (h msg)
                          · exact absurd hvS (h sig)
                          · exact absurd hvP (h pk)
                          · exact absurd hvC (h ctx)
                          · rw [hvP] at hbs; injection hbs with hbs; subst hbs; exact absurd hpkEq hne
                          · rw [hvS] at hbs; injection hbs with hbs; subst hbs; exact absurd hsigEq hne
                          · rw [hvC] at hbs; injection hbs with hbs; subst hbs; exact hgt
                        have hgtCtx : PEvalTo publicDistProgram (bootedGenv wb) env2 st
                            (.binop .gt (.prop (.var "context") "length") (.num 255)) (.val (.bool true) st) :=
                          peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes ctx) (by simp [env2, env1, env0, hvC, pEnvDecl, pEnvLookup]))) peval_num
                            (by rw [evalPBinOp_gt_nat (hCtxS ctx hvC) (by simp [MAX_SAFE])]; simp [hctxBig])
                        exact peval_logOr_false (peval_logOr_false (peval_logOr_false (peval_logOr_false
                          (peval_logOr_false (peval_logOr_false hM hS) hP) hC) hneqPk) hneqSig) hgtCtx
                      · have hneqSig : PEvalTo publicDistProgram (bootedGenv wb) env2 st
                            (.binop .neq (.prop (.var "signature") "length") (.prop (.var "p") "signatureBytes")) (.val (.bool true) st) :=
                          peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes sig) (by simp [env2, env1, env0, hvS, pEnvDecl, pEnvLookup]))) hsigB
                            (by rw [evalPBinOp_neq_nat (hSigS sig hvS) hsigS]; simp [hsigEq])
                        exact peval_logOr_true (peval_logOr_false (peval_logOr_false (peval_logOr_false
                          (peval_logOr_false (peval_logOr_false hM hS) hP) hC) hneqPk) hneqSig)
                    · have hneqPk : PEvalTo publicDistProgram (bootedGenv wb) env2 st
                          (.binop .neq (.prop (.var "publicKey") "length") (.prop (.var "p") "publicKeyBytes")) (.val (.bool true) st) :=
                        peval_binop (by decide) (by decide) (peval_prop_bytes_len (peval_var (v := .bytes pk) (by simp [env2, env1, env0, hvP, pEnvDecl, pEnvLookup]))) hpkB
                          (by rw [evalPBinOp_neq_nat (hPkS pk hvP) h2nS]; simp [hpkEq])
                      exact peval_logOr_true (peval_logOr_true (peval_logOr_false (peval_logOr_false
                        (peval_logOr_false (peval_logOr_false hM hS) hP) hC) hneqPk))
                | _ =>
                    have hC := hnotB "context" vCtx (by simp [env2, env1, env0, pEnvDecl, pEnvLookup]) hNoMV.2.2.2
                    simp only [hvC] at hC
                    exact peval_logOr_true (peval_logOr_true (peval_logOr_true (peval_logOr_false
                      (peval_logOr_false (peval_logOr_false hM hS) hP) hC)))
            | _ =>
                have hP := hnotB "publicKey" vPk (by simp [env2, env1, env0, pEnvDecl, pEnvLookup]) hNoMV.2.2.1
                simp only [hvP] at hP
                exact peval_logOr_true (peval_logOr_true (peval_logOr_true (peval_logOr_true
                  (peval_logOr_false (peval_logOr_false hM hS) hP))))
        | _ =>
            have hS := hnotB "signature" vSig (by simp [env2, env1, env0, pEnvDecl, pEnvLookup]) hNoMV.2.1
            simp only [hvS] at hS
            exact peval_logOr_true (peval_logOr_true (peval_logOr_true (peval_logOr_true
              (peval_logOr_true (peval_logOr_false hM hS)))))
    | _ =>
        have hM := hnotB "message" vMsg (by simp [env2, env1, env0, pEnvDecl, pEnvLookup]) hNoMV.1
        simp only [hvM] at hM
        exact peval_logOr_true (peval_logOr_true (peval_logOr_true (peval_logOr_true
          (peval_logOr_true (peval_logOr_true hM)))))
  refine pruns_of_body (fn := fn_verify) (env0 := env0) (st1 := st)
    (bodyRes := .ret (.bool false) st) ?_ ?_ ?_ ?_
  · rfl
  · exact ⟨7, by simp only [fn_verify, bindPParams_step_none, bindPParams_step_some_ne_undef _ _ _ _ _ _ _ _ _ _ hCtxNotUndef]; rfl⟩
  · unfold fn_verify; dsimp only
    apply peval_stmts_cons_next (env1 := env1) (st1 := st)
    · apply pexec_decl
      exact peval_call_user (by decide) (by decide)
        (peval_exprs_cons (peval_var (v := .str (paramNameOfId pid)) rfl) peval_exprs_nil)
        (getParameters_valid wb st pid hpid)
    apply peval_stmts_cons_next (env1 := env2) (st1 := st)
    · apply pexec_decl
      have hidx := peval_index_obj (prog := publicDistProgram) (genv := bootedGenv wb) (env := env1) (st := st)
        (peval_var (name := "PARAMETER_IDS") (v := .obj parameterIdsFields) rfl)
        (peval_var (name := "name") (v := .str (paramNameOfId pid)) rfl)
      simpa [parameterIds_get pid hpid] using hidx
    apply peval_stmts_cons_ret
    apply pexec_if_true hcondTrue
    apply peval_stmts_cons_ret
    exact pexec_ret peval_bool
  · rfl

/-! ### 8.4 Universal Constant-Time Leakage Corollaries -/

theorem keygen_ct_universal (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12) :
    ∃ tr, ∀ (skSeed skPrf pkSeed : Spec.Bytes) (restRng : List (List (BitVec 8))) (st : PubState),
      skSeed.length = (paramOfId pid).n →
      skPrf.length = (paramOfId pid).n →
      pkSeed.length = (paramOfId pid).n →
      PubStateOK st →
      st.rngTape = skSeed :: skPrf :: pkSeed :: restRng →
      ∃ mem',
        let kp := Spec.slhKeygenInternal (paramOfId pid) skSeed skPrf pkSeed
        PRunsTo publicDistProgram (bootedGenv wb) "keygen" [.str (paramNameOfId pid)] st
          (.val (.obj [("secretKey", .bytes kp.1), ("publicKey", .bytes kp.2)])
            { st with wasmMem := mem', rngTape := restRng, leak := st.leak ++ tr }) ∧
        PubStateOK { st with wasmMem := mem', rngTape := restRng, leak := st.leak ++ tr } :=
  ⟨keygenInternalTrace C pid, fun skSeed skPrf pkSeed restRng st h1 h2 h3 hst htape =>
    keygen_verified C wb pid hpid skSeed skPrf pkSeed restRng h1 h2 h3 st hst htape⟩

theorem keygenInternal_ct_universal (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid : Nat) (hpid : pid < 12) :
    ∃ tr, ∀ (skSeed skPrf pkSeed : Spec.Bytes) (st : PubState),
      skSeed.length = (paramOfId pid).n →
      skPrf.length = (paramOfId pid).n →
      pkSeed.length = (paramOfId pid).n →
      PubStateOK st →
      ∃ mem',
        let kp := Spec.slhKeygenInternal (paramOfId pid) skSeed skPrf pkSeed
        PRunsTo publicDistProgram (bootedGenv wb) "keygenInternal"
          [.str (paramNameOfId pid), .bytes skSeed, .bytes skPrf, .bytes pkSeed] st
          (.val (.obj [("secretKey", .bytes kp.1), ("publicKey", .bytes kp.2)])
            { st with wasmMem := mem', leak := st.leak ++ tr }) ∧
        PubStateOK { st with wasmMem := mem', leak := st.leak ++ tr } :=
  ⟨keygenInternalTrace C pid, fun skSeed skPrf pkSeed st h1 h2 h3 hst =>
    keygenInternal_verified C wb pid hpid skSeed skPrf pkSeed h1 h2 h3 st hst⟩

theorem signInternal_ct_universal (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid msgLen : Nat) (hpid : pid < 12) (hmsgLen : msgLen ≤ MAX_SAFE) :
    ∃ tr, ∀ (msg sk : Spec.Bytes) (optRand : Option Spec.Bytes) (st : PubState),
      msg.length = msgLen →
      sk.length = 4 * (paramOfId pid).n →
      (∀ r, optRand = some r → r.length = (paramOfId pid).n) →
      PubStateOK st →
      let p := paramOfId pid
      let addrnd := optRand.getD (Spec.block p sk 2)
      let optArg : PVal := optRandVal optRand
      ∃ mem',
        PRunsTo publicDistProgram (bootedGenv wb) "signInternal"
          [.str (paramNameOfId pid), .bytes msg, .bytes sk, optArg] st
          (.val (.bytes (Spec.slhSignInternal p msg sk addrnd))
            { st with wasmMem := mem', leak := st.leak ++ tr }) ∧
        PubStateOK { st with wasmMem := mem', leak := st.leak ++ tr } :=
  ⟨signInternalTrace C pid msgLen, fun msg sk optRand st hml hsk hrand hst => by
    subst hml
    exact signInternal_verified C wb pid hpid msg sk optRand hmsgLen hsk hrand st hst⟩

theorem sign_ct_universal (C : SlhDsaWasmContract) (wb : List (BitVec 8))
    (pid ctxLen msgLen : Nat) (hpid : pid < 12) (hctxLen : ctxLen ≤ 255) (hmsgLen : msgLen ≤ MAX_SAFE) :
    ∃ tr, ∀ (msg sk : Spec.Bytes) (ctxOpt : Option Spec.Bytes) (rmode : SignRandMode)
      (optsFields : List (String × PVal)) (st : PubState),
      msg.length = msgLen →
      (ctxOpt.getD []).length = ctxLen →
      pObjGet optsFields "context" = ctxOpt.map PVal.bytes →
      pObjGet optsFields "randomness" = rmode.val →
      sk.length = 4 * (paramOfId pid).n →
      PubStateOK st →
      rmode.Valid (paramOfId pid) st →
      let p := paramOfId pid
      let ctx := ctxOpt.getD []
      let addrnd := rmode.addrnd p sk
      ∃ mem' sig,
        Spec.slhSign p msg ctx sk addrnd = some sig ∧
        PRunsTo publicDistProgram (bootedGenv wb) "sign"
          [.str (paramNameOfId pid), .bytes msg, .bytes sk, .obj optsFields] st
          (.val (.bytes sig)
            { st with wasmMem := mem', rngTape := rmode.nextRng st, leak := st.leak ++ tr }) ∧
        PubStateOK { st with wasmMem := mem', rngTape := rmode.nextRng st, leak := st.leak ++ tr } :=
  ⟨signTrace C pid ctxLen msgLen, fun msg sk ctxOpt rmode optsFields st hml hcl hoc hor hsk hst hrm => by
    subst hml; subst hcl
    exact sign_verified C wb pid hpid msg sk ctxOpt rmode optsFields hoc hor hmsgLen hsk hctxLen st hst hrm⟩

/-! ### 8.5 End-to-End Sequential Round-Trip Completeness Over One Persistent PubState -/

theorem publicDist_roundtrip_internal_complete (C : SlhDsaWasmContract)
    (pid : Nat) (hpid : pid < 12)
    (skSeed skPrf pkSeed msg : Spec.Bytes) (optRand : Option Spec.Bytes)
    (h1 : skSeed.length = (paramOfId pid).n)
    (h2 : skPrf.length = (paramOfId pid).n)
    (h3 : pkSeed.length = (paramOfId pid).n)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hrand : ∀ r, optRand = some r → r.length = (paramOfId pid).n) :
    let optArg : PVal := optRandVal optRand
    ∃ genv st0 st1 st2 st3 sk pk sig,
      PBootsTo publicDistProgram slhDsaWasmBitVecs [] genv st0 ∧
      PRunsTo publicDistProgram genv "keygenInternal"
        [.str (paramNameOfId pid), .bytes skSeed, .bytes skPrf, .bytes pkSeed] st0
        (.val (.obj [("secretKey", .bytes sk), ("publicKey", .bytes pk)]) st1) ∧
      PRunsTo publicDistProgram genv "signInternal"
        [.str (paramNameOfId pid), .bytes msg, .bytes sk, optArg] st1
        (.val (.bytes sig) st2) ∧
      PRunsTo publicDistProgram genv "verifyInternal"
        [.str (paramNameOfId pid), .bytes msg, .bytes sig, .bytes pk] st2
        (.val (.bool true) st3) ∧
      PubStateOK st3 := by
  let p := paramOfId pid
  have hv := paramOfId_valid hpid
  obtain ⟨hboot, hst0⟩ := publicDist_boots []
  let kp := Spec.slhKeygenInternal p skSeed skPrf pkSeed
  obtain ⟨hKeyOk, hPkEq⟩ := Proofs.SpecRoundTrip.keygen_keyOk p hv skSeed skPrf pkSeed h1 h2 h3
  have hskLen : kp.1.length = 4 * p.n := hKeyOk.1
  have hpkLen : kp.2.length = 2 * p.n := by
    rw [hPkEq]; unfold Proofs.SpecRoundTrip.skPk
    rw [List.length_take, List.length_drop]
    change min (2 * p.n) (kp.1.length - 2 * p.n) = 2 * p.n
    rw [hskLen]; omega
  obtain ⟨m1, hkg, hst1⟩ :=
    keygenInternal_verified C slhDsaWasmBitVecs pid hpid skSeed skPrf pkSeed h1 h2 h3 (bootedState []) hst0
  let st1 : PubState := { bootedState [] with wasmMem := m1, leak := (bootedState []).leak ++ keygenInternalTrace C pid }
  let addrnd := optRand.getD (Spec.block p kp.1 2)
  let optArg : PVal := optRandVal optRand
  obtain ⟨m2, hsign, hst2⟩ :=
    signInternal_verified C slhDsaWasmBitVecs pid hpid msg kp.1 optRand hmsg hskLen hrand st1 hst1
  let st2 : PubState := { st1 with wasmMem := m2, leak := st1.leak ++ signInternalTrace C pid msg.length }
  let sig := Spec.slhSignInternal p msg kp.1 addrnd
  have htrue : Spec.slhVerifyInternal p msg sig kp.2 = true := by
    rw [hPkEq]; exact Proofs.SpecRoundTrip.slh_complete_internal p hv msg kp.1 addrnd hKeyOk
  have hsigLen : sig.length = p.sigBytes := by
    by_cases h : sig.length = p.sigBytes
    · exact h
    · simp [Spec.slhVerifyInternal, h] at htrue
  obtain ⟨m3, tr3, hver, hst3⟩ :=
    verifyInternal_verified C slhDsaWasmBitVecs pid hpid msg sig kp.2 hmsg hsigLen hpkLen st2 hst2
  rw [htrue] at hver
  exact ⟨bootedGenv slhDsaWasmBitVecs, bootedState [], st1, st2,
    { st2 with wasmMem := m3, leak := st2.leak ++ tr3 }, kp.1, kp.2, sig,
    hboot, hkg, hsign, hver, hst3⟩

theorem publicDist_roundtrip_complete (C : SlhDsaWasmContract)
    (pid : Nat) (hpid : pid < 12)
    (skSeed skPrf pkSeed msg ctx : Spec.Bytes)
    (hedgedRng : Spec.Bytes)
    (h1 : skSeed.length = (paramOfId pid).n)
    (h2 : skPrf.length = (paramOfId pid).n)
    (h3 : pkSeed.length = (paramOfId pid).n)
    (h4 : hedgedRng.length = (paramOfId pid).n)
    (hmsg : msg.length ≤ MAX_SAFE)
    (hctx : ctx.length ≤ 255) :
    ∃ genv st0 st1 st2 st3 sk pk sig,
      PBootsTo publicDistProgram slhDsaWasmBitVecs [skSeed, skPrf, pkSeed, hedgedRng] genv st0 ∧
      PRunsTo publicDistProgram genv "keygen" [.str (paramNameOfId pid)] st0
        (.val (.obj [("secretKey", .bytes sk), ("publicKey", .bytes pk)]) st1) ∧
      PRunsTo publicDistProgram genv "sign"
        [.str (paramNameOfId pid), .bytes msg, .bytes sk, .obj [("context", .bytes ctx)]] st1
        (.val (.bytes sig) st2) ∧
      PRunsTo publicDistProgram genv "verify"
        [.str (paramNameOfId pid), .bytes msg, .bytes sig, .bytes pk, .bytes ctx] st2
        (.val (.bool true) st3) ∧
      PubStateOK st3 := by
  let p := paramOfId pid
  have hv := paramOfId_valid hpid
  obtain ⟨hboot, hst0⟩ := publicDist_boots [skSeed, skPrf, pkSeed, hedgedRng]
  let kp := Spec.slhKeygenInternal p skSeed skPrf pkSeed
  obtain ⟨hKeyOk, hPkEq⟩ := Proofs.SpecRoundTrip.keygen_keyOk p hv skSeed skPrf pkSeed h1 h2 h3
  have hskLen : kp.1.length = 4 * p.n := hKeyOk.1
  have hpkLen : kp.2.length = 2 * p.n := by
    rw [hPkEq]; unfold Proofs.SpecRoundTrip.skPk
    rw [List.length_take, List.length_drop]
    change min (2 * p.n) (kp.1.length - 2 * p.n) = 2 * p.n
    rw [hskLen]; omega
  obtain ⟨m1, hkg, hst1⟩ :=
    keygen_verified C slhDsaWasmBitVecs pid hpid skSeed skPrf pkSeed [hedgedRng] h1 h2 h3
      (bootedState [skSeed, skPrf, pkSeed, hedgedRng]) hst0 rfl
  let st1 : PubState := { bootedState [skSeed, skPrf, pkSeed, hedgedRng] with
    wasmMem := m1, rngTape := [hedgedRng],
    leak := (bootedState [skSeed, skPrf, pkSeed, hedgedRng]).leak ++ keygenInternalTrace C pid }
  obtain ⟨m2, sig, hSignSpec, hsign, hst2⟩ :=
    sign_verified C slhDsaWasmBitVecs pid hpid msg kp.1 (some ctx) (.hedged hedgedRng [])
      [("context", .bytes ctx)] rfl rfl hmsg hskLen hctx st1 hst1 ⟨rfl, h4⟩
  let st2 : PubState := { st1 with
    wasmMem := m2, rngTape := [],
    leak := st1.leak ++ signTrace C pid ctx.length msg.length }
  obtain ⟨sig', hSignSpec', hVerSpec'⟩ :=
    Proofs.SpecRoundTrip.slh_complete p hv msg ctx kp.1 hedgedRng hctx hKeyOk
  have hsigEq : sig = sig' := by
    have : some sig = some sig' := hSignSpec.symm.trans hSignSpec'
    exact Option.some.inj this
  subst hsigEq
  have htrue : Spec.slhVerify p msg sig ctx kp.2 = true := by rw [hPkEq]; exact hVerSpec'
  have hsigLen : sig.length = p.sigBytes := by
    have hvi : Spec.slhVerifyInternal p (Spec.withContext msg ctx) sig kp.2 = true := by
      simpa [Spec.slhVerify, show ¬ ctx.length > 255 by omega] using htrue
    by_cases h : sig.length = p.sigBytes
    · exact h
    · simp [Spec.slhVerifyInternal, h] at hvi
  obtain ⟨m3, tr3, hver, hst3⟩ :=
    verify_verified C slhDsaWasmBitVecs pid hpid msg sig kp.2 ctx hmsg hsigLen hpkLen hctx st2 hst2
  rw [htrue] at hver
  exact ⟨bootedGenv slhDsaWasmBitVecs, bootedState [skSeed, skPrf, pkSeed, hedgedRng], st1, st2,
    { st2 with wasmMem := m3, leak := st2.leak ++ tr3 }, kp.1, kp.2, sig,
    hboot, hkg, hsign, hver, hst3⟩

end PublicJS.ApiProofs

