import CoreTS.Semantics
import Generated.Params
import Generated.Primitives
import Generated.DistAst
import CoreJS.Rules
import Proofs.Params

namespace CoreJS.DistGlobals

open CoreTS
open CoreJS
open CoreJS.Rules
open Generated.DistAst

/-! ## Value encodings between CoreTS and CoreJS -/

def encFamily : HashFamily → JSVal
  | .sha2  => .str "SHA2"
  | .shake => .str "SHAKE"

def encParams (p : Parameters) : JSVal :=
  .obj [
    ("name", .str p.name),
    ("family", encFamily p.family),
    ("n", jsNumOfNat p.n),
    ("h", jsNumOfNat p.h),
    ("d", jsNumOfNat p.d),
    ("hp", jsNumOfNat p.hp),
    ("a", jsNumOfNat p.a),
    ("k", jsNumOfNat p.k),
    ("lgw", jsNumOfNat p.lgw),
    ("w", jsNumOfNat p.w),
    ("m", jsNumOfNat p.m),
    ("len1", jsNumOfNat p.len1),
    ("len2", jsNumOfNat p.len2),
    ("len", jsNumOfNat p.len),
    ("mdBytes", jsNumOfNat p.mdBytes),
    ("treeBytes", jsNumOfNat p.treeBytes),
    ("leafBytes", jsNumOfNat p.leafBytes),
    ("forsSignatureBytes", jsNumOfNat p.forsSignatureBytes),
    ("xmssSignatureBytes", jsNumOfNat p.xmssSignatureBytes),
    ("signatureBytes", jsNumOfNat p.signatureBytes),
    ("publicKeyBytes", jsNumOfNat p.publicKeyBytes),
    ("secretKeyBytes", jsNumOfNat p.secretKeyBytes)
  ]

def encParamsTSM (x : TSM Parameters) : JSVal :=
  match x with
  | .ok p => encParams p
  | .error _ => .null

def encAdrs (a : Adrs) : JSVal :=
  .obj [
    ("layer", jsNumOfNat a.layer),
    ("tree", .big (Int.ofNat a.tree)),
    ("typ", jsNumOfNat a.typ),
    ("keypair", jsNumOfNat a.keypair),
    ("word2", jsNumOfNat a.word2),
    ("word3", jsNumOfNat a.word3)
  ]

def encU64State (st : U64State) : JSVal :=
  .obj [
    ("hi", .arr (st.hi.map jsNumOfNat)),
    ("lo", .arr (st.lo.map jsNumOfNat))
  ]

def encU64Limbs (st : U64Limbs) : JSVal :=
  .obj [
    ("l3", .arr (st.l3.map jsNumOfNat)),
    ("l2", .arr (st.l2.map jsNumOfNat)),
    ("l1", .arr (st.l1.map jsNumOfNat)),
    ("l0", .arr (st.l0.map jsNumOfNat))
  ]

def encKeyPair (kp : CoreKeyPair) : JSVal :=
  .obj [
    ("secretKey", .bytes kp.secretKey),
    ("publicKey", .bytes kp.publicKey)
  ]

def encOptBytes : Option Bytes → JSVal
  | none => .null
  | some bs => .bytes bs

def verifiedPrimsJS : JSVal :=
  .obj [
    ("sha256", .fnRef "sha256Core"),
    ("sha512", .fnRef "sha512Core"),
    ("shake256", .fnRef "shake256Core"),
    ("hmacSha256", .fnRef "hmacSha256Core"),
    ("hmacSha512", .fnRef "hmacSha512Core"),
    ("bytesEqual", .fnRef "bytesEqualCore")
  ]

/-! ## Helper lemmas -/

theorem bind_ok_ts {α β : Type} {x : TSM α} {f : α → TSM β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

theorem eval_arr_nums {prog globals env} (ns : List Nat) :
    EvalTo prog globals env (.arr (ns.map .num)) (.arr (ns.map jsNumOfNat)) := by
  apply eval_arr
  induction ns with
  | nil => exact evalList_nil
  | cons n ns ih => exact evalList_cons (eval_num n) ih

/-! ## buildParameters bridge -/

theorem buildParameters_runsTo (globals : Env)
    (name : String) (family : HashFamily) (n h d a k m : Nat) (p : Parameters)
    (hts : Generated.Params.buildParameters name family n h d a k m = .ok p) :
    RunsTo distProgram globals "buildParameters"
      [.str name, encFamily family, jsNumOfNat n, jsNumOfNat h, jsNumOfNat d,
       jsNumOfNat a, jsNumOfNat k, jsNumOfNat m]
      (encParams p) := by
  unfold Generated.Params.buildParameters at hts
  rcases bind_ok_ts hts with ⟨w, hw, hts⟩
  rcases bind_ok_ts hts with ⟨hp, hhp, hts⟩
  rcases bind_ok_ts hts with ⟨t3, ht3, hts⟩
  rcases bind_ok_ts hts with ⟨t4, ht4, hts⟩
  rcases bind_ok_ts hts with ⟨t5, ht5, hts⟩
  rcases bind_ok_ts hts with ⟨len1, hlen1, hts⟩
  rcases bind_ok_ts hts with ⟨t7, ht7, hts⟩
  rcases bind_ok_ts hts with ⟨t8, ht8, hts⟩
  rcases bind_ok_ts hts with ⟨clz9, hclz9, hts⟩
  rcases bind_ok_ts hts with ⟨t10, ht10, hts⟩
  rcases bind_ok_ts hts with ⟨div11, hdiv11, hts⟩
  rcases bind_ok_ts hts with ⟨len2, hlen2, hts⟩
  rcases bind_ok_ts hts with ⟨len, hlen, hts⟩
  rcases bind_ok_ts hts with ⟨t14, ht14, hts⟩
  rcases bind_ok_ts hts with ⟨t15, ht15, hts⟩
  rcases bind_ok_ts hts with ⟨mdBytes, hmd, hts⟩
  rcases bind_ok_ts hts with ⟨t17, ht17, hts⟩
  rcases bind_ok_ts hts with ⟨t18, ht18, hts⟩
  rcases bind_ok_ts hts with ⟨treeBytes, htree, hts⟩
  rcases bind_ok_ts hts with ⟨t20, ht20, hts⟩
  rcases bind_ok_ts hts with ⟨leafBytes, hleaf, hts⟩
  rcases bind_ok_ts hts with ⟨t22, ht22, hts⟩
  rcases bind_ok_ts hts with ⟨t23, ht23, hts⟩
  rcases bind_ok_ts hts with ⟨forsSig, hfors, hts⟩
  rcases bind_ok_ts hts with ⟨t25, ht25, hts⟩
  rcases bind_ok_ts hts with ⟨xmssSig, hxmss, hts⟩
  rcases bind_ok_ts hts with ⟨t27, ht27, hts⟩
  rcases bind_ok_ts hts with ⟨t28, ht28, hts⟩
  rcases bind_ok_ts hts with ⟨t29, ht29, hts⟩
  rcases bind_ok_ts hts with ⟨t30, ht30, hts⟩
  rcases bind_ok_ts hts with ⟨t31, ht31, hts⟩
  rcases bind_ok_ts hts with ⟨t32, ht32, hts⟩
  rcases bind_ok_ts hts with ⟨sigBytes, hsig, hts⟩
  rcases bind_ok_ts hts with ⟨pkBytes, hpk, hts⟩
  rcases bind_ok_ts hts with ⟨skBytes, hsk, hts⟩
  cases hts
  apply runsTo_intro (f := fn_buildParameters) rfl rfl
  dsimp only [fn_buildParameters]
  refine exec_seq (exec_decl (eval_num 4)) ?_
  refine exec_seq (exec_decl (eval_shl32_ts (eval_num 1) (eval_var_local rfl) hw)) ?_
  refine exec_seq (exec_decl (eval_divFloor_ts (eval_var_local rfl) (eval_var_local rfl) hhp)) ?_
  refine exec_seq (exec_decl (eval_divFloor_ts
    (eval_sub_ts (eval_add_ts (eval_mul_ts (eval_num 8) (eval_var_local rfl) ht3) (eval_var_local rfl) ht4) (eval_num 1) ht5)
    (eval_var_local rfl) hlen1)) ?_
  refine exec_seq (exec_decl (eval_add_ts
    (eval_divFloor_ts
      (eval_sub_ts (eval_num 31)
        (eval_clz32_ts (eval_mul_ts (eval_var_local rfl) (eval_sub_ts (eval_var_local rfl) (eval_num 1) ht7) ht8) hclz9)
        ht10)
      (eval_var_local rfl) hdiv11)
    (eval_num 1) hlen2)) ?_
  refine exec_seq (exec_decl (eval_add_ts (eval_var_local rfl) (eval_var_local rfl) hlen)) ?_
  refine exec_seq (exec_decl (eval_divFloor_ts
    (eval_add_ts (eval_mul_ts (eval_var_local rfl) (eval_var_local rfl) ht14) (eval_num 7) ht15)
    (eval_num 8) hmd)) ?_
  refine exec_seq (exec_decl (eval_divFloor_ts
    (eval_add_ts (eval_sub_ts (eval_var_local rfl) (eval_var_local rfl) ht17) (eval_num 7) ht18)
    (eval_num 8) htree)) ?_
  refine exec_seq (exec_decl (eval_divFloor_ts
    (eval_add_ts (eval_var_local rfl) (eval_num 7) ht20)
    (eval_num 8) hleaf)) ?_
  refine exec_seq (exec_decl (eval_mul_ts
    (eval_mul_ts (eval_var_local rfl) (eval_add_ts (eval_num 1) (eval_var_local rfl) ht22) ht23)
    (eval_var_local rfl) hfors)) ?_
  refine exec_seq (exec_decl (eval_mul_ts
    (eval_add_ts (eval_var_local rfl) (eval_var_local rfl) ht25)
    (eval_var_local rfl) hxmss)) ?_
  refine exec_seq (exec_decl (eval_mul_ts
    (eval_add_ts
      (eval_add_ts
        (eval_add_ts (eval_num 1)
          (eval_mul_ts (eval_var_local rfl) (eval_add_ts (eval_num 1) (eval_var_local rfl) ht27) ht28) ht29)
        (eval_var_local rfl) ht30)
      (eval_mul_ts (eval_var_local rfl) (eval_var_local rfl) ht31) ht32)
    (eval_var_local rfl) hsig)) ?_
  refine exec_seq (exec_decl (eval_mul_ts (eval_num 2) (eval_var_local rfl) hpk)) ?_
  refine exec_seq (exec_decl (eval_mul_ts (eval_num 4) (eval_var_local rfl) hsk)) ?_
  refine exec_seq_ret (exec_ret (eval_obj ?_))
  repeat first | exact evalFields_nil | refine evalFields_cons (eval_var_local rfl) ?_

/-! ## Global environment produced by evaluating distProgram.consts -/

def distGlobals : Env := [
  ("FORS_PRF", jsNumOfNat 6),
  ("WOTS_PRF", jsNumOfNat 5),
  ("FORS_ROOTS", jsNumOfNat 4),
  ("FORS_TREE", jsNumOfNat 3),
  ("TREE", jsNumOfNat 2),
  ("WOTS_PK", jsNumOfNat 1),
  ("WOTS_HASH", jsNumOfNat 0),
  ("VERIFIED_PRIMITIVES", verifiedPrimsJS),
  ("KECCAK_RC_0", .arr (Generated.Primitives.KECCAK_RC_0.map jsNumOfNat)),
  ("KECCAK_RC_1", .arr (Generated.Primitives.KECCAK_RC_1.map jsNumOfNat)),
  ("KECCAK_RC_2", .arr (Generated.Primitives.KECCAK_RC_2.map jsNumOfNat)),
  ("KECCAK_RC_3", .arr (Generated.Primitives.KECCAK_RC_3.map jsNumOfNat)),
  ("KECCAK_ROT_MASK", .arr (Generated.Primitives.KECCAK_ROT_MASK.map jsNumOfNat)),
  ("KECCAK_ROT_RS", .arr (Generated.Primitives.KECCAK_ROT_RS.map jsNumOfNat)),
  ("KECCAK_ROT_S", .arr (Generated.Primitives.KECCAK_ROT_S.map jsNumOfNat)),
  ("KECCAK_ROT_Q", .arr (Generated.Primitives.KECCAK_ROT_Q.map jsNumOfNat)),
  ("H512_0", .arr (Generated.Primitives.H512_0.map jsNumOfNat)),
  ("H512_1", .arr (Generated.Primitives.H512_1.map jsNumOfNat)),
  ("H512_2", .arr (Generated.Primitives.H512_2.map jsNumOfNat)),
  ("H512_3", .arr (Generated.Primitives.H512_3.map jsNumOfNat)),
  ("K512_0", .arr (Generated.Primitives.K512_0.map jsNumOfNat)),
  ("K512_1", .arr (Generated.Primitives.K512_1.map jsNumOfNat)),
  ("K512_2", .arr (Generated.Primitives.K512_2.map jsNumOfNat)),
  ("K512_3", .arr (Generated.Primitives.K512_3.map jsNumOfNat)),
  ("H256_LO", .arr (Generated.Primitives.H256_LO.map jsNumOfNat)),
  ("H256_HI", .arr (Generated.Primitives.H256_HI.map jsNumOfNat)),
  ("K256_LO", .arr (Generated.Primitives.K256_LO.map jsNumOfNat)),
  ("K256_HI", .arr (Generated.Primitives.K256_HI.map jsNumOfNat)),
  ("SLH_DSA_SHAKE_256F", encParamsTSM Generated.Params.SLH_DSA_SHAKE_256F),
  ("SLH_DSA_SHAKE_256S", encParamsTSM Generated.Params.SLH_DSA_SHAKE_256S),
  ("SLH_DSA_SHAKE_192F", encParamsTSM Generated.Params.SLH_DSA_SHAKE_192F),
  ("SLH_DSA_SHAKE_192S", encParamsTSM Generated.Params.SLH_DSA_SHAKE_192S),
  ("SLH_DSA_SHAKE_128F", encParamsTSM Generated.Params.SLH_DSA_SHAKE_128F),
  ("SLH_DSA_SHAKE_128S", encParamsTSM Generated.Params.SLH_DSA_SHAKE_128S),
  ("SLH_DSA_SHA2_256F", encParamsTSM Generated.Params.SLH_DSA_SHA2_256F),
  ("SLH_DSA_SHA2_256S", encParamsTSM Generated.Params.SLH_DSA_SHA2_256S),
  ("SLH_DSA_SHA2_192F", encParamsTSM Generated.Params.SLH_DSA_SHA2_192F),
  ("SLH_DSA_SHA2_192S", encParamsTSM Generated.Params.SLH_DSA_SHA2_192S),
  ("SLH_DSA_SHA2_128F", encParamsTSM Generated.Params.SLH_DSA_SHA2_128F),
  ("SLH_DSA_SHA2_128S", encParamsTSM Generated.Params.SLH_DSA_SHA2_128S)
]

private theorem foldlM_consts_mono (prog : Program) (cs : List ConstDef) (fuel fuel' : Nat)
    (hle : fuel ≤ fuel') (env env' : Env)
    (hok : cs.foldlM (fun e c => do let v ← evalExpr prog e fuel [] c.init; .ok (envDecl e c.name v)) env = .ok env') :
    cs.foldlM (fun e c => do let v ← evalExpr prog e fuel' [] c.init; .ok (envDecl e c.name v)) env = .ok env' := by
  induction cs generalizing env with
  | nil => simpa using hok
  | cons c rest ih =>
    simp only [List.foldlM_cons, bind, Except.bind] at hok ⊢
    cases hv : evalExpr prog env fuel [] c.init with
    | error _ => rw [hv] at hok; cases hok
    | ok v =>
      rw [hv] at hok
      rw [evalExpr_mono hle hv]
      exact ih (envDecl env c.name v) hok

private theorem foldlM_consts_cons {prog : Program} {c : ConstDef} {rest : List ConstDef} {env env' : Env} {v : JSVal}
    (hv : EvalTo prog env [] c.init v)
    (hrest : ∃ f, rest.foldlM (fun e c => do let v ← evalExpr prog e f [] c.init; .ok (envDecl e c.name v)) (envDecl env c.name v) = .ok env') :
    ∃ f, (c :: rest).foldlM (fun e c => do let v ← evalExpr prog e f [] c.init; .ok (envDecl e c.name v)) env = .ok env' := by
  rcases hv with ⟨f1, h1⟩; rcases hrest with ⟨f2, h2⟩
  refine ⟨max f1 f2, ?_⟩
  simp only [List.foldlM_cons, bind, Except.bind, evalExpr_mono (Nat.le_max_left f1 f2) h1]
  exact foldlM_consts_mono prog rest f2 (max f1 f2) (Nat.le_max_right f1 f2) _ _ h2

private theorem eval_const_param (env : Env)
    (name : String) (famStr : String) (fam : HashFamily) (hfam : encFamily fam = .str famStr)
    (n h d a k m : Nat) (x : TSM Parameters)
    (hx : x = Generated.Params.buildParameters name fam n h d a k m)
    (hok : ∃ p, x = .ok p) :
    EvalTo distProgram env []
      (.mcall (.var "Object") "freeze"
        [.call "buildParameters" [.str name, .str famStr, .num n, .num h, .num d, .num a, .num k, .num m]])
      (encParamsTSM x) := by
  rcases hok with ⟨p, hp⟩
  have hb : Generated.Params.buildParameters name fam n h d a k m = .ok p := by rw [← hx, hp]
  rw [show encParamsTSM x = encParams p by simp [encParamsTSM, hp]]
  apply eval_object_freeze
  apply eval_call_fn (vs := [.str name, encFamily fam, jsNumOfNat n, jsNumOfNat h, jsNumOfNat d,
                              jsNumOfNat a, jsNumOfNat k, jsNumOfNat m])
  · rw [hfam]
    exact evalList_cons (eval_str _) (evalList_cons (eval_str _)
      (evalList_cons (eval_num _) (evalList_cons (eval_num _)
        (evalList_cons (eval_num _) (evalList_cons (eval_num _)
          (evalList_cons (eval_num _) (evalList_cons (eval_num _) evalList_nil)))))))
  · rfl
  · exact buildParameters_runsTo env name fam n h d a k m p hb

private theorem param_ok_of_matches {x : TSM Parameters} {sp : Spec.Params}
    (hm : ∃ p, x = .ok p ∧ Proofs.Params.ParamsMatch p sp) : ∃ p, x = .ok p := by
  rcases hm with ⟨p, hp, _⟩; exact ⟨p, hp⟩

/-- Evaluating all 29 top-level constants of dist/{params,primitives,core}.js produces distGlobals! -/
theorem evalConsts_distProgram : ∃ fuel, evalConsts distProgram fuel = .ok distGlobals := by
  unfold evalConsts; dsimp only [distProgram, distConsts]
  refine foldlM_consts_cons (eval_const_param _ _ "SHA2" .sha2 rfl 16 63 7 12 14 30 _ rfl (param_ok_of_matches Proofs.Params.sha2_128s_matches)) ?_
  refine foldlM_consts_cons (eval_const_param _ _ "SHA2" .sha2 rfl 16 66 22 6 33 34 _ rfl (param_ok_of_matches Proofs.Params.sha2_128f_matches)) ?_
  refine foldlM_consts_cons (eval_const_param _ _ "SHA2" .sha2 rfl 24 63 7 14 17 39 _ rfl (param_ok_of_matches Proofs.Params.sha2_192s_matches)) ?_
  refine foldlM_consts_cons (eval_const_param _ _ "SHA2" .sha2 rfl 24 66 22 8 33 42 _ rfl (param_ok_of_matches Proofs.Params.sha2_192f_matches)) ?_
  refine foldlM_consts_cons (eval_const_param _ _ "SHA2" .sha2 rfl 32 64 8 14 22 47 _ rfl (param_ok_of_matches Proofs.Params.sha2_256s_matches)) ?_
  refine foldlM_consts_cons (eval_const_param _ _ "SHA2" .sha2 rfl 32 68 17 9 35 49 _ rfl (param_ok_of_matches Proofs.Params.sha2_256f_matches)) ?_
  refine foldlM_consts_cons (eval_const_param _ _ "SHAKE" .shake rfl 16 63 7 12 14 30 _ rfl (param_ok_of_matches Proofs.Params.shake_128s_matches)) ?_
  refine foldlM_consts_cons (eval_const_param _ _ "SHAKE" .shake rfl 16 66 22 6 33 34 _ rfl (param_ok_of_matches Proofs.Params.shake_128f_matches)) ?_
  refine foldlM_consts_cons (eval_const_param _ _ "SHAKE" .shake rfl 24 63 7 14 17 39 _ rfl (param_ok_of_matches Proofs.Params.shake_192s_matches)) ?_
  refine foldlM_consts_cons (eval_const_param _ _ "SHAKE" .shake rfl 24 66 22 8 33 42 _ rfl (param_ok_of_matches Proofs.Params.shake_192f_matches)) ?_
  refine foldlM_consts_cons (eval_const_param _ _ "SHAKE" .shake rfl 32 64 8 14 22 47 _ rfl (param_ok_of_matches Proofs.Params.shake_256s_matches)) ?_
  refine foldlM_consts_cons (eval_const_param _ _ "SHAKE" .shake rfl 32 68 17 9 35 49 _ rfl (param_ok_of_matches Proofs.Params.shake_256f_matches)) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.K256_HI) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.K256_LO) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.H256_HI) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.H256_LO) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.K512_3) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.K512_2) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.K512_1) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.K512_0) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.H512_3) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.H512_2) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.H512_1) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.H512_0) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.KECCAK_ROT_Q) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.KECCAK_ROT_S) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.KECCAK_ROT_RS) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.KECCAK_ROT_MASK) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.KECCAK_RC_3) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.KECCAK_RC_2) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.KECCAK_RC_1) ?_
  refine foldlM_consts_cons (eval_arr_nums Generated.Primitives.KECCAK_RC_0) ?_
  refine foldlM_consts_cons (eval_object_freeze (eval_obj (
    evalFields_cons (eval_var_fn rfl rfl (f := fn_sha256Core) rfl)
    (evalFields_cons (eval_var_fn rfl rfl (f := fn_sha512Core) rfl)
    (evalFields_cons (eval_var_fn rfl rfl (f := fn_shake256Core) rfl)
    (evalFields_cons (eval_var_fn rfl rfl (f := fn_hmacSha256Core) rfl)
    (evalFields_cons (eval_var_fn rfl rfl (f := fn_hmacSha512Core) rfl)
    (evalFields_cons (eval_var_fn rfl rfl (f := fn_bytesEqualCore) rfl) evalFields_nil)))))))) ?_
  refine foldlM_consts_cons (eval_num 0) ?_
  refine foldlM_consts_cons (eval_num 1) ?_
  refine foldlM_consts_cons (eval_num 2) ?_
  refine foldlM_consts_cons (eval_num 3) ?_
  refine foldlM_consts_cons (eval_num 4) ?_
  refine foldlM_consts_cons (eval_num 5) ?_
  refine foldlM_consts_cons (eval_num 6) ?_
  exact ⟨1, rfl⟩

/-! ## Global lookup theorems (all O(1) rfl!) -/

theorem distGlobals_K256_HI : envLookup distGlobals "K256_HI" = some (.arr (Generated.Primitives.K256_HI.map jsNumOfNat)) := rfl
theorem distGlobals_K256_LO : envLookup distGlobals "K256_LO" = some (.arr (Generated.Primitives.K256_LO.map jsNumOfNat)) := rfl
theorem distGlobals_H256_HI : envLookup distGlobals "H256_HI" = some (.arr (Generated.Primitives.H256_HI.map jsNumOfNat)) := rfl
theorem distGlobals_H256_LO : envLookup distGlobals "H256_LO" = some (.arr (Generated.Primitives.H256_LO.map jsNumOfNat)) := rfl
theorem distGlobals_K512_3 : envLookup distGlobals "K512_3" = some (.arr (Generated.Primitives.K512_3.map jsNumOfNat)) := rfl
theorem distGlobals_K512_2 : envLookup distGlobals "K512_2" = some (.arr (Generated.Primitives.K512_2.map jsNumOfNat)) := rfl
theorem distGlobals_K512_1 : envLookup distGlobals "K512_1" = some (.arr (Generated.Primitives.K512_1.map jsNumOfNat)) := rfl
theorem distGlobals_K512_0 : envLookup distGlobals "K512_0" = some (.arr (Generated.Primitives.K512_0.map jsNumOfNat)) := rfl
theorem distGlobals_H512_3 : envLookup distGlobals "H512_3" = some (.arr (Generated.Primitives.H512_3.map jsNumOfNat)) := rfl
theorem distGlobals_H512_2 : envLookup distGlobals "H512_2" = some (.arr (Generated.Primitives.H512_2.map jsNumOfNat)) := rfl
theorem distGlobals_H512_1 : envLookup distGlobals "H512_1" = some (.arr (Generated.Primitives.H512_1.map jsNumOfNat)) := rfl
theorem distGlobals_H512_0 : envLookup distGlobals "H512_0" = some (.arr (Generated.Primitives.H512_0.map jsNumOfNat)) := rfl
theorem distGlobals_KECCAK_ROT_Q : envLookup distGlobals "KECCAK_ROT_Q" = some (.arr (Generated.Primitives.KECCAK_ROT_Q.map jsNumOfNat)) := rfl
theorem distGlobals_KECCAK_ROT_S : envLookup distGlobals "KECCAK_ROT_S" = some (.arr (Generated.Primitives.KECCAK_ROT_S.map jsNumOfNat)) := rfl
theorem distGlobals_KECCAK_ROT_RS : envLookup distGlobals "KECCAK_ROT_RS" = some (.arr (Generated.Primitives.KECCAK_ROT_RS.map jsNumOfNat)) := rfl
theorem distGlobals_KECCAK_ROT_MASK : envLookup distGlobals "KECCAK_ROT_MASK" = some (.arr (Generated.Primitives.KECCAK_ROT_MASK.map jsNumOfNat)) := rfl
theorem distGlobals_KECCAK_RC_3 : envLookup distGlobals "KECCAK_RC_3" = some (.arr (Generated.Primitives.KECCAK_RC_3.map jsNumOfNat)) := rfl
theorem distGlobals_KECCAK_RC_2 : envLookup distGlobals "KECCAK_RC_2" = some (.arr (Generated.Primitives.KECCAK_RC_2.map jsNumOfNat)) := rfl
theorem distGlobals_KECCAK_RC_1 : envLookup distGlobals "KECCAK_RC_1" = some (.arr (Generated.Primitives.KECCAK_RC_1.map jsNumOfNat)) := rfl
theorem distGlobals_KECCAK_RC_0 : envLookup distGlobals "KECCAK_RC_0" = some (.arr (Generated.Primitives.KECCAK_RC_0.map jsNumOfNat)) := rfl
theorem distGlobals_VERIFIED_PRIMITIVES : envLookup distGlobals "VERIFIED_PRIMITIVES" = some verifiedPrimsJS := rfl
theorem distGlobals_WOTS_HASH : envLookup distGlobals "WOTS_HASH" = some (jsNumOfNat 0) := rfl
theorem distGlobals_WOTS_PK : envLookup distGlobals "WOTS_PK" = some (jsNumOfNat 1) := rfl
theorem distGlobals_TREE : envLookup distGlobals "TREE" = some (jsNumOfNat 2) := rfl
theorem distGlobals_FORS_TREE : envLookup distGlobals "FORS_TREE" = some (jsNumOfNat 3) := rfl
theorem distGlobals_FORS_ROOTS : envLookup distGlobals "FORS_ROOTS" = some (jsNumOfNat 4) := rfl
theorem distGlobals_WOTS_PRF : envLookup distGlobals "WOTS_PRF" = some (jsNumOfNat 5) := rfl
theorem distGlobals_FORS_PRF : envLookup distGlobals "FORS_PRF" = some (jsNumOfNat 6) := rfl

end CoreJS.DistGlobals

