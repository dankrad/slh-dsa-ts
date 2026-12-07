import CoreJS.SmiCT

/-!
# Sound Abstract Smi-Bound & Constant-Time Verifier + Proofs for `dist/primitives.js`

Proves strict V8 31-bit Smi safety (`0 ≤ n < 2^30`) and constant-time leakage
independence (`trace1 = trace2` for all equal-length inputs) for all 6
cryptographic primitives in `dist/primitives.js` (`Generated.DistAst.distProgram`):

- `sha256Core_smi_ct`
- `sha512Core_smi_ct`
- `shake256Core_smi_ct`
- `hmacSha256Core_smi_ct`
- `hmacSha512Core_smi_ct`
- `bytesEqualCore_smi_ct`
-/

namespace CoreJS.SmiCT

open CoreJS
open CoreJS.Rules
open CoreJS.DistGlobals
open Generated.DistAst

/-! ## Abstract Smi + public/secret shape domain -/

inductive AbsVal where
  | pubNum      (n : Nat)
  | secNum      (hi : Nat)
  | pubBig      (z : Int)
  | pubBool     (b : Bool)
  | secBool
  | secBytes    (len : Nat)
  | pubArr      (ns : List Nat)
  | secArr      (len : Nat) (hi : Nat)
  | secBytesArr (lens : List Nat)
  | obj         (fields : List (String × AbsVal))
  deriving Repr

abbrev AbsEnv := List (String × AbsVal)

def absLookup : AbsEnv → String → Option AbsVal
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else absLookup rest name

def absSet : AbsEnv → String → AbsVal → AbsEnv
  | [], name, v => [(name, v)]
  | (k, v0) :: rest, name, v =>
      if k == name then (k, v) :: rest else (k, v0) :: absSet rest name v

def absDecl (env : AbsEnv) (name : String) (v : AbsVal) : AbsEnv := (name, v) :: env

def absObjGet : List (String × AbsVal) → String → Option AbsVal
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else absObjGet rest name

inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : All2 R [] []
  | cons {a b as bs} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

theorem All2.length_eq {α β} {R : α → β → Prop} {as bs} (h : All2 R as bs) : as.length = bs.length := by
  induction h with | nil => rfl | cons _ _ ih => simp [ih]

def isBuiltinName (s : String) : Bool :=
  s == "BigInt" || s == "Number" || s == "zeroBytes" || s == "sliceBytes" ||
  s == "concat" || s == "bytesFromNumbers" || s == "concatNums"

theorem evalBuiltinCall_none_of_not_builtin {fname : String} {vs : List JSVal}
    (h : isBuiltinName fname = false) : evalBuiltinCall fname vs = none := by
  unfold evalBuiltinCall
  split <;> simp [isBuiltinName] at h ⊢

mutual
inductive ValMatches : JSVal → AbsVal → Prop where
  | pubNum {n : Nat} (hlt : n < SMI_LIMIT) :
      ValMatches (jsNumOfNat n) (.pubNum n)
  | secNum {n hi : Nat} (hle : n ≤ hi) (hlt : hi < SMI_LIMIT) :
      ValMatches (jsNumOfNat n) (.secNum hi)
  | pubBig (z : Int) :
      ValMatches (.big z) (.pubBig z)
  | pubBool (b : Bool) :
      ValMatches (.bool b) (.pubBool b)
  | secBool (b : Bool) :
      ValMatches (.bool b) .secBool
  | secBytes {bs : List (BitVec 8)} {len : Nat} (hlen : bs.length = len) :
      ValMatches (.bytes bs) (.secBytes len)
  | pubArr {ns : List Nat} (hall : ∀ n ∈ ns, n < SMI_LIMIT) :
      ValMatches (.arr (ns.map jsNumOfNat)) (.pubArr ns)
  | secArr {xs : List JSVal} {len hi : Nat} (hlen : xs.length = len) (hlt : hi < SMI_LIMIT)
      (hall : ∀ v ∈ xs, ∃ n : Nat, v = jsNumOfNat n ∧ n ≤ hi) :
      ValMatches (.arr xs) (.secArr len hi)
  | secBytesArr {xs : List JSVal} {lens : List Nat} (hlen : xs.length = lens.length)
      (hall : ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < lens.length),
        ∃ bs, xs[i]'h1 = .bytes bs ∧ bs.length = lens[i]'h2) :
      ValMatches (.arr xs) (.secBytesArr lens)
  | obj {fvs : List (String × JSVal)} {afs : List (String × AbsVal)}
      (h : FieldsMatch fvs afs) :
      ValMatches (.obj fvs) (.obj afs)

inductive FieldsMatch : List (String × JSVal) → List (String × AbsVal) → Prop where
  | nil : FieldsMatch [] []
  | cons {k v av fvs afs} : ValMatches v av → FieldsMatch fvs afs →
      FieldsMatch ((k, v) :: fvs) ((k, av) :: afs)
end

def EnvMatches (env : Env) (aenv : AbsEnv) : Prop :=
  (∀ x, absLookup aenv x = none → envLookup env x = none) ∧
  (∀ x av, absLookup aenv x = some av → ∃ v, envLookup env x = some v ∧ ValMatches v av)

inductive AbsStmtRes where
  | cont (env : AbsEnv)
  | returned (v : AbsVal)
  deriving Repr

inductive StmtResMatches : StmtRes → AbsStmtRes → Prop where
  | cont {env aenv} (h : EnvMatches env aenv) : StmtResMatches (.cont env) (.cont aenv)
  | returned {v av} (h : ValMatches v av) : StmtResMatches (.returned v) (.returned av)

/-! ## Helper lemmas on `ValMatches` and `EnvMatches` -/

theorem smi_lt_maxSafe {n : Nat} (h : n < SMI_LIMIT) : n ≤ MAX_SAFE := by
  unfold SMI_LIMIT MAX_SAFE at *; omega

theorem smi_lt_i32 {n : Nat} (h : n < SMI_LIMIT) : n < I32_HALF := by
  unfold SMI_LIMIT I32_HALF at *; omega

theorem smi_lt_u32 {n : Nat} (h : n < SMI_LIMIT) : n < U32_MOD := by
  unfold SMI_LIMIT U32_MOD at *; omega

theorem valMatches_checkSmi {v : JSVal} {av : AbsVal} (h : ValMatches v av) :
    checkSmiVal v = .ok v := by
  cases h with
  | pubNum hlt => exact checkSmiVal_nat hlt
  | secNum hle hlt => exact checkSmiVal_nat (by omega)
  | _ => rfl

private theorem envMatches_decl {env aenv x v av}
    (hm : EnvMatches env aenv) (hv : ValMatches v av) :
    EnvMatches (envDecl env x v) (absDecl aenv x av) := by
  constructor
  · intro y hy; unfold absDecl absLookup at hy; unfold envDecl envLookup
    by_cases hxy : (x == y) = true
    · simp [hxy] at hy
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hm.1 y hy
  · intro y ay hy; unfold absDecl absLookup at hy; unfold envDecl envLookup
    by_cases hxy : (x == y) = true
    · simp only [hxy, ↓reduceIte, Option.some.injEq] at hy; subst hy; exact ⟨v, by simp [hxy], hv⟩
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hy ⊢; exact hm.2 y ay hy

private theorem envLookup_set_same_eq {env : Env} {x : String} {v : JSVal} :
    envLookup (envSet env x v) x = some v := by
  induction env with
  | nil => simp [envSet, envLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k, v0⟩; simp only [envSet]
    by_cases hkx : (k == x) = true
    · simp [hkx, envLookup]
    · simp only [hkx, Bool.false_eq_true, ↓reduceIte, envLookup]; exact ih

private theorem envLookup_set_ne_eq {env : Env} {x y : String} {v : JSVal} (hne : (x == y) = false) :
    envLookup (envSet env x v) y = envLookup env y := by
  induction env with
  | nil => simp [envSet, envLookup, hne]
  | cons kv rest ih =>
    rcases kv with ⟨k, v0⟩; simp only [envSet]
    by_cases hkx : (k == x) = true
    · have h1 : k = x := beq_iff_eq.mp hkx; subst h1; simp [envLookup, hne]
    · simp only [hkx, Bool.false_eq_true, ↓reduceIte, envLookup]
      by_cases hky : (k == y) = true
      · simp [hky]
      · simp only [hky, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem absLookup_set_same_eq {env : AbsEnv} {x : String} {v : AbsVal} :
    absLookup (absSet env x v) x = some v := by
  induction env with
  | nil => simp [absSet, absLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k, v0⟩; simp only [absSet]
    by_cases hkx : (k == x) = true
    · simp [hkx, absLookup]
    · simp only [hkx, Bool.false_eq_true, ↓reduceIte, absLookup]; exact ih

private theorem absLookup_set_ne_eq {env : AbsEnv} {x y : String} {v : AbsVal} (hne : (x == y) = false) :
    absLookup (absSet env x v) y = absLookup env y := by
  induction env with
  | nil => simp [absSet, absLookup, hne]
  | cons kv rest ih =>
    rcases kv with ⟨k, v0⟩; simp only [absSet]
    by_cases hkx : (k == x) = true
    · have h1 : k = x := beq_iff_eq.mp hkx; subst h1; simp [absLookup, hne]
    · simp only [hkx, Bool.false_eq_true, ↓reduceIte, absLookup]
      by_cases hky : (k == y) = true
      · simp [hky]
      · simp only [hky, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem envMatches_set {env aenv x v av}
    (hm : EnvMatches env aenv) (hv : ValMatches v av) :
    EnvMatches (envSet env x v) (absSet aenv x av) := by
  constructor
  · intro y hy
    by_cases hxy : (x == y) = true
    · have h1 : x = y := beq_iff_eq.mp hxy; subst h1; rw [absLookup_set_same_eq] at hy; cases hy
    · have hne : (x == y) = false := Bool.eq_false_iff.mpr hxy
      rw [absLookup_set_ne_eq hne] at hy; rw [envLookup_set_ne_eq hne]; exact hm.1 y hy
  · intro y ay hy
    by_cases hxy : (x == y) = true
    · have h1 : x = y := beq_iff_eq.mp hxy; subst h1
      rw [absLookup_set_same_eq] at hy; cases hy
      exact ⟨v, envLookup_set_same_eq, hv⟩
    · have hne : (x == y) = false := Bool.eq_false_iff.mpr hxy
      rw [absLookup_set_ne_eq hne] at hy; rw [envLookup_set_ne_eq hne]; exact hm.2 y ay hy

private theorem envMatches_zip_rev {params : List String} {vs : List JSVal} {avs : List AbsVal}
    (h : All2 ValMatches vs avs) :
    EnvMatches (params.zip vs).reverse (params.zip avs).reverse := by
  suffices hgo : ∀ (ps : List String) vs avs env aenv,
      All2 ValMatches vs avs → EnvMatches env aenv →
      EnvMatches ((ps.zip vs).reverse ++ env) ((ps.zip avs).reverse ++ aenv) by
    simpa using hgo params vs avs [] [] h ⟨fun _ _ => rfl, fun _ _ h => by cases h⟩
  intro ps; induction ps with
  | nil => intro _ _ env aenv _ hm; simpa using hm
  | cons p rest ih =>
    intro vs avs env aenv hvm hm
    cases hvm with
    | nil => simpa using hm
    | cons hv hrest =>
      simp only [List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih _ _ (envDecl env p _) (absDecl aenv p _) hrest (envMatches_decl hm hv)

theorem objGet_matches : ∀ {fvs : List (String × JSVal)} {afs : List (String × AbsVal)} {field : String} {av : AbsVal},
    FieldsMatch fvs afs → absObjGet afs field = some av →
    ∃ v, objGet fvs field = some v ∧ ValMatches v av
  | _, _, _, _, .nil, hg => by cases hg
  | _, _, field, av, .cons (k := k) hval hrest, hg => by
    simp only [absObjGet] at hg; simp only [objGet]
    by_cases hk : (k == field) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hg; subst hg; exact ⟨_, by simp [hk], hval⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hg ⊢; exact objGet_matches hrest hg

/-! ## Computable Smi + CT Abstract Interpreter -/

def absBinOp (op : BinOp) (v1 v2 : AbsVal) : Option AbsVal :=
  match op, v1, v2 with
  | .add, .pubNum a, .pubNum b => if a + b < SMI_LIMIT then some (.pubNum (a + b)) else none
  | .sub, .pubNum a, .pubNum b => if b ≤ a ∧ a < SMI_LIMIT then some (.pubNum (a - b)) else none
  | .mul, .pubNum a, .pubNum b => if a * b < SMI_LIMIT then some (.pubNum (a * b)) else none
  | .mod, .pubNum a, .pubNum b => if b > 0 ∧ a < SMI_LIMIT ∧ b < SMI_LIMIT then some (.pubNum (a % b)) else none
  | .eq,  .pubNum a, .pubNum b => if a < SMI_LIMIT ∧ b < SMI_LIMIT then some (.pubBool (a == b)) else none
  | .neq, .pubNum a, .pubNum b => if a < SMI_LIMIT ∧ b < SMI_LIMIT then some (.pubBool (a != b)) else none
  | .lt,  .pubNum a, .pubNum b => if a < SMI_LIMIT ∧ b < SMI_LIMIT then some (.pubBool (decide (a < b))) else none
  | .gt,  .pubNum a, .pubNum b => if a < SMI_LIMIT ∧ b < SMI_LIMIT then some (.pubBool (decide (a > b))) else none
  | .add, .secNum h1, .secNum h2 => if h1 + h2 < SMI_LIMIT then some (.secNum (h1 + h2)) else none
  | .add, .secNum h1, .pubNum b  => if h1 + b < SMI_LIMIT then some (.secNum (h1 + b)) else none
  | .add, .pubNum a,  .secNum h2 => if a + h2 < SMI_LIMIT then some (.secNum (a + h2)) else none
  | .bitAnd, .secNum h1, .pubNum m => if h1 < SMI_LIMIT ∧ m < SMI_LIMIT then some (.secNum (min h1 m)) else none
  | .bitAnd, .pubNum m,  .secNum h2 => if m < SMI_LIMIT ∧ h2 < SMI_LIMIT then some (.secNum (min m h2)) else none
  | .bitAnd, .secNum h1, .secNum h2 => if h1 < SMI_LIMIT ∧ h2 < SMI_LIMIT then some (.secNum (min h1 h2)) else none
  | .bitOr, .secNum h1, .secNum h2 => if h1 < 65536 ∧ h2 < 65536 then some (.secNum 65535) else none
  | .bitOr, .secNum h1, .pubNum b  => if h1 < 65536 ∧ b < 65536 then some (.secNum 65535) else none
  | .bitOr, .pubNum a,  .secNum h2 => if a < 65536 ∧ h2 < 65536 then some (.secNum 65535) else none
  | .bitXor, .secNum h1, .secNum h2 => if h1 < 65536 ∧ h2 < 65536 then some (.secNum 65535) else none
  | .bitXor, .secNum h1, .pubNum b  => if h1 < 65536 ∧ b < 65536 then some (.secNum 65535) else none
  | .bitXor, .pubNum a,  .secNum h2 => if a < 65536 ∧ h2 < 65536 then some (.secNum 65535) else none
  | .shl, .secNum h1, .pubNum s =>
      if h1 < SMI_LIMIT ∧ s < 32 ∧ h1 * 2 ^ s < SMI_LIMIT then some (.secNum (h1 * 2 ^ s)) else none
  | .ushr, .secNum h1, .pubNum s =>
      if h1 < SMI_LIMIT ∧ s < 32 then some (.secNum (h1 / 2 ^ s)) else none
  | .eq, .secNum h1, .pubNum b => if h1 < SMI_LIMIT ∧ b < SMI_LIMIT then some .secBool else none
  | .shl, .pubBig a, .pubBig b => if a ≥ 0 ∧ b ≥ 0 then some (.pubBig (Int.ofNat (a.toNat <<< b.toNat))) else none
  | .shr, .pubBig a, .pubBig b => if a ≥ 0 ∧ b ≥ 0 then some (.pubBig (Int.ofNat (a.toNat >>> b.toNat))) else none
  | .bitAnd, .pubBig a, .pubBig b => if a ≥ 0 ∧ b ≥ 0 then some (.pubBig (Int.ofNat (a.toNat &&& b.toNat))) else none
  | _, _, _ => none

def absBuiltin (fname : String) (args : List AbsVal) : Option AbsVal :=
  match fname, args with
  | "BigInt", [.pubNum n] => if n < SMI_LIMIT then some (.pubBig (Int.ofNat n)) else none
  | "Number", [.pubBig z] => if 0 ≤ z ∧ z < Int.ofNat SMI_LIMIT then some (.pubNum z.toNat) else none
  | "zeroBytes", [.pubNum n] => if n < SMI_LIMIT then some (.secBytes n) else none
  | "sliceBytes", [.secBytes len, .pubNum s, .pubNum e] =>
      if s ≤ e ∧ e ≤ len ∧ e < SMI_LIMIT then some (.secBytes (e - s)) else none
  | "concat", [.secBytesArr lens] => some (.secBytes (lens.foldl (· + ·) 0))
  | "bytesFromNumbers", [.secArr len hi] => if hi < 256 then some (.secBytes len) else none
  | _, _ => none

def absIsSmiNum : AbsVal → Bool
  | .secNum hi => decide (hi < SMI_LIMIT)
  | .pubNum n  => decide (n < SMI_LIMIT)
  | _          => false

def absNumBound : AbsVal → Nat
  | .secNum hi => hi
  | .pubNum n  => n
  | _          => 0

private theorem absFoldMax_props (init : Nat) (l : List AbsVal)
    (hinit : init < SMI_LIMIT) (hall : l.all absIsSmiNum = true) :
    l.foldl (fun acc v => max acc (absNumBound v)) init < SMI_LIMIT ∧
    ∀ v ∈ l, absNumBound v ≤ l.foldl (fun acc v => max acc (absNumBound v)) init := by
  have hle_init : ∀ (xs : List AbsVal) m k, m ≤ k → m ≤ xs.foldl (fun acc v => max acc (absNumBound v)) k := by
    intro xs; induction xs with
    | nil => intro _ _ h; exact h
    | cons y ys ih => intro m k h; simp only [List.foldl_cons]; exact ih m _ (by omega)
  induction l generalizing init with
  | nil => exact ⟨hinit, fun _ hm => by cases hm⟩
  | cons x rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hxlt : absNumBound x < SMI_LIMIT := by cases x <;> simp [absIsSmiNum, absNumBound] at hall ⊢; all_goals exact hall.1
    rcases ih (max init (absNumBound x)) (by omega) hall.2 with ⟨hltF, hallF⟩
    refine ⟨by simpa [List.foldl_cons] using hltF, fun v hv => ?_⟩
    simp only [List.mem_cons] at hv; rcases hv with rfl | hmem
    · simp only [List.foldl_cons]; exact hle_init rest (absNumBound v) (max init (absNumBound v)) (by omega)
    · simpa [List.foldl_cons] using hallF v hmem

mutual
def absEvalExpr (prog : Program) (globals : AbsEnv) :
    Nat → AbsEnv → Expr → Option (AbsVal × List LeakEvent)
  | 0, _, _ => none
  | fuel + 1, env, e =>
    match e with
    | .num n => if n < SMI_LIMIT then some (.pubNum n, []) else none
    | .big z => some (.pubBig z, [])
    | .bool b => some (.pubBool b, [])
    | .var name =>
        match absLookup env name with
        | some v => some (v, [])
        | none =>
            match absLookup globals name with
            | some v => some (v, [])
            | none => none
    | .binop op e1 e2 => do
        let (v1, t1) ← absEvalExpr prog globals fuel env e1
        let (v2, t2) ← absEvalExpr prog globals fuel env e2
        let v ← absBinOp op v1 v2
        some (v, t1 ++ t2)
    | .cond ec et ee => do
        let (vc, tc) ← absEvalExpr prog globals fuel env ec
        match vc with
        | .pubBool true => do
            let (vt, tt) ← absEvalExpr prog globals fuel env et
            some (vt, tc ++ [.branch true] ++ tt)
        | .pubBool false => do
            let (ve, te) ← absEvalExpr prog globals fuel env ee
            some (ve, tc ++ [.branch false] ++ te)
        | _ => none
    | .prop objE field => do
        let (vo, to_) ← absEvalExpr prog globals fuel env objE
        match vo, field with
        | .secBytes len, "length" => if len < SMI_LIMIT then some (.pubNum len, to_) else none
        | .secArr len _, "length" => if len < SMI_LIMIT then some (.pubNum len, to_) else none
        | .pubArr ns, "length" => if ns.length < SMI_LIMIT then some (.pubNum ns.length, to_) else none
        | .obj fields, _ => do
            let v ← absObjGet fields field
            some (v, to_)
        | _, _ => none
    | .index arrE idxE => do
        let (va, ta) ← absEvalExpr prog globals fuel env arrE
        let (vi, ti) ← absEvalExpr prog globals fuel env idxE
        match vi with
        | .pubNum i =>
            match va with
            | .secBytes len => if i < len ∧ i < SMI_LIMIT then some (.secNum 255, ta ++ ti ++ [.byteIdx i]) else none
            | .secArr len hi => if i < len ∧ i < SMI_LIMIT ∧ hi < SMI_LIMIT then some (.secNum hi, ta ++ ti ++ [.arrIdx i]) else none
            | .pubArr ns =>
                if h : i < ns.length then
                  if i < SMI_LIMIT ∧ ns[i]'h < SMI_LIMIT then some (.pubNum (ns[i]'h), ta ++ ti ++ [.arrIdx i]) else none
                else none
            | _ => none
        | _ => none
    | .arr es => do
        let (vs, ts) ← absEvalList prog globals fuel env es
        match vs with
        | [] => some (.secArr 0 0, ts)
        | _ =>
            if vs.all (fun v => match v with | .secBytes _ => true | _ => false) then
              let lens := vs.map (fun v => match v with | .secBytes l => l | _ => 0)
              some (.secBytesArr lens, ts)
            else if vs.all absIsSmiNum then
              let maxHi := vs.foldl (fun acc v => max acc (absNumBound v)) 0
              some (.secArr vs.length maxHi, ts)
            else none
    | .obj fs => do
        let (fvs, ts) ← absEvalFields prog globals fuel env fs
        some (.obj fvs, ts)
    | .call fname argEs => do
        let (argVs, tArgs) ← absEvalList prog globals fuel env argEs
        match absBuiltin fname argVs with
        | some v => some (v, tArgs)
        | none =>
            if isBuiltinName fname then none else
            match lookupFn prog.fns fname with
            | some fn =>
                if fn.params.length != argVs.length then none
                else
                  match absExecStmts prog globals fuel ((fn.params.zip argVs).reverse) fn.body with
                  | some (.returned v, tBody) => some (v, tArgs ++ tBody)
                  | _ => none
            | none => none
    | .mcall recv m args =>
        match recv, m, args with
        | .var "Math", "floor", [.binop .div e1 e2] => do
            let (v1, t1) ← absEvalExpr prog globals fuel env e1
            let (v2, t2) ← absEvalExpr prog globals fuel env e2
            match v1, v2 with
            | .pubNum a, .pubNum b =>
                if b > 0 ∧ a < SMI_LIMIT ∧ b < SMI_LIMIT then some (.pubNum (a / b), t1 ++ t2)
                else none
            | _, _ => none
        | _, _, _ => none
    | _ => none

def absEvalList (prog : Program) (globals : AbsEnv) :
    Nat → AbsEnv → List Expr → Option (List AbsVal × List LeakEvent)
  | 0, _, _ => none
  | _, _, [] => some ([], [])
  | fuel + 1, env, e :: rest => do
      let (v, t1) ← absEvalExpr prog globals fuel env e
      let (vs, t2) ← absEvalList prog globals fuel env rest
      some (v :: vs, t1 ++ t2)

def absEvalFields (prog : Program) (globals : AbsEnv) :
    Nat → AbsEnv → List (String × Expr) → Option (List (String × AbsVal) × List LeakEvent)
  | 0, _, _ => none
  | _, _, [] => some ([], [])
  | fuel + 1, env, (k, e) :: rest => do
      let (v, t1) ← absEvalExpr prog globals fuel env e
      let (fvs, t2) ← absEvalFields prog globals fuel env rest
      some ((k, v) :: fvs, t1 ++ t2)

def absExecStmt (prog : Program) (globals : AbsEnv) :
    Nat → AbsEnv → Stmt → Option (AbsStmtRes × List LeakEvent)
  | 0, _, _ => none
  | fuel + 1, env, s =>
    match s with
    | .decl name init => do
        let (v, t) ← absEvalExpr prog globals fuel env init
        some (.cont (absDecl env name v), t)
    | .assign name rhs => do
        let (v, t) ← absEvalExpr prog globals fuel env rhs
        some (.cont (absSet env name v), t)
    | .push arrName elemE => do
        let (v, t) ← absEvalExpr prog globals fuel env elemE
        match absLookup env arrName, v with
        | some (.secArr len hi), .secNum h2 =>
            if hi < SMI_LIMIT ∧ h2 < SMI_LIMIT then
              some (.cont (absSet env arrName (.secArr (len + 1) (max hi h2))), t)
            else none
        | some (.secArr len hi), .pubNum n =>
            if hi < SMI_LIMIT ∧ n < SMI_LIMIT then
              some (.cont (absSet env arrName (.secArr (len + 1) (max hi n))), t)
            else none
        | some (.secArr 0 _), .secBytes blen =>
            some (.cont (absSet env arrName (.secBytesArr [blen])), t)
        | some (.secBytesArr lens), .secBytes blen =>
            some (.cont (absSet env arrName (.secBytesArr (lens ++ [blen]))), t)
        | _, _ => none
    | .ret expr => do
        let (v, t) ← absEvalExpr prog globals fuel env expr
        some (.returned v, t)
    | .ifStmt cond tb eb => do
        let (vc, tc) ← absEvalExpr prog globals fuel env cond
        match vc with
        | .pubBool true => do
            let (r, tr) ← absExecStmts prog globals fuel env tb
            some (r, tc ++ [.branch true] ++ tr)
        | .pubBool false => do
            let (r, tr) ← absExecStmts prog globals fuel env eb
            some (r, tc ++ [.branch false] ++ tr)
        | _ => none
    | .forRange var countE body => do
        let (vc, tc) ← absEvalExpr prog globals fuel env countE
        match vc with
        | .pubNum n =>
            if n < SMI_LIMIT then do
              let (r, tr) ← absExecForRange prog globals fuel (absDecl env var (.pubNum 0)) var 0 n body
              some (r, tc ++ tr)
            else none
        | _ => none
    | .whileStmt _ _ => none

def absExecForRange (prog : Program) (globals : AbsEnv) :
    Nat → AbsEnv → String → Nat → Nat → List Stmt → Option (AbsStmtRes × List LeakEvent)
  | 0, _, _, _, _, _ => none
  | _, env, _, _, 0, _ => some (.cont env, [.branch false])
  | fuel + 1, env, var, i, rem + 1, body =>
      if i < SMI_LIMIT then
        match absExecStmts prog globals fuel (absSet env var (.pubNum i)) body with
        | some (.cont env1, tb) => do
            let (r, tr) ← absExecForRange prog globals fuel env1 var (i + 1) rem body
            some (r, [.branch true] ++ tb ++ tr)
        | some (.returned v, tb) => some (.returned v, [.branch true] ++ tb)
        | none => none
      else none

def absExecStmts (prog : Program) (globals : AbsEnv) :
    Nat → AbsEnv → List Stmt → Option (AbsStmtRes × List LeakEvent)
  | 0, _, _ => none
  | _, env, [] => some (.cont env, [])
  | fuel + 1, env, s :: rest =>
      match absExecStmt prog globals fuel env s with
      | some (.cont env1, t1) => do
          let (r, t2) ← absExecStmts prog globals fuel env1 rest
          some (r, t1 ++ t2)
      | some (.returned v, t1) => some (.returned v, t1)
      | none => none
end

/-! ## Soundness of `absBinOp`, `absBuiltin`, and `absExecStmts` -/

theorem asSafeNat_ofNat {n : Nat} (h : n ≤ MAX_SAFE) :
    asSafeNat (Float64.ofSafeInt (Int.ofNat n)) = .ok n := by
  unfold asSafeNat; rw [asSafeInt_ofNat h]; simp [bind, Except.bind]

theorem checkSafeInt_ofNat {n : Nat} (h : n ≤ MAX_SAFE) :
    checkSafeInt (Int.ofNat n) = .ok (jsNumOfNat n) := by
  unfold checkSafeInt jsNumOfNat; simp [Int.natAbs_natCast, h]

theorem absBinOp_sound {op v1 v2 av1 av2 av}
    (hm1 : ValMatches v1 av1) (hm2 : ValMatches v2 av2)
    (h : absBinOp op av1 av2 = some av) :
    ∃ v, evalBinOp op v1 v2 = .ok v ∧ checkSmiVal v = .ok v ∧ ValMatches v av := by
  have add_ok : ∀ {a b hi : Nat}, a + b ≤ hi → hi < SMI_LIMIT →
      ∃ v, evalBinOp .add (jsNumOfNat a) (jsNumOfNat b) = .ok v ∧ checkSmiVal v = .ok v ∧ v = jsNumOfNat (a + b) := by
    intro a b hi hle hlt
    refine ⟨jsNumOfNat (a + b), ?_, checkSmiVal_nat (by omega), rfl⟩
    simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat (smi_lt_maxSafe (by omega : a < SMI_LIMIT)),
      asSafeInt_ofNat (smi_lt_maxSafe (by omega : b < SMI_LIMIT)), bind, Except.bind]
    rw [show Int.ofNat a + Int.ofNat b = Int.ofNat (a + b) by rfl]
    exact checkSafeInt_ofNat (smi_lt_maxSafe (by omega))
  have and_ok : ∀ {a b : Nat}, a < SMI_LIMIT → b < SMI_LIMIT →
      evalBinOp .bitAnd (jsNumOfNat a) (jsNumOfNat b) = .ok (jsNumOfNat (a &&& b)) ∧
      (a &&& b) ≤ min a b ∧ (a &&& b) < SMI_LIMIT := by
    intro a b ha hb
    have hle : (a &&& b) ≤ min a b := Nat.le_min.mpr ⟨Nat.and_le_left, Nat.and_le_right⟩
    have hlt : (a &&& b) < SMI_LIMIT := by omega
    refine ⟨?_, hle, hlt⟩
    simp only [evalBinOp, jsNumOfNat, jsNumOfInt, asSafeInt_ofNat (smi_lt_maxSafe ha),
      asSafeInt_ofNat (smi_lt_maxSafe hb), ecmaBitAnd, ecmaToUint32_ofNat a (smi_lt_u32 ha),
      ecmaToUint32_ofNat b (smi_lt_u32 hb), ecmaToInt32_ofNat_lt _ (smi_lt_i32 hlt), bind, Except.bind]
  have or_ok : ∀ {a b : Nat}, a < 65536 → b < 65536 →
      evalBinOp .bitOr (jsNumOfNat a) (jsNumOfNat b) = .ok (jsNumOfNat (a ||| b)) ∧ (a ||| b) ≤ 65535 := by
    intro a b ha hb
    have hlt16 : (a ||| b) < 2 ^ 16 := Nat.or_lt_two_pow (by omega) (by omega)
    have hlt : (a ||| b) < SMI_LIMIT := by unfold SMI_LIMIT; omega
    refine ⟨?_, by omega⟩
    simp only [evalBinOp, jsNumOfNat, jsNumOfInt, asSafeInt_ofNat (smi_lt_maxSafe (by unfold SMI_LIMIT; omega : a < SMI_LIMIT)),
      asSafeInt_ofNat (smi_lt_maxSafe (by unfold SMI_LIMIT; omega : b < SMI_LIMIT)), ecmaBitOr,
      ecmaToUint32_ofNat a (smi_lt_u32 (by unfold SMI_LIMIT; omega)),
      ecmaToUint32_ofNat b (smi_lt_u32 (by unfold SMI_LIMIT; omega)),
      ecmaToInt32_ofNat_lt _ (smi_lt_i32 hlt), bind, Except.bind]
  have xor_ok : ∀ {a b : Nat}, a < 65536 → b < 65536 →
      evalBinOp .bitXor (jsNumOfNat a) (jsNumOfNat b) = .ok (jsNumOfNat (a ^^^ b)) ∧ (a ^^^ b) ≤ 65535 := by
    intro a b ha hb
    have hlt16 : (a ^^^ b) < 2 ^ 16 := Nat.xor_lt_two_pow (by omega) (by omega)
    have hlt : (a ^^^ b) < SMI_LIMIT := by unfold SMI_LIMIT; omega
    refine ⟨?_, by omega⟩
    simp only [evalBinOp, jsNumOfNat, jsNumOfInt, asSafeInt_ofNat (smi_lt_maxSafe (by unfold SMI_LIMIT; omega : a < SMI_LIMIT)),
      asSafeInt_ofNat (smi_lt_maxSafe (by unfold SMI_LIMIT; omega : b < SMI_LIMIT)), ecmaBitXor,
      ecmaToUint32_ofNat a (smi_lt_u32 (by unfold SMI_LIMIT; omega)),
      ecmaToUint32_ofNat b (smi_lt_u32 (by unfold SMI_LIMIT; omega)),
      ecmaToInt32_ofNat_lt _ (smi_lt_i32 hlt), bind, Except.bind]
  cases op with
  | add =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    · rename_i a ha b hb; by_cases hc : a + b < SMI_LIMIT
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases add_ok (Nat.le_refl _) hc with ⟨v, hev, hcs, rfl⟩; exact ⟨_, hev, hcs, .pubNum hc⟩
      · simp [hc] at h
    · rename_i a ha n2 hi2 hle2 hhi2; by_cases hc : a + hi2 < SMI_LIMIT
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases add_ok (by omega : a + n2 ≤ a + hi2) hc with ⟨v, hev, hcs, rfl⟩; exact ⟨_, hev, hcs, .secNum (by omega) hc⟩
      · simp [hc] at h
    · rename_i n1 hi1 hle1 hhi1 b hb; by_cases hc : hi1 + b < SMI_LIMIT
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases add_ok (by omega : n1 + b ≤ hi1 + b) hc with ⟨v, hev, hcs, rfl⟩; exact ⟨_, hev, hcs, .secNum (by omega) hc⟩
      · simp [hc] at h
    · rename_i n1 hi1 hle1 hhi1 n2 hi2 hle2 hhi2; by_cases hc : hi1 + hi2 < SMI_LIMIT
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases add_ok (by omega : n1 + n2 ≤ hi1 + hi2) hc with ⟨v, hev, hcs, rfl⟩; exact ⟨_, hev, hcs, .secNum (by omega) hc⟩
      · simp [hc] at h
  | sub =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    rename_i a ha b hb; by_cases hc : b ≤ a ∧ a < SMI_LIMIT
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
      refine ⟨jsNumOfNat (a - b), ?_, checkSmiVal_nat (by omega), .pubNum (by omega)⟩
      simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat (smi_lt_maxSafe ha), asSafeInt_ofNat (smi_lt_maxSafe hb), bind, Except.bind]
      simp only [Int.ofNat_eq_natCast]; rw [← Int.natCast_sub hc.1]
      exact checkSafeInt_ofNat (smi_lt_maxSafe (by omega))
    · simp [hc] at h
  | mul =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    rename_i a ha b hb; by_cases hc : a * b < SMI_LIMIT
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      refine ⟨jsNumOfNat (a * b), ?_, checkSmiVal_nat hc, .pubNum hc⟩
      simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat (smi_lt_maxSafe ha), asSafeInt_ofNat (smi_lt_maxSafe hb), bind, Except.bind]
      rw [show Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) by rfl]
      exact checkSafeInt_ofNat (smi_lt_maxSafe hc)
    · simp [hc] at h
  | div =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> cases h
  | mod =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    rename_i a ha b hb; by_cases hc : b > 0 ∧ a < SMI_LIMIT ∧ b < SMI_LIMIT
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
      have hmlt : a % b < SMI_LIMIT := Nat.lt_trans (Nat.mod_lt a hc.1) hb
      refine ⟨jsNumOfNat (a % b), ?_, checkSmiVal_nat hmlt, .pubNum hmlt⟩
      simp only [evalBinOp, jsNumOfNat, asSafeNat_ofNat (smi_lt_maxSafe ha), asSafeNat_ofNat (smi_lt_maxSafe hb), hc.1, ↓reduceIte, bind, Except.bind]
    · simp [hc] at h
  | bitAnd =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    · rename_i a ha n2 hi2 hle2 hhi2; by_cases hc : a < SMI_LIMIT ∧ hi2 < SMI_LIMIT
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases and_ok ha (by omega : n2 < SMI_LIMIT) with ⟨hev, hle, hlt⟩
        exact ⟨_, hev, checkSmiVal_nat hlt, .secNum (by omega) (by omega)⟩
      · simp [hc] at h
    · rename_i n1 hi1 hle1 hhi1 b hb; by_cases hc : hi1 < SMI_LIMIT ∧ b < SMI_LIMIT
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases and_ok (by omega : n1 < SMI_LIMIT) hb with ⟨hev, hle, hlt⟩
        exact ⟨_, hev, checkSmiVal_nat hlt, .secNum (by omega) (by omega)⟩
      · simp [hc] at h
    · rename_i n1 hi1 hle1 hhi1 n2 hi2 hle2 hhi2; by_cases hc : hi1 < SMI_LIMIT ∧ hi2 < SMI_LIMIT
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases and_ok (by omega : n1 < SMI_LIMIT) (by omega : n2 < SMI_LIMIT) with ⟨hev, hle, hlt⟩
        exact ⟨_, hev, checkSmiVal_nat hlt, .secNum (by omega) (by omega)⟩
      · simp [hc] at h
    · rename_i z1 z2; by_cases hc : z1 ≥ 0 ∧ z2 ≥ 0
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨_, by simp [evalBinOp, hc.1, hc.2], rfl, .pubBig _⟩
      · simp [hc] at h
  | bitOr =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    · rename_i a ha n2 hi2 hle2 hhi2; by_cases hc : a < 65536 ∧ hi2 < 65536
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases or_ok hc.1 (by omega : n2 < 65536) with ⟨hev, hle⟩
        exact ⟨_, hev, checkSmiVal_nat (by unfold SMI_LIMIT; omega), .secNum hle (by unfold SMI_LIMIT; omega)⟩
      · simp [hc] at h
    · rename_i n1 hi1 hle1 hhi1 b hb; by_cases hc : hi1 < 65536 ∧ b < 65536
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases or_ok (by omega : n1 < 65536) hc.2 with ⟨hev, hle⟩
        exact ⟨_, hev, checkSmiVal_nat (by unfold SMI_LIMIT; omega), .secNum hle (by unfold SMI_LIMIT; omega)⟩
      · simp [hc] at h
    · rename_i n1 hi1 hle1 hhi1 n2 hi2 hle2 hhi2; by_cases hc : hi1 < 65536 ∧ hi2 < 65536
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases or_ok (by omega : n1 < 65536) (by omega : n2 < 65536) with ⟨hev, hle⟩
        exact ⟨_, hev, checkSmiVal_nat (by unfold SMI_LIMIT; omega), .secNum hle (by unfold SMI_LIMIT; omega)⟩
      · simp [hc] at h
  | bitXor =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    · rename_i a ha n2 hi2 hle2 hhi2; by_cases hc : a < 65536 ∧ hi2 < 65536
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases xor_ok hc.1 (by omega : n2 < 65536) with ⟨hev, hle⟩
        exact ⟨_, hev, checkSmiVal_nat (by unfold SMI_LIMIT; omega), .secNum hle (by unfold SMI_LIMIT; omega)⟩
      · simp [hc] at h
    · rename_i n1 hi1 hle1 hhi1 b hb; by_cases hc : hi1 < 65536 ∧ b < 65536
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases xor_ok (by omega : n1 < 65536) hc.2 with ⟨hev, hle⟩
        exact ⟨_, hev, checkSmiVal_nat (by unfold SMI_LIMIT; omega), .secNum hle (by unfold SMI_LIMIT; omega)⟩
      · simp [hc] at h
    · rename_i n1 hi1 hle1 hhi1 n2 hi2 hle2 hhi2; by_cases hc : hi1 < 65536 ∧ hi2 < 65536
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        rcases xor_ok (by omega : n1 < 65536) (by omega : n2 < 65536) with ⟨hev, hle⟩
        exact ⟨_, hev, checkSmiVal_nat (by unfold SMI_LIMIT; omega), .secNum hle (by unfold SMI_LIMIT; omega)⟩
      · simp [hc] at h
  | shl =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    · rename_i n1 hi1 hle1 hhi1 s hs; by_cases hc : hi1 < SMI_LIMIT ∧ s < 32 ∧ hi1 * 2 ^ s < SMI_LIMIT
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        have hsh : n1 <<< s = n1 * 2 ^ s := Nat.shiftLeft_eq n1 s
        have hmul : n1 * 2 ^ s ≤ hi1 * 2 ^ s := Nat.mul_le_mul_right _ hle1
        have hlt : n1 * 2 ^ s < SMI_LIMIT := by omega
        refine ⟨jsNumOfNat (n1 * 2 ^ s), ?_, checkSmiVal_nat hlt, .secNum hmul hc.2.2⟩
        simp only [evalBinOp, jsNumOfNat, jsNumOfInt, asSafeInt_ofNat (smi_lt_maxSafe (by omega : n1 < SMI_LIMIT)),
          asSafeInt_ofNat (smi_lt_maxSafe hs), ecmaShl, ecmaToUint32_ofNat n1 (smi_lt_u32 (by omega)),
          ecmaToUint32_ofNat s (smi_lt_u32 hs), Nat.mod_eq_of_lt hc.2.1,
          Nat.mod_eq_of_lt (smi_lt_u32 hlt), ecmaToInt32_ofNat_lt _ (smi_lt_i32 hlt), bind, Except.bind]
      · simp [hc] at h
    · rename_i z1 z2; by_cases hc : z1 ≥ 0 ∧ z2 ≥ 0
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨_, by simp only [evalBinOp, hc.1, hc.2, and_self, ↓reduceIte], rfl, .pubBig _⟩
      · simp [hc] at h
  | shr =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    rename_i z1 z2; by_cases hc : z1 ≥ 0 ∧ z2 ≥ 0
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨_, by simp only [evalBinOp, hc.1, hc.2, and_self, ↓reduceIte], rfl, .pubBig _⟩
    · simp [hc] at h
  | ushr =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    rename_i n1 hi1 hle1 hhi1 s hs; by_cases hc : hi1 < SMI_LIMIT ∧ s < 32
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
      have hsr : n1 >>> s = n1 / 2 ^ s := Nat.shiftRight_eq_div_pow n1 s
      have hdiv : n1 / 2 ^ s ≤ hi1 / 2 ^ s := Nat.div_le_div_right hle1
      have hlt : hi1 / 2 ^ s < SMI_LIMIT := Nat.lt_of_le_of_lt (Nat.div_le_self hi1 (2 ^ s)) hhi1
      refine ⟨jsNumOfNat (n1 / 2 ^ s), ?_, checkSmiVal_nat (by omega), .secNum hdiv hlt⟩
      simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat (smi_lt_maxSafe (by omega : n1 < SMI_LIMIT)),
        asSafeInt_ofNat (smi_lt_maxSafe hs), ecmaUshr, ecmaToUint32_ofNat n1 (smi_lt_u32 (by omega)),
        ecmaToUint32_ofNat s (smi_lt_u32 hs), Nat.mod_eq_of_lt hc.2, hsr, bind, Except.bind]
    · simp [hc] at h
  | eq =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    · rename_i a ha b hb; by_cases hc : a < SMI_LIMIT ∧ b < SMI_LIMIT
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        refine ⟨.bool (a == b), ?_, rfl, .pubBool _⟩
        simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat (smi_lt_maxSafe ha), asSafeInt_ofNat (smi_lt_maxSafe hb), bind, Except.bind]
        by_cases hab : a = b
        · subst hab; simp
        · simp; exact Eq.trans (beq_eq_false_iff_ne.mpr (fun heq => hab (Int.ofNat.inj heq))) (beq_eq_false_iff_ne.mpr hab).symm
      · simp [hc] at h
    · rename_i n1 hi1 hle1 hhi1 b hb; by_cases hc : hi1 < SMI_LIMIT ∧ b < SMI_LIMIT
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        refine ⟨.bool (n1 == b), ?_, rfl, .secBool _⟩
        simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat (smi_lt_maxSafe (by omega : n1 < SMI_LIMIT)),
          asSafeInt_ofNat (smi_lt_maxSafe hb), bind, Except.bind]
        by_cases hab : n1 = b
        · subst hab; simp
        · simp; exact Eq.trans (beq_eq_false_iff_ne.mpr (fun heq => hab (Int.ofNat.inj heq))) (beq_eq_false_iff_ne.mpr hab).symm
      · simp [hc] at h
  | neq =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    rename_i a ha b hb; by_cases hc : a < SMI_LIMIT ∧ b < SMI_LIMIT
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
      refine ⟨.bool (a != b), ?_, rfl, .pubBool _⟩
      simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat (smi_lt_maxSafe ha), asSafeInt_ofNat (smi_lt_maxSafe hb), bind, Except.bind]
      by_cases hab : a = b
      · subst hab; simp
      · simp [bne]; exact Eq.trans (beq_eq_false_iff_ne.mpr (fun heq => hab (Int.ofNat.inj heq))) (beq_eq_false_iff_ne.mpr hab).symm
    · simp [hc] at h
  | lt =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    rename_i a ha b hb; by_cases hc : a < SMI_LIMIT ∧ b < SMI_LIMIT
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
      refine ⟨.bool (decide (a < b)), ?_, rfl, .pubBool _⟩
      simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat (smi_lt_maxSafe ha), asSafeInt_ofNat (smi_lt_maxSafe hb), bind, Except.bind]
      simp [Int.ofNat_lt]
    · simp [hc] at h
  | gt =>
    cases hm1 <;> cases hm2 <;> simp only [absBinOp] at h <;> try cases h
    rename_i a ha b hb; by_cases hc : a < SMI_LIMIT ∧ b < SMI_LIMIT
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
      refine ⟨.bool (decide (a > b)), ?_, rfl, .pubBool _⟩
      simp only [evalBinOp, jsNumOfNat, asSafeInt_ofNat (smi_lt_maxSafe ha), asSafeInt_ofNat (smi_lt_maxSafe hb), bind, Except.bind]
      simp [Int.ofNat_lt]
    · simp [hc] at h

theorem absBuiltin_sound {fname vs avs av}
    (hm : All2 ValMatches vs avs)
    (h : absBuiltin fname avs = some av) :
    ∃ r v, evalBuiltinCall fname vs = some r ∧ r = .ok v ∧ checkSmiVal v = .ok v ∧ ValMatches v av := by
  unfold absBuiltin at h
  split at h
  · -- BigInt
    rename_i n; cases hm with | cons h1 hnil => cases hnil; cases h1 with | pubNum hlt =>
      simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
      refine ⟨_, .big (Int.ofNat n), rfl, ?_, rfl, .pubBig _⟩
      simp only [asSafeInt_ofNat (smi_lt_maxSafe hlt), bind, Except.bind]
  · -- Number
    rename_i z; cases hm with | cons h1 hnil => cases hnil; cases h1 with | pubBig _ =>
      by_cases hc : 0 ≤ z ∧ z < (SMI_LIMIT : Int)
      · simp only [Int.ofNat_eq_natCast] at h; simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
        have hznat : Int.ofNat z.toNat = z := Int.toNat_of_nonneg hc.1
        have hlt : z.toNat < SMI_LIMIT := by omega
        refine ⟨_, jsNumOfNat z.toNat, rfl, ?_, checkSmiVal_nat hlt, .pubNum hlt⟩
        rw [← hznat]; exact checkSafeInt_ofNat (smi_lt_maxSafe hlt)
      · simp only [Int.ofNat_eq_natCast] at h; simp [hc] at h
  · -- zeroBytes
    rename_i n; cases hm with | cons h1 hnil => cases hnil; cases h1 with | pubNum hlt =>
      simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
      refine ⟨_, .bytes (List.replicate n 0), rfl, ?_, rfl, .secBytes (by simp)⟩
      simp only [asSafeNat_ofNat (smi_lt_maxSafe hlt), bind, Except.bind]
  · -- sliceBytes
    rename_i len s e; cases hm with | cons h1 hr1 => cases hr1 with | cons h2 hr2 => cases hr2 with | cons h3 hnil =>
      cases hnil; cases h1 with | @secBytes bs _ hlen => cases h2 with | pubNum hs => cases h3 with | pubNum he =>
        by_cases hc : s ≤ e ∧ e ≤ len ∧ e < SMI_LIMIT
        · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
          refine ⟨_, .bytes ((bs.drop s).take (e - s)), rfl, ?_, rfl, .secBytes (by simp; omega)⟩
          have hele : e ≤ bs.length := by omega
          simp only [asSafeNat_ofNat (smi_lt_maxSafe hs), asSafeNat_ofNat (smi_lt_maxSafe he),
            bind, Except.bind, hc.1, hele, and_self, ↓reduceIte]
        · simp [hc] at h
  · -- concat
    rename_i lens; cases hm with | cons h1 hnil => cases hnil; cases h1 with | @secBytesArr xs _ hlen hall =>
      cases h
      have hmap : ∃ bss : List (List (BitVec 8)), xs = bss.map JSVal.bytes ∧ bss.map List.length = lens := by
        induction xs generalizing lens with
        | nil => cases lens with | nil => exact ⟨[], rfl, rfl⟩ | cons _ _ => simp at hlen
        | cons x rest ih =>
          cases lens with
          | nil => simp at hlen
          | cons l lrest =>
            have ⟨bs0, hx0, hl0⟩ := hall 0 (by simp) (by simp)
            simp only [List.getElem_cons_zero] at hx0 hl0
            have ⟨bss, hr1, hr2⟩ := ih lrest (by simp at hlen; exact hlen) (fun i h1 h2 => by exact hall (i + 1) (by simp; omega) (by simp; omega))
            exact ⟨bs0 :: bss, by simp [hx0, hr1], by simp [hl0, hr2]⟩
      rcases hmap with ⟨bss, hxs, hls⟩
      subst hxs
      have hmapM : ∀ l : List (List (BitVec 8)), (l.map JSVal.bytes).mapM (m := JSM) (fun v => match v with | .bytes bs => Except.ok bs | _ => Except.error (JSError.typeError "concat expects bytes")) = Except.ok l := by
        intro l; induction l with | nil => rfl | cons b rest ih => simp only [List.map_cons, List.mapM_cons, ih, bind, Except.bind, pure, Except.pure]
      have hflat : bss.flatten.length = (bss.map List.length).foldl (· + ·) 0 := by
        have hgo : ∀ (acc : Nat) (l : List (List (BitVec 8))),
            acc + l.flatten.length = (l.map List.length).foldl (· + ·) acc := by
          intro acc l; induction l generalizing acc with
          | nil => simp
          | cons b rest ih => simp only [List.flatten_cons, List.length_append, List.map_cons, List.foldl_cons]; rw [← ih (acc + b.length)]; omega
        simpa using hgo 0 bss
      refine ⟨_, .bytes bss.flatten, rfl, ?_, rfl, .secBytes (by rw [← hls]; exact hflat)⟩
      exact Eq.trans (congrArg (fun (r : JSM (List (List (BitVec 8)))) => r >>= fun bsList => Except.ok (JSVal.bytes bsList.flatten)) (hmapM bss)) rfl
  · -- bytesFromNumbers
    rename_i len hi; cases hm with | cons h1 hnil => cases hnil; cases h1 with | @secArr xs _ _ hlen hlt hall =>
      by_cases h256 : hi < 256
      · simp only [h256, ↓reduceIte, Option.some.injEq] at h; subst h
        have hmap : ∃ ns : List Nat, xs = ns.map jsNumOfNat ∧ ns.length = len ∧ ∀ n ∈ ns, n < 256 := by
          induction xs generalizing len with
          | nil => exact ⟨[], rfl, by omega, fun _ h => by cases h⟩
          | cons x rest ih =>
            have ⟨n0, hx0, hle0⟩ := hall x (by simp)
            have ⟨ns, hrest, hlenr, hallr⟩ := ih (len - 1) (by simp at hlen; omega) (fun v hv => hall v (by simp [hv]))
            exact ⟨n0 :: ns, by simp [hx0, hrest], by simp at hlen ⊢; omega, fun m hm => by simp at hm; rcases hm with rfl | hm; omega; exact hallr m hm⟩
        rcases hmap with ⟨ns, hxs, hnslen, hns256⟩
        subst hxs
        have hmapM : ∀ l : List Nat, (∀ n ∈ l, n < 256) → (l.map jsNumOfNat).mapM (m := JSM) (fun v => match v with
            | JSVal.num f => do let n ← asSafeNat f; if n < 256 then Except.ok (BitVec.ofNat 8 n) else Except.error (JSError.rangeError "byte out of range")
            | _ => Except.error (JSError.typeError "bytesFromNumbers expects numbers")) = Except.ok (l.map (BitVec.ofNat 8)) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons n rest ih =>
            intro hl
            have hn256 : n < 256 := hl n (by simp)
            have hnsafe : n ≤ MAX_SAFE := by unfold MAX_SAFE; omega
            simp only [List.map_cons, List.mapM_cons]
            rw [ih (fun m hm => hl m (by simp [hm]))]
            simp only [jsNumOfNat, asSafeNat_ofNat hnsafe, hn256, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        refine ⟨_, .bytes (ns.map (BitVec.ofNat 8)), rfl, ?_, rfl, .secBytes (by simp [hnslen])⟩
        exact Eq.trans (congrArg (fun (r : JSM (List (BitVec 8))) => r >>= fun bs => Except.ok (JSVal.bytes bs)) (hmapM ns hns256)) rfl
      · simp [h256] at h
  · cases h

private theorem absExec_sound_all (prog : Program) (globals : Env) (aglobals : AbsEnv)
    (hglob : EnvMatches globals aglobals) :
    ∀ fuel,
      (∀ env aenv e av t, EnvMatches env aenv → absEvalExpr prog aglobals fuel aenv e = some (av, t) →
        ∃ v, evalExprCT prog globals fuel env e = .ok (v, t) ∧ ValMatches v av) ∧
      (∀ env aenv es avs t, EnvMatches env aenv → absEvalList prog aglobals fuel aenv es = some (avs, t) →
        ∃ vs, evalExprListCT prog globals fuel env es = .ok (vs, t) ∧ All2 ValMatches vs avs) ∧
      (∀ env aenv fs afs t, EnvMatches env aenv → absEvalFields prog aglobals fuel aenv fs = some (afs, t) →
        ∃ fvs, evalFieldsCT prog globals fuel env fs = .ok (fvs, t) ∧ FieldsMatch fvs afs) ∧
      (∀ env aenv s ar t, EnvMatches env aenv → absExecStmt prog aglobals fuel aenv s = some (ar, t) →
        ∃ r, execStmtCT prog globals fuel env s = .ok (r, t) ∧ StmtResMatches r ar) ∧
      (∀ env aenv var i rem body ar t, EnvMatches env aenv → absExecForRange prog aglobals fuel aenv var i rem body = some (ar, t) →
        ∃ r, execForRangeCT prog globals fuel env var i rem body = .ok (r, t) ∧ StmtResMatches r ar) ∧
      (∀ env aenv ss ar t, EnvMatches env aenv → absExecStmts prog aglobals fuel aenv ss = some (ar, t) →
        ∃ r, execStmtsCT prog globals fuel env ss = .ok (r, t) ∧ StmtResMatches r ar) := by
  intro fuel
  induction fuel with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> cases ‹_ = some _›
  | succ f ih =>
    rcases ih with ⟨he, hl, hf, hs, hfr, hss⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro env aenv e av t hm h
      cases e with
      | num n =>
        simp only [absEvalExpr] at h; split at h <;> cases h; rename_i hlt
        exact ⟨jsNumOfNat n, by simp [evalExprCT, checkSmiVal_nat hlt, bind, Except.bind], .pubNum hlt⟩
      | big z => cases h; exact ⟨.big z, rfl, .pubBig z⟩
      | bool b => cases h; exact ⟨.bool b, rfl, .pubBool b⟩
      | str _ | null | unop _ _ => cases h
      | var name =>
        simp only [absEvalExpr] at h
        cases h1 : absLookup aenv name with
        | some av0 =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          rcases hm.2 name av0 h1 with ⟨v, hlk, hvm⟩
          exact ⟨v, by simp [evalExprCT, hlk, valMatches_checkSmi hvm, bind, Except.bind], hvm⟩
        | none =>
          simp only [h1] at h
          cases h2 : absLookup aglobals name with
          | none => simp [h2] at h
          | some av0 =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            rcases hglob.2 name av0 h2 with ⟨v, hlk, hvm⟩
            exact ⟨v, by simp [evalExprCT, hm.1 name h1, hlk, valMatches_checkSmi hvm, bind, Except.bind], hvm⟩
      | binop op e1 e2 =>
        simp only [absEvalExpr, bind, Option.bind] at h
        cases h1 : absEvalExpr prog aglobals f aenv e1 with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨av1, t1⟩; simp only [h1] at h
          cases h2 : absEvalExpr prog aglobals f aenv e2 with
          | none => simp [h2] at h
          | some p2 =>
            rcases p2 with ⟨av2, t2⟩; simp only [h2] at h
            cases h3 : absBinOp op av1 av2 with
            | none => simp [h3] at h
            | some av3 =>
              simp only [h3, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              rcases he env aenv e1 av1 t1 hm h1 with ⟨v1, hv1, hm1⟩
              rcases he env aenv e2 av2 t2 hm h2 with ⟨v2, hv2, hm2⟩
              rcases absBinOp_sound hm1 hm2 h3 with ⟨v, hev, hcs, hvm⟩
              exact ⟨v, by simp [evalExprCT, hv1, hv2, hev, hcs, bind, Except.bind], hvm⟩
      | cond ec et ee =>
        simp only [absEvalExpr, bind, Option.bind] at h
        cases hc : absEvalExpr prog aglobals f aenv ec with
        | none => simp [hc] at h
        | some pc =>
          rcases pc with ⟨avc, tc⟩; simp only [hc] at h
          cases avc with
          | pubBool b =>
            rcases he env aenv ec (.pubBool b) tc hm hc with ⟨vc, hvc, hmc⟩
            cases hmc
            cases b
            · cases h2 : absEvalExpr prog aglobals f aenv ee with
              | none => simp [h2] at h
              | some pe =>
                rcases pe with ⟨ave, te⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                rcases he env aenv ee ave te hm h2 with ⟨ve, hve, hme⟩
                exact ⟨ve, by simp [evalExprCT, hvc, hve, bind, Except.bind], hme⟩
            · cases h2 : absEvalExpr prog aglobals f aenv et with
              | none => simp [h2] at h
              | some pt =>
                rcases pt with ⟨avt, tt⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                rcases he env aenv et avt tt hm h2 with ⟨vt, hvt, hmt⟩
                exact ⟨vt, by simp [evalExprCT, hvc, hvt, bind, Except.bind], hmt⟩
          | _ => cases h
      | prop objE field =>
        simp only [absEvalExpr, bind, Option.bind] at h
        cases ho : absEvalExpr prog aglobals f aenv objE with
        | none => simp [ho] at h
        | some po =>
          rcases po with ⟨avo, to_⟩; simp only [ho] at h
          rcases he env aenv objE avo to_ hm ho with ⟨vo, hvo, hmo⟩
          cases avo with
          | secBytes len =>
            cases hmo with | secBytes hlen =>
            by_cases hfl : field = "length"
            · subst hfl; simp only at h; split at h <;> cases h; rename_i hlt
              exact ⟨jsNumOfNat len, by simp [evalExprCT, hvo, hlen, hlt, bind, Except.bind], .pubNum hlt⟩
            · split at h <;> first | cases h | (exfalso; simp_all)
          | secArr len hi =>
            cases hmo with | secArr hlen hhi hall =>
            by_cases hfl : field = "length"
            · subst hfl; simp only at h; split at h <;> cases h; rename_i hlt
              exact ⟨jsNumOfNat len, by simp [evalExprCT, hvo, hlen, hlt, bind, Except.bind], .pubNum hlt⟩
            · split at h <;> first | cases h | (exfalso; simp_all)
          | pubArr ns =>
            cases hmo with | pubArr hall =>
            by_cases hfl : field = "length"
            · subst hfl; simp only at h; split at h <;> cases h; rename_i hlt
              exact ⟨jsNumOfNat ns.length, by simp [evalExprCT, hvo, hlt, bind, Except.bind], .pubNum hlt⟩
            · split at h <;> first | cases h | (exfalso; simp_all)
          | obj afs =>
            cases hmo with | obj hfa =>
            cases hg : absObjGet afs field with
            | none => simp [hg] at h
            | some avf =>
              simp only [hg, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              rcases objGet_matches hfa hg with ⟨vf, hget, hmf⟩
              exact ⟨vf, by simp [evalExprCT, hvo, hget, valMatches_checkSmi hmf, bind, Except.bind], hmf⟩
          | _ => cases h
      | index arrE idxE =>
        simp only [absEvalExpr, bind, Option.bind] at h
        cases ha : absEvalExpr prog aglobals f aenv arrE with
        | none => simp [ha] at h
        | some pa =>
          rcases pa with ⟨ava, ta⟩; simp only [ha] at h
          cases hi : absEvalExpr prog aglobals f aenv idxE with
          | none => simp [hi] at h
          | some pi =>
            rcases pi with ⟨avi, ti⟩; simp only [hi] at h
            rcases he env aenv arrE ava ta hm ha with ⟨va, hva, hma⟩
            rcases he env aenv idxE avi ti hm hi with ⟨vi, hvi, hmi⟩
            cases avi with
            | pubNum idx =>
              cases hmi with | pubNum hidx_lt =>
              cases ava with
              | secBytes len =>
                cases hma with | @secBytes bs _ hlen =>
                by_cases hc : idx < len ∧ idx < SMI_LIMIT
                · simp only [hc, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                  have hlt : idx < bs.length := by omega
                  have hb : (bs[idx]'hlt).toNat < SMI_LIMIT := by have := (bs[idx]'hlt).isLt; unfold SMI_LIMIT; omega
                  have hle255 : (bs[idx]'hlt).toNat ≤ 255 := by have := (bs[idx]'hlt).isLt; omega
                  refine ⟨jsNumOfNat (bs[idx]'hlt).toNat, ?_, .secNum hle255 (by unfold SMI_LIMIT; omega)⟩
                  simp only [evalExprCT, hva, hvi, jsNumOfNat, asSafeNat_ofNat (smi_lt_maxSafe hidx_lt), hlt, ↓reduceDIte, bind, Except.bind]
                  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat (bs[idx]'hlt).toNat))) = .ok _ from checkSmiVal_nat hb]; rfl
                · simp [hc] at h
              | secArr len hi =>
                cases hma with | @secArr xs _ _ hlen hhi hall =>
                by_cases hc : idx < len ∧ idx < SMI_LIMIT ∧ hi < SMI_LIMIT
                · simp only [hc, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                  have hlt : idx < xs.length := by omega
                  rcases hall (xs[idx]'hlt) (List.getElem_mem hlt) with ⟨n, hn, hle⟩
                  refine ⟨jsNumOfNat n, ?_, .secNum hle hhi⟩
                  simp only [evalExprCT, hva, hvi, jsNumOfNat, asSafeNat_ofNat (smi_lt_maxSafe hidx_lt), hlt, ↓reduceDIte, hn, bind, Except.bind]
                  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat n))) = .ok _ from checkSmiVal_nat (by omega)]; rfl
                · simp [hc] at h
              | pubArr ns =>
                cases hma with | pubArr hall =>
                by_cases hlt : idx < ns.length
                · simp only [hlt, ↓reduceDIte] at h
                  by_cases hc : idx < SMI_LIMIT ∧ ns[idx] < SMI_LIMIT
                  · simp only [hc, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                    have hltm : idx < (ns.map jsNumOfNat).length := by simp [hlt]
                    refine ⟨jsNumOfNat (ns[idx]'hlt), ?_, .pubNum hc.2⟩
                    simp only [evalExprCT, hva, hvi, jsNumOfNat, asSafeNat_ofNat (smi_lt_maxSafe hidx_lt), hltm, ↓reduceDIte, List.getElem_map, bind, Except.bind]
                    rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat (ns[idx]'hlt)))) = .ok _ from checkSmiVal_nat hc.2]; rfl
                  · simp [hc] at h
                · simp [hlt] at h
              | _ => cases h
            | _ => cases h
      | arr es =>
        simp only [absEvalExpr, bind, Option.bind] at h
        cases h1 : absEvalList prog aglobals f aenv es with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨avs, ts⟩; simp only [h1] at h
          rcases hl env aenv es avs ts hm h1 with ⟨vs, hvs, hmvs⟩
          cases avs with
          | nil => cases h; cases hmvs; exact ⟨.arr [], by simp [evalExprCT, hvs, bind, Except.bind], .secArr rfl (by unfold SMI_LIMIT; omega) (fun _ h => by cases h)⟩
          | cons a as =>
            simp only at h
            by_cases hb : (a :: as).all (fun v => match v with | .secBytes _ => true | _ => false) = true
            · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              have hmatch : ValMatches (.arr vs) (.secBytesArr ((a :: as).map (fun v => match v with | .secBytes l => l | _ => 0))) := by
                refine .secBytesArr (by simp [hmvs.length_eq]) ?_
                have hgo : ∀ {vs avs}, All2 ValMatches vs avs → avs.all (fun v => match v with | .secBytes _ => true | _ => false) = true →
                    ∀ i (h1 : i < vs.length) (h2 : i < avs.length), ∃ bs, vs[i]'h1 = .bytes bs ∧ bs.length = (match avs[i]'h2 with | .secBytes l => l | _ => 0) := by
                  intro vs avs ha2 hall; induction ha2 with
                  | nil => intro i h1 _; simp at h1
                  | cons hhd htl ih =>
                    simp only [List.all_cons, Bool.and_eq_true] at hall
                    intro i h1 h2; cases i with
                    | zero => cases hhd <;> simp at hall; exact ⟨_, rfl, ‹_›⟩
                    | succ i => simpa using ih hall.2 i (by simp at h1; omega) (by simp at h2; omega)
                intro i h1 h2; rw [List.getElem_map]; exact hgo hmvs hb i h1 (by simp at h2; exact h2)
              exact ⟨.arr vs, by simp [evalExprCT, hvs, bind, Except.bind], hmatch⟩
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hn : (a :: as).all absIsSmiNum = true
              · simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                rcases absFoldMax_props 0 (a :: as) (by unfold SMI_LIMIT; omega) hn with ⟨hmaxLt, hmaxGe⟩
                have hmem : ∀ v ∈ vs, ∃ n : Nat, v = jsNumOfNat n ∧ n ≤ (a :: as).foldl (fun acc v => max acc (absNumBound v)) 0 := by
                  have hgo : ∀ {vs avs}, All2 ValMatches vs avs →
                      (∀ av ∈ avs, absNumBound av ≤ (a :: as).foldl (fun acc v => max acc (absNumBound v)) 0) →
                      avs.all absIsSmiNum = true →
                      ∀ v ∈ vs, ∃ n : Nat, v = jsNumOfNat n ∧ n ≤ (a :: as).foldl (fun acc v => max acc (absNumBound v)) 0 := by
                    intro vs avs ha2 hge hall; induction ha2 with
                    | nil => intro v hv; cases hv
                    | @cons a0 b0 as0 bs0 hhd htl ih =>
                      simp only [List.all_cons, Bool.and_eq_true] at hall
                      intro v hv; simp only [List.mem_cons] at hv; rcases hv with rfl | hv
                      · have hge0 := hge b0 (by simp)
                        cases hhd with
                        | @pubNum n _ => exact ⟨n, rfl, hge0⟩
                        | @secNum n hi hle _ => exact ⟨n, rfl, Nat.le_trans hle hge0⟩
                        | _ => simp [absIsSmiNum] at hall
                      · exact ih (fun x hx => hge x (by simp [hx])) hall.2 v hv
                  exact hgo hmvs hmaxGe hn
                exact ⟨.arr vs, by simp [evalExprCT, hvs, bind, Except.bind], .secArr hmvs.length_eq hmaxLt hmem⟩
              · simp [hn] at h
      | obj fs =>
        simp only [absEvalExpr, bind, Option.bind] at h
        cases h1 : absEvalFields prog aglobals f aenv fs with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨afs, ts⟩; simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          rcases hf env aenv fs afs ts hm h1 with ⟨fvs, hfvs, hmfvs⟩
          exact ⟨.obj fvs, by simp [evalExprCT, hfvs, bind, Except.bind], .obj hmfvs⟩
      | call fname argEs =>
        simp only [absEvalExpr, bind, Option.bind] at h
        cases h1 : absEvalList prog aglobals f aenv argEs with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨avs, tArgs⟩; simp only [h1] at h
          rcases hl env aenv argEs avs tArgs hm h1 with ⟨vs, hvs, hmvs⟩
          cases hbi : absBuiltin fname avs with
          | some av0 =>
            simp only [hbi, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            rcases absBuiltin_sound hmvs hbi with ⟨r, v, hebi, hr, hcs, hmv⟩
            exact ⟨v, by simp [evalExprCT, hvs, hebi, hr, hcs, bind, Except.bind], hmv⟩
          | none =>
            simp only [hbi] at h
            by_cases hbn : isBuiltinName fname = true
            · simp [hbn] at h
            · simp only [hbn, Bool.false_eq_true, ↓reduceIte] at h
              cases hfn : lookupFn prog.fns fname with
              | none => simp [hfn] at h
              | some fn =>
                simp only [hfn] at h
                by_cases har : (fn.params.length != avs.length) = true
                · simp [har] at h
                · simp only [har, Bool.false_eq_true, ↓reduceIte] at h
                  cases hb : absExecStmts prog aglobals f ((fn.params.zip avs).reverse) fn.body with
                  | none => simp [hb] at h
                  | some pb =>
                    rcases pb with ⟨rb, tb⟩; simp only [hb] at h
                    cases rb with
                    | cont _ => cases h
                    | returned av0 =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                      have hebi : evalBuiltinCall fname vs = none :=
                        evalBuiltinCall_none_of_not_builtin (Bool.eq_false_iff.mpr hbn)
                      rcases hss _ _ fn.body (.returned av0) tb (envMatches_zip_rev hmvs) hb with ⟨r, hr, hmr⟩
                      cases hmr with | returned hmv =>
                      have har_vs : (fn.params.length != vs.length) = false := by rw [hmvs.length_eq]; exact Bool.eq_false_iff.mpr har
                      exact ⟨_, by simp [evalExprCT, hvs, hebi, hfn, har_vs, hr, valMatches_checkSmi hmv, bind, Except.bind], hmv⟩
      | mcall recv m args =>
        cases recv with
        | var rname =>
          by_cases hr : rname = "Math" ∧ m = "floor"
          · rcases hr with ⟨rfl, rfl⟩
            cases args with
            | nil => cases h
            | cons a rest =>
              cases rest with
              | cons _ _ => simp only [absEvalExpr] at h; cases h
              | nil =>
                cases a with
                | binop op e1 e2 =>
                  cases op with
                  | div =>
                    simp only [absEvalExpr, bind, Option.bind] at h
                    cases h1 : absEvalExpr prog aglobals f aenv e1 with
                    | none => simp [h1] at h
                    | some p1 =>
                      rcases p1 with ⟨av1, t1⟩; simp only [h1] at h
                      cases h2 : absEvalExpr prog aglobals f aenv e2 with
                      | none => simp [h2] at h
                      | some p2 =>
                        rcases p2 with ⟨av2, t2⟩; simp only [h2] at h
                        cases av1 with
                        | pubNum a =>
                          cases av2 with
                          | pubNum b =>
                            by_cases hc : b > 0 ∧ a < SMI_LIMIT ∧ b < SMI_LIMIT
                            · simp only [hc, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                              rcases he env aenv e1 (.pubNum a) t1 hm h1 with ⟨v1, hv1, hm1⟩
                              rcases he env aenv e2 (.pubNum b) t2 hm h2 with ⟨v2, hv2, hm2⟩
                              cases hm1; cases hm2
                              have hqlt : a / b < SMI_LIMIT := Nat.lt_of_le_of_lt (Nat.div_le_self a b) hc.2.1
                              have hfl := Float64.floor_divNat_exact a b (smi_lt_maxSafe hc.2.1) hc.1 (smi_lt_maxSafe hc.2.2)
                              refine ⟨jsNumOfNat (a / b), ?_, .pubNum hqlt⟩
                              simp only [evalExprCT, hv1, hv2, jsNumOfNat, asSafeNat_ofNat (smi_lt_maxSafe hc.2.1),
                                asSafeNat_ofNat (smi_lt_maxSafe hc.2.2), hc.1, ↓reduceIte, hfl,
                                checkSafeInt_ofNat (smi_lt_maxSafe hqlt), bind, Except.bind]
                              rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat (a / b)))) = .ok _ from checkSmiVal_nat hqlt]; rfl
                            · simp [hc] at h
                          | _ => cases h
                        | _ => cases h
                  | _ => simp only [absEvalExpr] at h; cases h
                | _ => cases h
          · simp only [absEvalExpr] at h; split at h <;> first | cases h | (exfalso; apply hr; constructor <;> simp_all)
        | _ => cases h
    · intro env aenv es avs t hm h
      cases es with
      | nil => cases h; exact ⟨[], rfl, .nil⟩
      | cons e rest =>
        simp only [absEvalList, bind, Option.bind] at h
        cases h1 : absEvalExpr prog aglobals f aenv e with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨v1, t1⟩; simp only [h1] at h
          cases h2 : absEvalList prog aglobals f aenv rest with
          | none => simp [h2] at h
          | some p2 =>
            rcases p2 with ⟨vs2, t2⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            rcases he env aenv e v1 t1 hm h1 with ⟨cv1, hcv1, hmv1⟩
            rcases hl env aenv rest vs2 t2 hm h2 with ⟨cvs2, hcvs2, hmvs2⟩
            exact ⟨cv1 :: cvs2, by simp [evalExprListCT, hcv1, hcvs2, bind, Except.bind], .cons hmv1 hmvs2⟩
    · intro env aenv fs afs t hm h
      cases fs with
      | nil => cases h; exact ⟨[], rfl, .nil⟩
      | cons kf rest =>
        rcases kf with ⟨k, e⟩
        simp only [absEvalFields, bind, Option.bind] at h
        cases h1 : absEvalExpr prog aglobals f aenv e with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨v1, t1⟩; simp only [h1] at h
          cases h2 : absEvalFields prog aglobals f aenv rest with
          | none => simp [h2] at h
          | some p2 =>
            rcases p2 with ⟨fs2, t2⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            rcases he env aenv e v1 t1 hm h1 with ⟨cv1, hcv1, hmv1⟩
            rcases hf env aenv rest fs2 t2 hm h2 with ⟨cfs2, hcfs2, hmf2⟩
            exact ⟨(k, cv1) :: cfs2, by simp [evalFieldsCT, hcv1, hcfs2, bind, Except.bind], .cons hmv1 hmf2⟩
    · intro env aenv s ar t hm h
      cases s with
      | decl x e =>
        simp only [absExecStmt, bind, Option.bind] at h
        cases h1 : absEvalExpr prog aglobals f aenv e with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨av1, t1⟩; simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          rcases he env aenv e av1 t1 hm h1 with ⟨v1, hv1, hmv1⟩
          exact ⟨.cont (envDecl env x v1), by simp [execStmtCT, hv1, bind, Except.bind], .cont (envMatches_decl hm hmv1)⟩
      | assign x e =>
        simp only [absExecStmt, bind, Option.bind] at h
        cases h1 : absEvalExpr prog aglobals f aenv e with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨av1, t1⟩; simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          rcases he env aenv e av1 t1 hm h1 with ⟨v1, hv1, hmv1⟩
          exact ⟨.cont (envSet env x v1), by simp [execStmtCT, hv1, bind, Except.bind], .cont (envMatches_set hm hmv1)⟩
      | push x e =>
        simp only [absExecStmt, bind, Option.bind] at h
        cases h1 : absEvalExpr prog aglobals f aenv e with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨av1, t1⟩; simp only [h1] at h
          rcases he env aenv e av1 t1 hm h1 with ⟨v1, hv1, hmv1⟩
          cases hlk : absLookup aenv x with
          | none => simp [hlk] at h
          | some ax =>
            simp only [hlk] at h
            rcases hm.2 x ax hlk with ⟨vx, hvlk, hmx⟩
            cases ax <;> cases av1 <;> try cases h
            · rename_i len hi n
              by_cases hc : hi < SMI_LIMIT ∧ n < SMI_LIMIT
              · simp only [hc, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                cases hmx with | @secArr xs _ _ hlen hhi hall => cases hmv1 with | pubNum hlt =>
                refine ⟨.cont (envSet env x (.arr (xs ++ [jsNumOfNat n]))), by simp [execStmtCT, hv1, hvlk, bind, Except.bind], .cont (envMatches_set hm ?_)⟩
                refine .secArr (by simp [hlen]) (by omega) (fun v hv => ?_)
                simp only [List.mem_append, List.mem_singleton] at hv; rcases hv with hv | rfl
                · rcases hall v hv with ⟨m, rfl, hle⟩; exact ⟨m, rfl, by omega⟩
                · exact ⟨n, rfl, by omega⟩
              · simp [hc] at h
            · rename_i len hi h2
              by_cases hc : hi < SMI_LIMIT ∧ h2 < SMI_LIMIT
              · simp only [hc, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                cases hmx with | @secArr xs _ _ hlen hhi hall => cases hmv1 with | @secNum m _ hle hlt =>
                refine ⟨.cont (envSet env x (.arr (xs ++ [jsNumOfNat m]))), by simp [execStmtCT, hv1, hvlk, bind, Except.bind], .cont (envMatches_set hm ?_)⟩
                refine .secArr (by simp [hlen]) (by omega) (fun v hv => ?_)
                simp only [List.mem_append, List.mem_singleton] at hv; rcases hv with hv | rfl
                · rcases hall v hv with ⟨k, rfl, hle0⟩; exact ⟨k, rfl, by omega⟩
                · exact ⟨m, rfl, by omega⟩
              · simp [hc] at h
            · rename_i len hi blen
              cases len with
              | succ _ => cases h
              | zero =>
                cases h; cases hmx with | @secArr xs _ _ hlen _ _ => cases hmv1 with | @secBytes bs _ hbl =>
                have hxs : xs = ([] : List JSVal) := List.eq_nil_of_length_eq_zero hlen
                refine ⟨.cont (envSet env x (.arr (xs ++ [.bytes bs]))), by simp [execStmtCT, hv1, hvlk, bind, Except.bind], .cont (envMatches_set hm ?_)⟩
                rw [hxs]; exact .secBytesArr (by simp) (fun i h1 h2 => ⟨bs, by simp, by simp [hbl]⟩)
            · cases hmx with | @secBytesArr xs lens hlen hall => cases hmv1 with | @secBytes bs blen hbl =>
              refine ⟨.cont (envSet env x (.arr (xs ++ [.bytes bs]))), by simp [execStmtCT, hv1, hvlk, bind, Except.bind], .cont (envMatches_set hm ?_)⟩
              refine .secBytesArr (by simp [hlen]) (fun i h1 h2 => ?_)
              by_cases hlt : i < xs.length
              · rcases hall i hlt (by omega) with ⟨bs0, hbs0, hbl0⟩
                exact ⟨bs0, by rw [List.getElem_append_left hlt]; exact hbs0, by rw [List.getElem_append_left (by omega)]; exact hbl0⟩
              · have heq : i = xs.length := by simp at h1; omega
                subst heq; exact ⟨bs, by simp, by simp [hlen, hbl]⟩
      | ret e =>
        simp only [absExecStmt, bind, Option.bind] at h
        cases h1 : absEvalExpr prog aglobals f aenv e with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨av1, t1⟩; simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          rcases he env aenv e av1 t1 hm h1 with ⟨v1, hv1, hmv1⟩
          exact ⟨.returned v1, by simp [execStmtCT, hv1, bind, Except.bind], .returned hmv1⟩
      | ifStmt c tb eb =>
        simp only [absExecStmt, bind, Option.bind] at h
        cases h1 : absEvalExpr prog aglobals f aenv c with
        | none => simp [h1] at h
        | some pc =>
          rcases pc with ⟨avc, tc⟩; simp only [h1] at h
          cases avc with
          | pubBool b =>
            rcases he env aenv c (.pubBool b) tc hm h1 with ⟨vc, hvc, hmc⟩; cases hmc
            cases b
            · cases h2 : absExecStmts prog aglobals f aenv eb with
              | none => simp [h2] at h
              | some p2 =>
                rcases p2 with ⟨ar2, tr2⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                rcases hss env aenv eb ar2 tr2 hm h2 with ⟨r2, hr2, hmr2⟩
                exact ⟨r2, by simp [execStmtCT, hvc, hr2, bind, Except.bind], hmr2⟩
            · cases h2 : absExecStmts prog aglobals f aenv tb with
              | none => simp [h2] at h
              | some p2 =>
                rcases p2 with ⟨ar2, tr2⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                rcases hss env aenv tb ar2 tr2 hm h2 with ⟨r2, hr2, hmr2⟩
                exact ⟨r2, by simp [execStmtCT, hvc, hr2, bind, Except.bind], hmr2⟩
          | _ => cases h
      | forRange var ce body =>
        simp only [absExecStmt, bind, Option.bind] at h
        cases h1 : absEvalExpr prog aglobals f aenv ce with
        | none => simp [h1] at h
        | some pc =>
          rcases pc with ⟨avc, tc⟩; simp only [h1] at h
          cases avc with
          | pubNum n =>
            by_cases hnlt : n < SMI_LIMIT
            · simp only [hnlt, ↓reduceIte] at h
              cases h2 : absExecForRange prog aglobals f (absDecl aenv var (.pubNum 0)) var 0 n body with
              | none => simp [h2] at h
              | some p2 =>
                rcases p2 with ⟨ar2, tr2⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                rcases he env aenv ce (.pubNum n) tc hm h1 with ⟨vc, hvc, hmc⟩; cases hmc
                rcases hfr (envDecl env var (jsNumOfNat 0)) (absDecl aenv var (.pubNum 0)) var 0 n body ar2 tr2 (envMatches_decl hm (.pubNum (by unfold SMI_LIMIT; omega))) h2 with ⟨r2, hr2, hmr2⟩
                refine ⟨r2, ?_, hmr2⟩
                simp only [execStmtCT, hvc, bind, Except.bind]
                have hsn : (match jsNumOfNat n with | .num fn => asSafeNat fn | _ => .error (.typeError "forRange expects number")) = .ok n := asSafeNat_ofNat (smi_lt_maxSafe hnlt)
                change (match jsNumOfNat n with | .num fn => (do let count ← asSafeNat fn; let (r, t) ← execForRangeCT prog globals f (envDecl env var (jsNumOfNat 0)) var 0 count body; .ok (r, tc ++ t)) | _ => .error (.typeError "forRange expects number")) = _
                dsimp only [jsNumOfNat] at hsn hr2 ⊢
                rw [asSafeNat_ofNat (smi_lt_maxSafe hnlt)]
                simp only [bind, Except.bind, hr2]
            · simp [hnlt] at h
          | _ => cases h
      | whileStmt _ _ => cases h
    · intro env aenv var i rem body ar t hm h
      cases rem with
      | zero => cases h; exact ⟨.cont env, rfl, .cont hm⟩
      | succ rem1 =>
        simp only [absExecForRange, bind, Option.bind] at h
        by_cases hilt : i < SMI_LIMIT
        · simp only [hilt, ↓reduceIte] at h
          cases h1 : absExecStmts prog aglobals f (absSet aenv var (.pubNum i)) body with
          | none => simp [h1] at h
          | some p1 =>
            rcases p1 with ⟨r1, tb⟩; simp only [h1] at h
            rcases hss (envSet env var (jsNumOfNat i)) (absSet aenv var (.pubNum i)) body r1 tb (envMatches_set hm (.pubNum hilt)) h1 with ⟨cr1, hcr1, hmr1⟩
            cases r1 with
            | returned av =>
              cases hmr1 with | returned hmv =>
              cases h
              exact ⟨.returned _, by simp [execForRangeCT, hcr1], .returned hmv⟩
            | cont aenv1 =>
              cases hmr1 with | cont hm1 =>
              cases h2 : absExecForRange prog aglobals f aenv1 var (i + 1) rem1 body with
              | none => simp [h2] at h
              | some p2 =>
                rcases p2 with ⟨ar2, tr2⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                rcases hfr _ aenv1 var (i + 1) rem1 body ar2 tr2 hm1 h2 with ⟨cr2, hcr2, hmr2⟩
                exact ⟨cr2, by simp [execForRangeCT, hcr1, hcr2, bind, Except.bind], hmr2⟩
        · simp [hilt] at h
    · intro env aenv ss ar t hm h
      cases ss with
      | nil => cases h; exact ⟨.cont env, rfl, .cont hm⟩
      | cons s rest =>
        simp only [absExecStmts, bind, Option.bind] at h
        cases h1 : absExecStmt prog aglobals f aenv s with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨r1, t1⟩; simp only [h1] at h
          rcases hs env aenv s r1 t1 hm h1 with ⟨cr1, hcr1, hmr1⟩
          cases r1 with
          | returned av =>
            cases hmr1 with | returned hmv =>
            cases h
            exact ⟨.returned _, by simp [execStmtsCT, hcr1], .returned hmv⟩
          | cont aenv1 =>
            cases hmr1 with | cont hm1 =>
            cases h2 : absExecStmts prog aglobals f aenv1 rest with
            | none => simp [h2] at h
            | some p2 =>
              rcases p2 with ⟨ar2, t2⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              rcases hss _ aenv1 rest ar2 t2 hm1 h2 with ⟨cr2, hcr2, hmr2⟩
              exact ⟨cr2, by simp [execStmtsCT, hcr1, hcr2, bind, Except.bind], hmr2⟩



/-! ## Compositional Smi-Safe Constant-Time Hoare Rules (Symbolic Loops & Function Composition) -/

def ExecForCT (prog : Program) (globals : Env) (env : Env) (var : String) (i rem : Nat) (body : List Stmt)
    (r : StmtRes) (t : List LeakEvent) : Prop :=
  ∃ f, execForRangeCT prog globals f env var i rem body = .ok (r, t)

theorem evalCT_mono {prog globals env e v t f1 f2} (h : f1 ≤ f2)
    (he : evalExprCT prog globals f1 env e = .ok (v, t)) :
    evalExprCT prog globals f2 env e = .ok (v, t) :=
  (evalCT_mono_all prog globals f1 f2 h).1 env e (v, t) he

theorem evalListCT_mono {prog globals env es vs t f1 f2} (h : f1 ≤ f2)
    (he : evalExprListCT prog globals f1 env es = .ok (vs, t)) :
    evalExprListCT prog globals f2 env es = .ok (vs, t) :=
  (evalCT_mono_all prog globals f1 f2 h).2.1 env es (vs, t) he

theorem evalFieldsCT_mono {prog globals env fs fvs t f1 f2} (h : f1 ≤ f2)
    (he : evalFieldsCT prog globals f1 env fs = .ok (fvs, t)) :
    evalFieldsCT prog globals f2 env fs = .ok (fvs, t) :=
  (evalCT_mono_all prog globals f1 f2 h).2.2.1 env fs (fvs, t) he

theorem execStmtCT_mono {prog globals env s r t f1 f2} (h : f1 ≤ f2)
    (he : execStmtCT prog globals f1 env s = .ok (r, t)) :
    execStmtCT prog globals f2 env s = .ok (r, t) :=
  (evalCT_mono_all prog globals f1 f2 h).2.2.2.1 env s (r, t) he

theorem execForCT_mono {prog globals env var i rem body r t f1 f2} (h : f1 ≤ f2)
    (he : execForRangeCT prog globals f1 env var i rem body = .ok (r, t)) :
    execForRangeCT prog globals f2 env var i rem body = .ok (r, t) :=
  (evalCT_mono_all prog globals f1 f2 h).2.2.2.2.1 env var i rem body (r, t) he

theorem execStmtsCT_mono {prog globals env ss r t f1 f2} (h : f1 ≤ f2)
    (he : execStmtsCT prog globals f1 env ss = .ok (r, t)) :
    execStmtsCT prog globals f2 env ss = .ok (r, t) :=
  (evalCT_mono_all prog globals f1 f2 h).2.2.2.2.2 env ss (r, t) he

def SmiCTExpr (prog : Program) (globals : Env) (aenv : AbsEnv) (e : Expr) (av : AbsVal) (t : List LeakEvent) : Prop :=
  ∀ env, EnvMatches env aenv → ∃ v, EvalCT prog globals env e v t ∧ ValMatches v av

def SmiCTExprList (prog : Program) (globals : Env) (aenv : AbsEnv) (es : List Expr) (avs : List AbsVal) (t : List LeakEvent) : Prop :=
  ∀ env, EnvMatches env aenv → ∃ vs, EvalListCT prog globals env es vs t ∧ All2 ValMatches vs avs

def SmiCTFields (prog : Program) (globals : Env) (aenv : AbsEnv) (fs : List (String × Expr))
    (afs : List (String × AbsVal)) (t : List LeakEvent) : Prop :=
  ∀ env, EnvMatches env aenv → ∃ fvs, EvalFieldsCT prog globals env fs fvs t ∧ FieldsMatch fvs afs

def SmiCTStmt (prog : Program) (globals : Env) (aenv : AbsEnv) (s : Stmt) (ar : AbsStmtRes) (t : List LeakEvent) : Prop :=
  ∀ env, EnvMatches env aenv → ∃ r, ExecStmtCT prog globals env s r t ∧ StmtResMatches r ar

def SmiCTStmts (prog : Program) (globals : Env) (aenv : AbsEnv) (ss : List Stmt) (ar : AbsStmtRes) (t : List LeakEvent) : Prop :=
  ∀ env, EnvMatches env aenv → ∃ r, ExecCT prog globals env ss r t ∧ StmtResMatches r ar

/-! ### Value and environment weakening -/

inductive AbsLe : AbsVal → AbsVal → Prop where
  | refl (av : AbsVal) : AbsLe av av
  | pubToSec {n hi : Nat} (hle : n ≤ hi) (hlt : hi < SMI_LIMIT) : AbsLe (.pubNum n) (.secNum hi)
  | secWiden {hi1 hi2 : Nat} (hle : hi1 ≤ hi2) (hlt : hi2 < SMI_LIMIT) : AbsLe (.secNum hi1) (.secNum hi2)
  | pubArrToSecArr {ns : List Nat} {hi : Nat} (hhi : hi < SMI_LIMIT) (hle : ∀ n ∈ ns, n ≤ hi) :
      AbsLe (.pubArr ns) (.secArr ns.length hi)
  | secArrWiden {len hi1 hi2 : Nat} (hle : hi1 ≤ hi2) (hlt : hi2 < SMI_LIMIT) :
      AbsLe (.secArr len hi1) (.secArr len hi2)
  | pubBoolToSec (b : Bool) : AbsLe (.pubBool b) .secBool

theorem valMatches_le {v av1 av2} (hm : ValMatches v av1) (hle : AbsLe av1 av2) : ValMatches v av2 := by
  cases hle with
  | refl => exact hm
  | pubToSec hle hlt => cases hm; exact .secNum hle hlt
  | secWiden hle hlt => cases hm with | secNum h1 _ => exact .secNum (Nat.le_trans h1 hle) hlt
  | pubArrToSecArr hhi hle =>
    cases hm with | pubArr hall =>
    refine .secArr (by simp) hhi (fun v hv => ?_)
    simp only [List.mem_map] at hv; rcases hv with ⟨n, hmem, rfl⟩
    exact ⟨n, rfl, hle n hmem⟩
  | secArrWiden hle hlt =>
    cases hm with | secArr hlen _ hall =>
    refine .secArr hlen hlt (fun v hv => ?_)
    rcases hall v hv with ⟨n, rfl, h1⟩; exact ⟨n, rfl, Nat.le_trans h1 hle⟩
  | pubBoolToSec _ => cases hm; exact .secBool _

def AbsEnvLe (aenv1 aenv2 : AbsEnv) : Prop :=
  (∀ x, absLookup aenv2 x = none → absLookup aenv1 x = none) ∧
  (∀ x av2, absLookup aenv2 x = some av2 → ∃ av1, absLookup aenv1 x = some av1 ∧ AbsLe av1 av2)

theorem AbsEnvLe.refl (aenv : AbsEnv) : AbsEnvLe aenv aenv :=
  ⟨fun _ h => h, fun _ av h => ⟨av, h, .refl av⟩⟩

theorem envMatches_le {env aenv1 aenv2} (hm : EnvMatches env aenv1) (hle : AbsEnvLe aenv1 aenv2) :
    EnvMatches env aenv2 := by
  refine ⟨fun x hx => hm.1 x (hle.1 x hx), fun x av2 hx => ?_⟩
  rcases hle.2 x av2 hx with ⟨av1, h1, hle1⟩
  rcases hm.2 x av1 h1 with ⟨v, hv, hmv⟩
  exact ⟨v, hv, valMatches_le hmv hle1⟩

theorem smiCTStmts_weaken_pre {prog globals aenv1 aenv2 ss ar t}
    (hle : AbsEnvLe aenv1 aenv2) (h : SmiCTStmts prog globals aenv2 ss ar t) :
    SmiCTStmts prog globals aenv1 ss ar t :=
  fun env hm => h env (envMatches_le hm hle)

theorem smiCTStmts_weaken_post {prog globals aenv ss aenv1 aenv2 t}
    (hle : AbsEnvLe aenv1 aenv2) (h : SmiCTStmts prog globals aenv ss (.cont aenv1) t) :
    SmiCTStmts prog globals aenv ss (.cont aenv2) t := by
  intro env hm; rcases h env hm with ⟨r, hr, hmr⟩
  cases hmr with | cont hm1 => exact ⟨_, hr, .cont (envMatches_le hm1 hle)⟩

/-! ### Compositional expression rules -/

theorem smiCT_num {prog globals aenv} {n : Nat} (hlt : n < SMI_LIMIT) :
    SmiCTExpr prog globals aenv (.num n) (.pubNum n) [] := by
  intro env _
  refine ⟨jsNumOfNat n, ⟨1, ?_⟩, .pubNum hlt⟩
  simp only [evalExprCT, jsNumOfNat, bind, Except.bind]
  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat n))) = .ok _ from checkSmiVal_nat hlt]; rfl

theorem smiCT_big {prog globals aenv} {n : Nat} :
    SmiCTExpr prog globals aenv (.big n) (.pubBig (Int.ofNat n)) [] :=
  fun _ _ => ⟨.big (Int.ofNat n), ⟨1, rfl⟩, .pubBig (Int.ofNat n)⟩

theorem smiCT_bool {prog globals aenv} {b : Bool} :
    SmiCTExpr prog globals aenv (.bool b) (.pubBool b) [] :=
  fun _ _ => ⟨.bool b, ⟨1, rfl⟩, .pubBool b⟩

theorem smiCT_var_local {prog globals aenv x av} (h : absLookup aenv x = some av) :
    SmiCTExpr prog globals aenv (.var x) av [] := by
  intro env hm
  rcases hm.2 x av h with ⟨v, hv, hmv⟩
  exact ⟨v, ⟨1, by simp [evalExprCT, hv, valMatches_checkSmi hmv, bind, Except.bind]⟩, hmv⟩

theorem smiCT_var_global {prog globals aenv x v av}
    (hnone : absLookup aenv x = none)
    (hglob : envLookup globals x = some v)
    (hmv : ValMatches v av) :
    SmiCTExpr prog globals aenv (.var x) av [] := by
  intro env hm
  exact ⟨v, ⟨1, by simp [evalExprCT, hm.1 x hnone, hglob, valMatches_checkSmi hmv, bind, Except.bind]⟩, hmv⟩

theorem smiCT_binop {prog globals aenv op e1 e2 av1 av2 av t1 t2}
    (h1 : SmiCTExpr prog globals aenv e1 av1 t1)
    (h2 : SmiCTExpr prog globals aenv e2 av2 t2)
    (hop : absBinOp op av1 av2 = some av) :
    SmiCTExpr prog globals aenv (.binop op e1 e2) av (t1 ++ t2) := by
  intro env hm
  rcases h1 env hm with ⟨v1, ⟨f1, hv1⟩, hm1⟩
  rcases h2 env hm with ⟨v2, ⟨f2, hv2⟩, hm2⟩
  rcases absBinOp_sound hm1 hm2 hop with ⟨v, hbv, hcs, hmv⟩
  have hv1' := evalCT_mono (Nat.le_max_left f1 f2) hv1
  have hv2' := evalCT_mono (Nat.le_max_right f1 f2) hv2
  exact ⟨v, ⟨max f1 f2 + 1, by simp [evalExprCT, hv1', hv2', hbv, hcs, bind, Except.bind]⟩, hmv⟩

theorem smiCT_index_secBytes {prog globals aenv ea ei len idx ta ti}
    (ha : SmiCTExpr prog globals aenv ea (.secBytes len) ta)
    (hi : SmiCTExpr prog globals aenv ei (.pubNum idx) ti)
    (hlt : idx < len) (hidx : idx < SMI_LIMIT) :
    SmiCTExpr prog globals aenv (.index ea ei) (.secNum 255) (ta ++ ti ++ [.byteIdx idx]) := by
  intro env hm
  rcases ha env hm with ⟨va, ⟨fa, hva⟩, hma⟩
  rcases hi env hm with ⟨vi, ⟨fi, hvi⟩, hmi⟩
  cases hma with | @secBytes bs _ hlen => cases hmi with | pubNum _ =>
  have hblt : idx < bs.length := by omega
  have hb255 : (bs[idx]'hblt).toNat ≤ 255 := by have := (bs[idx]'hblt).isLt; omega
  have hbsmi : (bs[idx]'hblt).toNat < SMI_LIMIT := by unfold SMI_LIMIT; omega
  have hva' := evalCT_mono (Nat.le_max_left fa fi) hva
  have hvi' := evalCT_mono (Nat.le_max_right fa fi) hvi
  refine ⟨jsNumOfNat (bs[idx]'hblt).toNat, ⟨max fa fi + 1, ?_⟩, .secNum hb255 (by unfold SMI_LIMIT; omega)⟩
  simp only [evalExprCT, hva', hvi', jsNumOfNat, asSafeNat_ofNat (smi_lt_maxSafe hidx), hblt, ↓reduceDIte, bind, Except.bind]
  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat (bs[idx]'hblt).toNat))) = .ok _ from checkSmiVal_nat hbsmi]; rfl

theorem smiCT_index_secArr {prog globals aenv ea ei len hi idx ta ti}
    (ha : SmiCTExpr prog globals aenv ea (.secArr len hi) ta)
    (hi_e : SmiCTExpr prog globals aenv ei (.pubNum idx) ti)
    (hlt : idx < len) (hidx : idx < SMI_LIMIT) (hhi : hi < SMI_LIMIT) :
    SmiCTExpr prog globals aenv (.index ea ei) (.secNum hi) (ta ++ ti ++ [.arrIdx idx]) := by
  intro env hm
  rcases ha env hm with ⟨va, ⟨fa, hva⟩, hma⟩
  rcases hi_e env hm with ⟨vi, ⟨fi, hvi⟩, hmi⟩
  cases hma with | @secArr xs _ _ hlen _ hall => cases hmi with | pubNum _ =>
  have hxlt : idx < xs.length := by omega
  rcases hall (xs[idx]'hxlt) (List.getElem_mem hxlt) with ⟨n, hn, hle⟩
  have hva' := evalCT_mono (Nat.le_max_left fa fi) hva
  have hvi' := evalCT_mono (Nat.le_max_right fa fi) hvi
  refine ⟨jsNumOfNat n, ⟨max fa fi + 1, ?_⟩, .secNum hle hhi⟩
  simp only [evalExprCT, hva', hvi', jsNumOfNat, asSafeNat_ofNat (smi_lt_maxSafe hidx), hxlt, ↓reduceDIte, hn, bind, Except.bind]
  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat n))) = .ok _ from checkSmiVal_nat (by omega)]; rfl

theorem smiCT_index_pubArr {prog globals aenv ea ei ns idx ta ti}
    (ha : SmiCTExpr prog globals aenv ea (.pubArr ns) ta)
    (hi_e : SmiCTExpr prog globals aenv ei (.pubNum idx) ti)
    (hlt : idx < ns.length) (hidx : idx < SMI_LIMIT) (hval : ns[idx]'hlt < SMI_LIMIT) :
    SmiCTExpr prog globals aenv (.index ea ei) (.pubNum (ns[idx]'hlt)) (ta ++ ti ++ [.arrIdx idx]) := by
  intro env hm
  rcases ha env hm with ⟨va, ⟨fa, hva⟩, hma⟩
  rcases hi_e env hm with ⟨vi, ⟨fi, hvi⟩, hmi⟩
  cases hma with | pubArr hall => cases hmi with | pubNum _ =>
  have hltm : idx < (ns.map jsNumOfNat).length := by simp [hlt]
  have hva' := evalCT_mono (Nat.le_max_left fa fi) hva
  have hvi' := evalCT_mono (Nat.le_max_right fa fi) hvi
  refine ⟨jsNumOfNat (ns[idx]'hlt), ⟨max fa fi + 1, ?_⟩, .pubNum hval⟩
  simp only [evalExprCT, hva', hvi', jsNumOfNat, asSafeNat_ofNat (smi_lt_maxSafe hidx), hltm, ↓reduceDIte, List.getElem_map, bind, Except.bind]
  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat (ns[idx]'hlt)))) = .ok _ from checkSmiVal_nat hval]; rfl

theorem smiCT_prop_length_secBytes {prog globals aenv e len t}
    (he : SmiCTExpr prog globals aenv e (.secBytes len) t) (hlt : len < SMI_LIMIT) :
    SmiCTExpr prog globals aenv (.prop e "length") (.pubNum len) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  cases hmv with | @secBytes bs _ hlen =>
  refine ⟨jsNumOfNat len, ⟨f + 1, ?_⟩, .pubNum hlt⟩
  simp only [evalExprCT, hv, hlen, hlt, ↓reduceIte, bind, Except.bind]

theorem smiCT_prop_obj {prog globals aenv e afs field av t}
    (he : SmiCTExpr prog globals aenv e (.obj afs) t) (hg : absObjGet afs field = some av) :
    SmiCTExpr prog globals aenv (.prop e field) av t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  cases hmv with | obj hfm =>
  rcases objGet_matches hfm hg with ⟨fv, hfv, hmfv⟩
  exact ⟨fv, ⟨f + 1, by simp [evalExprCT, hv, hfv, valMatches_checkSmi hmfv, bind, Except.bind]⟩, hmfv⟩

theorem smiCT_list_nil {prog globals aenv} :
    SmiCTExprList prog globals aenv [] [] [] :=
  fun _ _ => ⟨[], ⟨1, rfl⟩, .nil⟩

theorem smiCT_list_cons {prog globals aenv e es av avs t ts}
    (h1 : SmiCTExpr prog globals aenv e av t)
    (h2 : SmiCTExprList prog globals aenv es avs ts) :
    SmiCTExprList prog globals aenv (e :: es) (av :: avs) (t ++ ts) := by
  intro env hm
  rcases h1 env hm with ⟨v, ⟨f1, hv⟩, hmv⟩
  rcases h2 env hm with ⟨vs, ⟨f2, hvs⟩, hmvs⟩
  exact ⟨v :: vs, ⟨max f1 f2 + 1, by simp [evalExprListCT, evalCT_mono (Nat.le_max_left f1 f2) hv,
    evalListCT_mono (Nat.le_max_right f1 f2) hvs, bind, Except.bind]⟩, .cons hmv hmvs⟩

theorem smiCT_fields_nil {prog globals aenv} :
    SmiCTFields prog globals aenv [] [] [] :=
  fun _ _ => ⟨[], ⟨1, rfl⟩, .nil⟩

theorem smiCT_fields_cons {prog globals aenv k e fs av afs t ts}
    (h1 : SmiCTExpr prog globals aenv e av t)
    (h2 : SmiCTFields prog globals aenv fs afs ts) :
    SmiCTFields prog globals aenv ((k, e) :: fs) ((k, av) :: afs) (t ++ ts) := by
  intro env hm
  rcases h1 env hm with ⟨v, ⟨f1, hv⟩, hmv⟩
  rcases h2 env hm with ⟨fvs, ⟨f2, hfvs⟩, hmfvs⟩
  exact ⟨(k, v) :: fvs, ⟨max f1 f2 + 1, by simp [evalFieldsCT, evalCT_mono (Nat.le_max_left f1 f2) hv,
    evalFieldsCT_mono (Nat.le_max_right f1 f2) hfvs, bind, Except.bind]⟩, .cons hmv hmfvs⟩

theorem smiCT_obj {prog globals aenv fs afs t}
    (h : SmiCTFields prog globals aenv fs afs t) :
    SmiCTExpr prog globals aenv (.obj fs) (.obj afs) t := by
  intro env hm
  rcases h env hm with ⟨fvs, ⟨f, hfvs⟩, hmfvs⟩
  exact ⟨.obj fvs, ⟨f + 1, by simp [evalExprCT, hfvs, bind, Except.bind]⟩, .obj hmfvs⟩

theorem smiCT_arr_nil {prog globals aenv} :
    SmiCTExpr prog globals aenv (.arr []) (.secArr 0 0) [] :=
  fun _ _ => ⟨.arr [], ⟨2, rfl⟩, .secArr rfl (by unfold SMI_LIMIT; omega) (fun _ h => by cases h)⟩

theorem smiCT_arr_secNum {prog globals aenv es avs maxHi t}
    (h : SmiCTExprList prog globals aenv es avs t)
    (hall : avs.all absIsSmiNum = true)
    (hmax : avs.foldl (fun acc v => max acc (absNumBound v)) 0 = maxHi) :
    SmiCTExpr prog globals aenv (.arr es) (.secArr avs.length maxHi) t := by
  intro env hm
  rcases h env hm with ⟨vs, ⟨f, hvs⟩, hmvs⟩
  rcases absFoldMax_props 0 avs (by unfold SMI_LIMIT; omega) hall with ⟨hmaxLt, hmaxGe⟩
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
  exact ⟨.arr vs, ⟨f + 1, by simp [evalExprCT, hvs, bind, Except.bind]⟩,
    .secArr hmvs.length_eq hmaxLt hmem⟩

theorem smiCT_arr_secBytes {prog globals aenv es lens t}
    (h : SmiCTExprList prog globals aenv es (lens.map AbsVal.secBytes) t) :
    SmiCTExpr prog globals aenv (.arr es) (.secBytesArr lens) t := by
  intro env hm
  rcases h env hm with ⟨vs, ⟨f, hvs⟩, hmvs⟩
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

theorem smiCT_builtin {prog globals aenv fname es avs av t}
    (hes : SmiCTExprList prog globals aenv es avs t)
    (hbi : absBuiltin fname avs = some av) :
    SmiCTExpr prog globals aenv (.call fname es) av t := by
  intro env hm
  rcases hes env hm with ⟨vs, ⟨f, hvs⟩, hmvs⟩
  rcases absBuiltin_sound hmvs hbi with ⟨r, v, h1, h2, hcs, hmv⟩
  exact ⟨v, ⟨f + 1, by simp [evalExprCT, hvs, h1, h2, hcs, bind, Except.bind]⟩, hmv⟩

theorem smiCT_call_fn {prog globals aenv fname fn es avs av ta tb}
    (hnotbi : isBuiltinName fname = false)
    (hfn : lookupFn prog.fns fname = some fn)
    (har : fn.params.length = avs.length)
    (hes : SmiCTExprList prog globals aenv es avs ta)
    (hbody : SmiCTStmts prog globals ((fn.params.zip avs).reverse) fn.body (.returned av) tb) :
    SmiCTExpr prog globals aenv (.call fname es) av (ta ++ tb) := by
  intro env hm
  rcases hes env hm with ⟨vs, ⟨f1, hvs⟩, hmvs⟩
  rcases hbody ((fn.params.zip vs).reverse) (envMatches_zip_rev hmvs) with ⟨r, ⟨f2, hr⟩, hmr⟩
  cases hmr with | returned hmv =>
  have hebi : evalBuiltinCall fname vs = none := evalBuiltinCall_none_of_not_builtin hnotbi
  have harv : (fn.params.length != vs.length) = false := by rw [hmvs.length_eq, har]; simp
  have hvs' := evalListCT_mono (Nat.le_max_left f1 f2) hvs
  have hr' := execStmtsCT_mono (Nat.le_max_right f1 f2) hr
  exact ⟨_, ⟨max f1 f2 + 1, by simp [evalExprCT, hvs', hebi, hfn, harv, hr', valMatches_checkSmi hmv, bind, Except.bind]⟩, hmv⟩

theorem smiCT_math_floor_div {prog globals aenv e1 e2 a b t1 t2}
    (h1 : SmiCTExpr prog globals aenv e1 (.pubNum a) t1)
    (h2 : SmiCTExpr prog globals aenv e2 (.pubNum b) t2)
    (hb : b > 0) (ha : a < SMI_LIMIT) (hblt : b < SMI_LIMIT) :
    SmiCTExpr prog globals aenv (.mcall (.var "Math") "floor" [.binop .div e1 e2]) (.pubNum (a / b)) (t1 ++ t2) := by
  intro env hm
  rcases h1 env hm with ⟨v1, ⟨f1, hv1⟩, hm1⟩
  rcases h2 env hm with ⟨v2, ⟨f2, hv2⟩, hm2⟩
  cases hm1; cases hm2
  have hqlt : a / b < SMI_LIMIT := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hfl := Float64.floor_divNat_exact a b (smi_lt_maxSafe ha) hb (smi_lt_maxSafe hblt)
  have hv1' := evalCT_mono (Nat.le_max_left f1 f2) hv1
  have hv2' := evalCT_mono (Nat.le_max_right f1 f2) hv2
  refine ⟨jsNumOfNat (a / b), ⟨max f1 f2 + 1, ?_⟩, .pubNum hqlt⟩
  simp only [evalExprCT, hv1', hv2', jsNumOfNat, asSafeNat_ofNat (smi_lt_maxSafe ha),
    asSafeNat_ofNat (smi_lt_maxSafe hblt), hb, ↓reduceIte, hfl,
    checkSafeInt_ofNat (smi_lt_maxSafe hqlt), bind, Except.bind]
  rw [show checkSmiVal (JSVal.num (Float64.ofSafeInt (Int.ofNat (a / b)))) = .ok _ from checkSmiVal_nat hqlt]; rfl

/-! ### Compositional statement & loop rules -/

theorem smiCT_nil {prog globals aenv} :
    SmiCTStmts prog globals aenv [] (.cont aenv) [] :=
  fun env hm => ⟨.cont env, ⟨1, rfl⟩, .cont hm⟩

theorem smiCT_seq {prog globals aenv aenv1 s rest ar t1 t2}
    (hs : SmiCTStmt prog globals aenv s (.cont aenv1) t1)
    (hrest : SmiCTStmts prog globals aenv1 rest ar t2) :
    SmiCTStmts prog globals aenv (s :: rest) ar (t1 ++ t2) := by
  intro env hm
  rcases hs env hm with ⟨r1, ⟨f1, hr1⟩, hmr1⟩
  cases hmr1 with | cont hm1 =>
  rcases hrest _ hm1 with ⟨r2, ⟨f2, hr2⟩, hmr2⟩
  exact ⟨r2, ⟨max f1 f2 + 1, by simp [execStmtsCT, execStmtCT_mono (Nat.le_max_left f1 f2) hr1,
    execStmtsCT_mono (Nat.le_max_right f1 f2) hr2, bind, Except.bind]⟩, hmr2⟩

theorem smiCT_seq_ret {prog globals aenv s rest av t}
    (hs : SmiCTStmt prog globals aenv s (.returned av) t) :
    SmiCTStmts prog globals aenv (s :: rest) (.returned av) t := by
  intro env hm
  rcases hs env hm with ⟨r1, ⟨f1, hr1⟩, hmr1⟩
  cases hmr1 with | returned hmv =>
  exact ⟨.returned _, ⟨f1 + 1, by simp [execStmtsCT, hr1]⟩, .returned hmv⟩

theorem smiCT_decl {prog globals aenv x e av t}
    (he : SmiCTExpr prog globals aenv e av t) :
    SmiCTStmt prog globals aenv (.decl x e) (.cont (absDecl aenv x av)) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  exact ⟨.cont (envDecl env x v), ⟨f + 1, by simp [execStmtCT, hv, bind, Except.bind]⟩, .cont (envMatches_decl hm hmv)⟩

theorem smiCT_assign {prog globals aenv x e av t}
    (he : SmiCTExpr prog globals aenv e av t) :
    SmiCTStmt prog globals aenv (.assign x e) (.cont (absSet aenv x av)) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  exact ⟨.cont (envSet env x v), ⟨f + 1, by simp [execStmtCT, hv, bind, Except.bind]⟩, .cont (envMatches_set hm hmv)⟩

theorem smiCT_ret {prog globals aenv e av t}
    (he : SmiCTExpr prog globals aenv e av t) :
    SmiCTStmt prog globals aenv (.ret e) (.returned av) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  exact ⟨.returned v, ⟨f + 1, by simp [execStmtCT, hv, bind, Except.bind]⟩, .returned hmv⟩

theorem smiCT_push_secArr_secNum {prog globals aenv x e len hi h2 t}
    (he : SmiCTExpr prog globals aenv e (.secNum h2) t)
    (hlk : absLookup aenv x = some (.secArr len hi))
    (hhi : hi < SMI_LIMIT) (hh2 : h2 < SMI_LIMIT) :
    SmiCTStmt prog globals aenv (.push x e) (.cont (absSet aenv x (.secArr (len + 1) (max hi h2)))) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  rcases hm.2 x _ hlk with ⟨vx, hvlk, hmx⟩
  cases hmx with | @secArr xs _ _ hlen _ hall => cases hmv with | @secNum m _ hle _ =>
  refine ⟨.cont (envSet env x (.arr (xs ++ [jsNumOfNat m]))),
    ⟨f + 1, by simp [execStmtCT, hv, hvlk, bind, Except.bind]⟩, .cont (envMatches_set hm ?_)⟩
  refine .secArr (by simp [hlen]) (by omega) (fun u hu => ?_)
  simp only [List.mem_append, List.mem_singleton] at hu; rcases hu with hu | rfl
  · rcases hall u hu with ⟨k, rfl, hk⟩; exact ⟨k, rfl, by omega⟩
  · exact ⟨m, rfl, by omega⟩

theorem smiCT_push_secArr_pubNum {prog globals aenv x e len hi n t}
    (he : SmiCTExpr prog globals aenv e (.pubNum n) t)
    (hlk : absLookup aenv x = some (.secArr len hi))
    (hhi : hi < SMI_LIMIT) (hn : n < SMI_LIMIT) :
    SmiCTStmt prog globals aenv (.push x e) (.cont (absSet aenv x (.secArr (len + 1) (max hi n)))) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  rcases hm.2 x _ hlk with ⟨vx, hvlk, hmx⟩
  cases hmx with | @secArr xs _ _ hlen _ hall => cases hmv with | pubNum _ =>
  refine ⟨.cont (envSet env x (.arr (xs ++ [jsNumOfNat n]))),
    ⟨f + 1, by simp [execStmtCT, hv, hvlk, bind, Except.bind]⟩, .cont (envMatches_set hm ?_)⟩
  refine .secArr (by simp [hlen]) (by omega) (fun u hu => ?_)
  simp only [List.mem_append, List.mem_singleton] at hu; rcases hu with hu | rfl
  · rcases hall u hu with ⟨k, rfl, hk⟩; exact ⟨k, rfl, by omega⟩
  · exact ⟨n, rfl, by omega⟩

theorem smiCT_push_empty_secBytes {prog globals aenv x e hi blen t}
    (he : SmiCTExpr prog globals aenv e (.secBytes blen) t)
    (hlk : absLookup aenv x = some (.secArr 0 hi)) :
    SmiCTStmt prog globals aenv (.push x e) (.cont (absSet aenv x (.secBytesArr [blen]))) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  rcases hm.2 x _ hlk with ⟨vx, hvlk, hmx⟩
  cases hmx with | @secArr xs _ _ hlen _ _ => cases hmv with | @secBytes bs _ hbl =>
  have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen
  refine ⟨.cont (envSet env x (.arr (xs ++ [.bytes bs]))),
    ⟨f + 1, by simp [execStmtCT, hv, hvlk, bind, Except.bind]⟩, .cont (envMatches_set hm ?_)⟩
  rw [hxs]; exact .secBytesArr (by simp) (fun i h1 h2 => ⟨bs, by simp, by simp [hbl]⟩)

theorem smiCT_push_secBytesArr {prog globals aenv x e lens blen t}
    (he : SmiCTExpr prog globals aenv e (.secBytes blen) t)
    (hlk : absLookup aenv x = some (.secBytesArr lens)) :
    SmiCTStmt prog globals aenv (.push x e) (.cont (absSet aenv x (.secBytesArr (lens ++ [blen])))) t := by
  intro env hm
  rcases he env hm with ⟨v, ⟨f, hv⟩, hmv⟩
  rcases hm.2 x _ hlk with ⟨vx, hvlk, hmx⟩
  cases hmx with | @secBytesArr xs _ hlen hall => cases hmv with | @secBytes bs _ hbl =>
  refine ⟨.cont (envSet env x (.arr (xs ++ [.bytes bs]))),
    ⟨f + 1, by simp [execStmtCT, hv, hvlk, bind, Except.bind]⟩, .cont (envMatches_set hm ?_)⟩
  refine .secBytesArr (by simp [hlen]) (fun i h1 h2 => ?_)
  by_cases hlt : i < xs.length
  · rcases hall i hlt (by omega) with ⟨bs0, hbs0, hbl0⟩
    exact ⟨bs0, by rw [List.getElem_append_left hlt]; exact hbs0, by rw [List.getElem_append_left (by omega)]; exact hbl0⟩
  · have heq : i = xs.length := by simp at h1; omega
    subst heq; exact ⟨bs, by simp, by simp [hlen, hbl]⟩

theorem smiCT_if_true {prog globals aenv c tb eb ar tc tb_tr}
    (hc : SmiCTExpr prog globals aenv c (.pubBool true) tc)
    (ht : SmiCTStmts prog globals aenv tb ar tb_tr) :
    SmiCTStmt prog globals aenv (.ifStmt c tb eb) ar (tc ++ [.branch true] ++ tb_tr) := by
  intro env hm
  rcases hc env hm with ⟨vc, ⟨f1, hvc⟩, hmc⟩; cases hmc
  rcases ht env hm with ⟨r, ⟨f2, hr⟩, hmr⟩
  exact ⟨r, ⟨max f1 f2 + 1, by simp [execStmtCT, evalCT_mono (Nat.le_max_left f1 f2) hvc,
    execStmtsCT_mono (Nat.le_max_right f1 f2) hr, bind, Except.bind]⟩, hmr⟩

theorem smiCT_if_false {prog globals aenv c tb eb ar tc eb_tr}
    (hc : SmiCTExpr prog globals aenv c (.pubBool false) tc)
    (he : SmiCTStmts prog globals aenv eb ar eb_tr) :
    SmiCTStmt prog globals aenv (.ifStmt c tb eb) ar (tc ++ [.branch false] ++ eb_tr) := by
  intro env hm
  rcases hc env hm with ⟨vc, ⟨f1, hvc⟩, hmc⟩; cases hmc
  rcases he env hm with ⟨r, ⟨f2, hr⟩, hmr⟩
  exact ⟨r, ⟨max f1 f2 + 1, by simp [execStmtCT, evalCT_mono (Nat.le_max_left f1 f2) hvc,
    execStmtsCT_mono (Nat.le_max_right f1 f2) hr, bind, Except.bind]⟩, hmr⟩

theorem smiCT_forRange {prog globals aenv var ce n body tc}
    (inv : Nat → AbsEnv) (tbody : Nat → List LeakEvent)
    (hc : SmiCTExpr prog globals aenv ce (.pubNum n) tc)
    (hn : n < SMI_LIMIT)
    (hinit : AbsEnvLe (absDecl aenv var (.pubNum 0)) (inv 0))
    (hstep : ∀ i < n,
      SmiCTStmts prog globals (absSet (inv i) var (.pubNum i)) body (.cont (inv (i + 1))) (tbody i)) :
    SmiCTStmt prog globals aenv (.forRange var ce body) (.cont (inv n))
      (tc ++ (List.range n).flatMap (fun i => .branch true :: tbody i) ++ [.branch false]) := by
  have hgo : ∀ rem i, i + rem = n →
      ∀ env, EnvMatches env (inv i) →
        ∃ env', ExecForCT prog globals env var i rem body (.cont env')
          ((List.range rem).flatMap (fun k => .branch true :: tbody (i + k)) ++ [.branch false]) ∧
          EnvMatches env' (inv n) := by
    intro rem; induction rem with
    | zero =>
      intro i hi env hm
      have : i = n := by omega
      subst this
      exact ⟨env, ⟨1, rfl⟩, hm⟩
    | succ rem ih =>
      intro i hi env hm
      have hilt : i < n := by omega
      have hismi : i < SMI_LIMIT := by omega
      rcases hstep i hilt (envSet env var (jsNumOfNat i)) (envMatches_set hm (.pubNum hismi)) with ⟨r1, ⟨f1, hr1⟩, hmr1⟩
      cases hmr1 with | cont hm1 =>
      rcases ih (i + 1) (by omega) _ hm1 with ⟨env2, ⟨f2, hr2⟩, hm2⟩
      have hr1' := execStmtsCT_mono (Nat.le_max_left f1 f2) hr1
      have hr2' := execForCT_mono (Nat.le_max_right f1 f2) hr2
      refine ⟨env2, ⟨max f1 f2 + 1, ?_⟩, hm2⟩
      simp only [execForRangeCT, hr1', hr2', bind, Except.bind]
      congr 2; rw [List.range_succ_eq_map]; simp only [List.flatMap_cons, List.flatMap_map, List.cons_append, List.append_assoc, Nat.add_zero]
      have hmap : ((List.range rem).flatMap (fun k => LeakEvent.branch true :: tbody (i + 1 + k))) =
          ((List.range rem).flatMap (fun x => LeakEvent.branch true :: tbody (i + (x + 1)))) := by
        congr 1; funext k; simp only [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hmap, List.nil_append]
  intro env hm
  rcases hc env hm with ⟨vc, ⟨f1, hvc⟩, hmc⟩; cases hmc
  have h0 : EnvMatches (envDecl env var (jsNumOfNat 0)) (inv 0) :=
    envMatches_le (envMatches_decl hm (.pubNum (by unfold SMI_LIMIT; omega))) hinit
  rcases hgo n 0 (by omega) (envDecl env var (jsNumOfNat 0)) h0 with ⟨env', ⟨f2, hfr⟩, hm'⟩
  have hvc' := evalCT_mono (Nat.le_max_left f1 f2) hvc
  have hfr' := execForCT_mono (Nat.le_max_right f1 f2) hfr
  refine ⟨.cont env', ⟨max f1 f2 + 1, ?_⟩, .cont hm'⟩
  have htr : (List.range n).flatMap (fun k => LeakEvent.branch true :: tbody (0 + k)) =
      (List.range n).flatMap (fun i => LeakEvent.branch true :: tbody i) := by
    congr 1; funext k; simp
  rw [← htr]
  simp only [execStmtCT, hvc', bind, Except.bind]
  change (match jsNumOfNat n with | .num fn => (do let count ← asSafeNat fn; let (r, t) ← execForRangeCT prog globals (max f1 f2) (envDecl env var (jsNumOfNat 0)) var 0 count body; .ok (r, tc ++ t)) | _ => .error (.typeError "forRange expects number")) = _
  dsimp only [jsNumOfNat] at hfr' ⊢
  rw [asSafeNat_ofNat (smi_lt_maxSafe hn)]
  simp only [bind, Except.bind, hfr', List.append_assoc]

theorem smiCT_to_runsCT {prog globals fname fn avs av trace}
    (hfn : lookupFn prog.fns fname = some fn)
    (har : fn.params.length = avs.length)
    (hbody : SmiCTStmts prog globals ((fn.params.zip avs).reverse) fn.body (.returned av) trace) :
    ∀ args, All2 ValMatches args avs →
      ∃ res, RunsCT prog globals fname args res trace ∧ ValMatches res av := by
  intro args hma
  rcases hbody ((fn.params.zip args).reverse) (envMatches_zip_rev hma) with ⟨r, ⟨f, hr⟩, hmr⟩
  cases hmr with | returned hmv =>
  have harv : (fn.params.length != args.length) = false := by rw [hma.length_eq, har]; simp
  refine ⟨_, ⟨f, ?_⟩, hmv⟩
  simp only [evalCallCT, hfn, harv, Bool.false_eq_true, ↓reduceIte, hr, valMatches_checkSmi hmv, bind, Except.bind]

end CoreJS.SmiCT
