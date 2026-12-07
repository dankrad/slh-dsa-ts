import CoreTS.Semantics
import Generated.Primitives
import Generated.DistAst
import CoreJS.Rules
import CoreJS.DistGlobals
import CoreJS.Tactics

namespace CoreJS.BridgePrimitives

open CoreTS
open CoreJS
open CoreJS.Rules
open CoreJS.DistGlobals
open CoreJS.Tactics
open Generated.DistAst

local macro "js_decl" : tactic => `(tactic| refine exec_seq (exec_decl (by js_eval)) ?_)
local macro "js_assign" : tactic => `(tactic| refine exec_seq (exec_assign (by js_eval)) ?_)
local macro "js_push" : tactic => `(tactic| refine exec_seq (exec_push (by js_eval) (by js_lookup)) ?_)
local macro "js_ret" : tactic => `(tactic| exact exec_seq_ret (exec_ret (by js_eval)))

private theorem exec_single {prog globals env s env1} (h : ExecStmtTo prog globals env s (.cont env1)) :
    ExecTo prog globals env [s] (.cont env1) := exec_seq h exec_nil

private theorem bind_pure_ts {α : Type} (x : TSM α) : (x >>= pure) = x := by cases x <;> rfl

private theorem safe_of_arrGet_24 {xs : List Nat} {i v : Nat} (h : tsArrGet xs i = .ok v) (hlen : xs.length = 24) : i ≤ MAX_SAFE := by
  unfold tsArrGet at h; split at h <;> cases h; unfold MAX_SAFE; omega

private theorem all_i32_nil : ∀ x ∈ ([] : List Nat), x < I32_HALF := by intro x hx; cases hx

private theorem all_i32_of_all_decide (xs : List Nat) (h : xs.all (fun x => decide (x < I32_HALF)) = true) :
    ∀ x ∈ xs, x < I32_HALF := fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem all_i32_K256_HI : ∀ x ∈ Generated.Primitives.K256_HI, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_K256_LO : ∀ x ∈ Generated.Primitives.K256_LO, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_H256_HI : ∀ x ∈ Generated.Primitives.H256_HI, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_H256_LO : ∀ x ∈ Generated.Primitives.H256_LO, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_K512_3 : ∀ x ∈ Generated.Primitives.K512_3, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_K512_2 : ∀ x ∈ Generated.Primitives.K512_2, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_K512_1 : ∀ x ∈ Generated.Primitives.K512_1, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_K512_0 : ∀ x ∈ Generated.Primitives.K512_0, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_H512_3 : ∀ x ∈ Generated.Primitives.H512_3, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_H512_2 : ∀ x ∈ Generated.Primitives.H512_2, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_H512_1 : ∀ x ∈ Generated.Primitives.H512_1, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_H512_0 : ∀ x ∈ Generated.Primitives.H512_0, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_KECCAK_ROT_MASK : ∀ x ∈ Generated.Primitives.KECCAK_ROT_MASK, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_KECCAK_RC_3 : ∀ x ∈ Generated.Primitives.KECCAK_RC_3, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_KECCAK_RC_2 : ∀ x ∈ Generated.Primitives.KECCAK_RC_2, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_KECCAK_RC_1 : ∀ x ∈ Generated.Primitives.KECCAK_RC_1, x < I32_HALF := all_i32_of_all_decide _ (by decide)
private theorem all_i32_KECCAK_RC_0 : ∀ x ∈ Generated.Primitives.KECCAK_RC_0, x < I32_HALF := all_i32_of_all_decide _ (by decide)

private theorem tsForRange_inv_prop {α : Type} (P : α → Prop) {n : Nat} {init res : α} {f : α → Nat → TSM α}
    (h : tsForRange n init f = .ok res) (h0 : P init)
    (hstep : ∀ i s s1, i < n → P s → f s i = .ok s1 → P s1) : P res := by
  unfold tsForRange at h; split at h
  · have go : ∀ idx rem acc, idx + rem = n → P acc → tsForRangeGo f idx rem acc = .ok res → P res := by
      intro idx rem; induction rem generalizing idx with
      | zero => intro acc _ hp hgo; unfold tsForRangeGo at hgo; cases hgo; exact hp
      | succ rem ih =>
        intro acc hsum hp hgo; unfold tsForRangeGo at hgo
        rcases bind_ok_ts hgo with ⟨acc1, hs, hrest⟩
        exact ih (idx + 1) acc1 (by omega) (hstep idx acc acc1 (by omega) hp hs) hrest
    exact go 0 n init (by omega) h0 h
  · cases h

/-! ## 1. primToByteBig -/

theorem primToByteBig_runsTo (value len : Nat) (out : Bytes)
    (hts : Generated.Primitives.primToByteBig value len = .ok out) :
    RunsTo distProgram distGlobals "primToByteBig" [.big (Int.ofNat value), jsNumOfNat len] (.bytes out) := by
  unfold Generated.Primitives.primToByteBig at hts
  ts_step hts nums hmap
  apply runsTo_intro (f := fn_primToByteBig) rfl rfl
  dsimp only [fn_primToByteBig]
  refine exec_seq (exec_decl (eval_arr evalList_nil)) ?_
  refine exec_seq_forRange_tsMapRange
    (fun acc e => envLookup e "value" = some (.big (Int.ofNat value)) ∧
                  envLookup e "len" = some (jsNumOfNat len) ∧
                  envLookup e "out" = some (.arr (acc.map jsNumOfNat)))
    (by js_eval) hmap ⟨by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro i acc v e hi ⟨hv, hl, ho⟩ hstep
    ts_unwrap hstep
    apply Exists.intro; constructor
    · js_decl; js_push; exact exec_nil
    · exact ⟨by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  · intro eFin ⟨_, _, hout⟩
    js_ret

private theorem eval_primToByteBig {env e1 e2 v len out}
    (h1 : EvalTo distProgram distGlobals env e1 (.big (Int.ofNat v)))
    (h2 : EvalTo distProgram distGlobals env e2 (jsNumOfNat len))
    (hts : Generated.Primitives.primToByteBig v len = .ok out) :
    EvalTo distProgram distGlobals env (.call "primToByteBig" [e1, e2]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (primToByteBig_runsTo v len out hts)

/-! ## 2. sha256Pad -/

theorem sha256Pad_runsTo (msg out : Bytes)
    (hts : Generated.Primitives.sha256Pad msg = .ok out) :
    RunsTo distProgram distGlobals "sha256Pad" [.bytes msg] (.bytes out) := by
  unfold Generated.Primitives.sha256Pad at hts
  ts_step hts len1 hlen1
  ts_step hts t2 ht2; ts_step hts t3 ht3; ts_step hts padZero hpad
  ts_step hts len5 hlen5
  have hleneq : len5 = len1 := by rw [hlen1] at hlen5; cases hlen5; rfl
  subst hleneq; clear hlen5
  ts_unwrap hts
  apply runsTo_intro (f := fn_sha256Pad) rfl rfl
  dsimp only [fn_sha256Pad]
  js_decl; js_decl
  refine exec_seq_ret (exec_ret (eval_concat_ts ?_ (by assumption)))
  refine eval_arr (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons ?_ evalList_nil))))
  exact eval_call_fn (evalList_cons (by js_eval) (evalList_cons (eval_num 8) evalList_nil)) rfl (primToByteBig_runsTo _ 8 _ (by assumption))

/-! ## 3. sha256Compress (16-bit limbs) -/

private theorem sha256Compress_all_i32 {stHi stLo block out}
    (h : Generated.Primitives.sha256Compress stHi stLo block = .ok out) :
    (∀ x ∈ out.hi, x < I32_HALF) ∧ (∀ x ∈ out.lo, x < I32_HALF) := by
  unfold Generated.Primitives.sha256Compress at h
  rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨⟨outLo, outHi⟩, hloop, h⟩
  cases h
  have hinv := tsForRange_inv_prop (fun (p : List Nat × List Nat) => (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2, x < I32_HALF)) hloop ⟨all_i32_nil, all_i32_nil⟩ (by
    intro i ⟨lo, hi⟩ ⟨lo1, hi1⟩ _ ⟨hlo, hhi⟩ hst
    ts_unwrap hst
    exact ⟨i32_of_all_push hlo (by js_i32_lt), i32_of_all_push hhi (by js_i32_lt)⟩)
  exact ⟨hinv.2, hinv.1⟩

theorem sha256Compress_runsTo (stHi stLo : List Nat) (block : Bytes) (out : U64State)
    (hstHi : ∀ x ∈ stHi, x < I32_HALF) (hstLo : ∀ x ∈ stLo, x < I32_HALF)
    (hts : Generated.Primitives.sha256Compress stHi stLo block = .ok out) :
    RunsTo distProgram distGlobals "sha256Compress" [.arr (stHi.map jsNumOfNat), .arr (stLo.map jsNumOfNat), .bytes block] (encU64State out) := by
  unfold Generated.Primitives.sha256Compress at hts
  have _h1 := bind_ok_ts hts; clear hts; rcases _h1 with ⟨⟨wHi16, wLo16⟩, hw16, hts⟩
  have _h2 := bind_ok_ts hts; clear hts; rcases _h2 with ⟨⟨wLo64, wHi64⟩, hw64, hts⟩
  ts_step hts ah0 hah0; ts_step hts al0 hal0; ts_step hts bh0 hbh0; ts_step hts bl0 hbl0
  ts_step hts ch0 hch0; ts_step hts cl0 hcl0; ts_step hts dh0 hdh0; ts_step hts dl0 hdl0
  ts_step hts eh0 heh0; ts_step hts el0 hel0; ts_step hts fh0 hfh0; ts_step hts fl0 hfl0
  ts_step hts gh0 hgh0; ts_step hts gl0 hgl0; ts_step hts hh0 hhh0; ts_step hts hl0 hhl0
  have _h3 := bind_ok_ts hts; clear hts
  rcases _h3 with ⟨⟨hhF, hlF, ghF, glF, fhF, flF, elF, ehF, dhF, dlF, chF, clF, bhF, blF, alF, ahF⟩, h64, hts⟩
  have _h4 := bind_ok_ts hts; clear hts
  rcases _h4 with ⟨⟨outLoF, outHiF⟩, h8, hts⟩
  cases hts
  have hK256Hi := all_i32_K256_HI; have hK256Lo := all_i32_K256_LO
  apply runsTo_intro (f := fn_sha256Compress) rfl rfl
  dsimp only [fn_sha256Compress]
  refine exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) ?_)
  refine exec_seq_forRange_tsForRange
    (fun (p : List Nat × List Nat) e =>
      (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2, x < I32_HALF) ∧
      envLookup e "stHi" = some (.arr (stHi.map jsNumOfNat)) ∧ envLookup e "stLo" = some (.arr (stLo.map jsNumOfNat)) ∧
      envLookup e "block" = some (.bytes block) ∧ envLookup e "wHi" = some (.arr (p.1.map jsNumOfNat)) ∧
      envLookup e "wLo" = some (.arr (p.2.map jsNumOfNat)) ∧ envLookup e "K256_HI" = none ∧ envLookup e "K256_LO" = none)
    (eval_num 16) hw16 ⟨all_i32_nil, all_i32_nil, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none⟩ ?_ ?_
  · intro i ⟨wHi, wLo⟩ ⟨wHi1, wLo1⟩ e hi ⟨hwHi, hwLo, h1, h2, h3, h4, h5, hk1, hk2⟩ hstep
    dsimp only at hwHi hwLo h1 h2 h3 h4 h5
    ts_unwrap hstep
    refine ⟨_, by js_straight, i32_of_all_push hwHi (by js_i32_lt), i32_of_all_push hwLo (by js_i32_lt),
            by js_lookup, by js_lookup, by js_lookup,
            by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none⟩
  · intro e1 ⟨hwHi16, hwLo16, h1, h2, h3, h4, h5, hk1, hk2⟩
    refine exec_seq_forRange_tsForRange
      (fun (p : List Nat × List Nat) e =>
        (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2, x < I32_HALF) ∧
        envLookup e "stHi" = some (.arr (stHi.map jsNumOfNat)) ∧ envLookup e "stLo" = some (.arr (stLo.map jsNumOfNat)) ∧
        envLookup e "wLo" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "wHi" = some (.arr (p.2.map jsNumOfNat)) ∧ envLookup e "K256_HI" = none ∧ envLookup e "K256_LO" = none)
      (eval_num 48) hw64 ⟨hwLo16, hwHi16, h1, h2, h5, h4, hk1, hk2⟩ ?_ ?_
    · intro t ⟨wLo, wHi⟩ ⟨wLo1, wHi1⟩ e ht ⟨hwLo, hwHi, h1, h2, h3, h4, hk1, hk2⟩ hstep
      dsimp only at hwLo hwHi h1 h2 h3 h4
      ts_unwrap hstep; ts_dedup
      refine ⟨_, by js_straight, i32_of_all_push hwLo (by js_i32_lt), i32_of_all_push hwHi (by js_i32_lt),
              by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none⟩
    · intro e2 ⟨hwLo64, hwHi64, h1, h2, h3, h4, hk1, hk2⟩
      dsimp only at hwLo64 hwHi64 h1 h2 h3 h4
      js_straight
      refine exec_seq_forRange_tsForRange
        (fun (hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah) e =>
          hh < I32_HALF ∧ hl < I32_HALF ∧ gh < I32_HALF ∧ gl < I32_HALF ∧
          fh < I32_HALF ∧ fl < I32_HALF ∧ el < I32_HALF ∧ eh < I32_HALF ∧
          dh < I32_HALF ∧ dl < I32_HALF ∧ ch < I32_HALF ∧ cl < I32_HALF ∧
          bh < I32_HALF ∧ bl < I32_HALF ∧ al < I32_HALF ∧ ah < I32_HALF ∧
          envLookup e "stHi" = some (.arr (stHi.map jsNumOfNat)) ∧ envLookup e "stLo" = some (.arr (stLo.map jsNumOfNat)) ∧
          envLookup e "wLo" = some (.arr (wLo64.map jsNumOfNat)) ∧ envLookup e "wHi" = some (.arr (wHi64.map jsNumOfNat)) ∧
          envLookup e "hh" = some (jsNumOfNat hh) ∧ envLookup e "hl" = some (jsNumOfNat hl) ∧
          envLookup e "gh" = some (jsNumOfNat gh) ∧ envLookup e "gl" = some (jsNumOfNat gl) ∧
          envLookup e "fh" = some (jsNumOfNat fh) ∧ envLookup e "fl" = some (jsNumOfNat fl) ∧
          envLookup e "el" = some (jsNumOfNat el) ∧ envLookup e "eh" = some (jsNumOfNat eh) ∧
          envLookup e "dh" = some (jsNumOfNat dh) ∧ envLookup e "dl" = some (jsNumOfNat dl) ∧
          envLookup e "ch" = some (jsNumOfNat ch) ∧ envLookup e "cl" = some (jsNumOfNat cl) ∧
          envLookup e "bh" = some (jsNumOfNat bh) ∧ envLookup e "bl" = some (jsNumOfNat bl) ∧
          envLookup e "al" = some (jsNumOfNat al) ∧ envLookup e "ah" = some (jsNumOfNat ah) ∧ envLookup e "K256_HI" = none ∧ envLookup e "K256_LO" = none)
        (eval_num 64) h64
        ⟨i32_of_arrGet_all hhh0 hstHi, i32_of_arrGet_all hhl0 hstLo, i32_of_arrGet_all hgh0 hstHi, i32_of_arrGet_all hgl0 hstLo,
         i32_of_arrGet_all hfh0 hstHi, i32_of_arrGet_all hfl0 hstLo, i32_of_arrGet_all hel0 hstLo, i32_of_arrGet_all heh0 hstHi,
         i32_of_arrGet_all hdh0 hstHi, i32_of_arrGet_all hdl0 hstLo, i32_of_arrGet_all hch0 hstHi, i32_of_arrGet_all hcl0 hstLo,
         i32_of_arrGet_all hbh0 hstHi, i32_of_arrGet_all hbl0 hstLo, i32_of_arrGet_all hal0 hstLo, i32_of_arrGet_all hah0 hstHi,
         by js_lookup, by js_lookup, by js_lookup, by js_lookup,
         by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
         by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none⟩ ?_ ?_
      · intro t ⟨hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah⟩ ⟨hh1, hl1, gh1, gl1, fh1, fl1, el1, eh1, dh1, dl1, ch1, cl1, bh1, bl1, al1, ah1⟩ e ht inv hstep
        rcases inv with ⟨hhh, hhl, hgh, hgl, hfh, hfl, hel, heh, hdh, hdl, hch, hcl, hbh, hbl, hal, hah, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, hk1, hk2⟩
        ts_unwrap hstep
        refine ⟨_, by js_straight, hgh, hgl, hfh, hfl, heh, hel, by js_i32_lt, by js_i32_lt, hch, hcl, hbh, hbl, hah, hal, by js_i32_lt, by js_i32_lt,
                by js_lookup, by js_lookup, by js_lookup, by js_lookup,
                by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
                by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none⟩
      · intro e3 inv
        rcases inv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, _, _, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, _, _⟩
        refine exec_seq (exec_decl (eval_arr (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil)))))))))) ?_
        refine exec_seq (exec_decl (eval_arr (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil)))))))))) ?_
        refine exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) ?_)
        refine exec_seq_forRange_tsForRange
          (fun (p : List Nat × List Nat) e =>
            envLookup e "stHi" = some (.arr (stHi.map jsNumOfNat)) ∧ envLookup e "stLo" = some (.arr (stLo.map jsNumOfNat)) ∧
            envLookup e "addH" = some (.arr ([ahF, bhF, chF, dhF, ehF, fhF, ghF, hhF].map jsNumOfNat)) ∧
            envLookup e "addL" = some (.arr ([alF, blF, clF, dlF, elF, flF, glF, hlF].map jsNumOfNat)) ∧
            envLookup e "outLo" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "outHi" = some (.arr (p.2.map jsNumOfNat)))
          (eval_num 8) h8 ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
        · intro i ⟨oLo, oHi⟩ ⟨oLo1, oHi1⟩ e hi ⟨l1, l2, l3, l4, l5, l6⟩ hstep
          dsimp only at l1 l2 l3 l4 l5 l6
          ts_unwrap hstep
          refine ⟨_, by js_straight, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
                  by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
        · intro e4 ⟨_, _, _, _, l5, l6⟩
          refine exec_seq_ret (exec_ret (eval_obj (evalFields_cons (by js_eval) (evalFields_cons (by js_eval) evalFields_nil))))

/-! ## 4. sha256Core -/

theorem sha256Core_runsTo (msg out : Bytes)
    (hts : Generated.Primitives.sha256Core msg = .ok out) :
    RunsTo distProgram distGlobals "sha256Core" [.bytes msg] (.bytes out) := by
  unfold Generated.Primitives.sha256Core at hts
  ts_step hts pad hpad; ts_step hts len1 hlen1; ts_step hts blocks hblocks
  have _h1 := bind_ok_ts hts; clear hts; rcases _h1 with ⟨⟨stHiF, stLoF⟩, hloop, hts⟩
  ts_step hts chunks hchunks
  apply runsTo_intro (f := fn_sha256Core) rfl rfl
  dsimp only [fn_sha256Core]
  refine exec_seq (exec_decl (eval_call_fn (evalList_cons (by js_eval) evalList_nil) rfl (sha256Pad_runsTo msg pad hpad))) ?_
  js_straight
  refine exec_seq_forRange_tsForRange
    (fun (p : List Nat × List Nat) e =>
      (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2, x < I32_HALF) ∧
      envLookup e "p" = some (.bytes pad) ∧ envLookup e "stHi" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "stLo" = some (.arr (p.2.map jsNumOfNat)))
    (by js_eval) hloop ⟨all_i32_H256_HI, all_i32_H256_LO, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro k ⟨sHi, sLo⟩ ⟨sHi1, sLo1⟩ e hk ⟨hsHi, hsLo, hp, h1, h2⟩ hstep
    ts_step hstep t3 ht3; ts_step hstep t4 ht4; ts_step hstep t5 ht5; ts_step hstep sl hsl; ts_step hstep nxt hnxt
    cases hstep
    have heq : t4 = t3 := by rw [ht3] at ht4; cases ht4; rfl
    subst heq; clear ht4
    have hcomp := sha256Compress_runsTo sHi sLo sl nxt hsHi hsLo hnxt
    have hnxti := sha256Compress_all_i32 hnxt
    dsimp only at hsHi hsLo hp h1 h2
    apply Exists.intro; constructor
    · refine exec_seq (exec_decl (eval_call_fn (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil))) rfl hcomp)) ?_
      js_straight
    · exact ⟨hnxti.1, hnxti.2, by js_lookup, by js_lookup, by js_lookup⟩
  · intro e1 ⟨hsHiF, hsLoF, _, h1, h2⟩
    refine exec_seq (exec_decl (eval_arr evalList_nil)) ?_
    refine exec_seq_forRange_tsMapRange
      (fun acc e => envLookup e "stHi" = some (.arr (stHiF.map jsNumOfNat)) ∧ envLookup e "stLo" = some (.arr (stLoF.map jsNumOfNat)) ∧ envLookup e "chunks" = some (.arr (acc.map .bytes)))
      (eval_num 8) hchunks ⟨by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
    · intro i acc v e hi ⟨l1, l2, l3⟩ hstep
      ts_unwrap hstep
      refine ⟨_, by js_straight, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
    · intro e2 ⟨_, _, hc⟩
      js_ret

/-! ## 6. sha512Pad -/

theorem sha512Pad_runsTo (msg out : Bytes)
    (hts : Generated.Primitives.sha512Pad msg = .ok out) :
    RunsTo distProgram distGlobals "sha512Pad" [.bytes msg] (.bytes out) := by
  unfold Generated.Primitives.sha512Pad at hts
  ts_unwrap hts; ts_dedup
  apply runsTo_intro (f := fn_sha512Pad) rfl rfl
  dsimp only [fn_sha512Pad]
  js_straight_with [eval_primToByteBig]

private theorem eval_sha512Pad {env e1 msg out}
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes msg))
    (hts : Generated.Primitives.sha512Pad msg = .ok out) :
    EvalTo distProgram distGlobals env (.call "sha512Pad" [e1]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 evalList_nil) rfl (sha512Pad_runsTo msg out hts)

/-! ## 7. sha512Compress (16-bit limbs) -/

set_option maxRecDepth 2048 in
private theorem sha512Compress_all_i32 {st3 st2 st1 st0 block out}
    (h : Generated.Primitives.sha512Compress st3 st2 st1 st0 block = .ok out) :
    (∀ x ∈ out.l3, x < I32_HALF) ∧ (∀ x ∈ out.l2, x < I32_HALF) ∧ (∀ x ∈ out.l1, x < I32_HALF) ∧ (∀ x ∈ out.l0, x < I32_HALF) := by
  unfold Generated.Primitives.sha512Compress at h
  rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩;
  rcases bind_ok_ts h with ⟨⟨o0, o1, o2, o3⟩, hloop, h⟩
  cases h
  have hinv := tsForRange_inv_prop (fun (p : List Nat × List Nat × List Nat × List Nat) =>
    (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF))
    hloop ⟨all_i32_nil, all_i32_nil, all_i32_nil, all_i32_nil⟩ (by
      intro i ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ _ ⟨h0, h1, h2, h3⟩ hst
      ts_unwrap hst
      exact ⟨i32_of_all_push h0 (by js_i32_lt), i32_of_all_push h1 (by js_i32_lt), i32_of_all_push h2 (by js_i32_lt), i32_of_all_push h3 (by js_i32_lt)⟩)
  exact ⟨hinv.2.2.2, hinv.2.2.1, hinv.2.1, hinv.1⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem sha512Compress_runsTo (st3 st2 st1 st0 : List Nat) (block : Bytes) (out : U64Limbs)
    (hst3 : ∀ x ∈ st3, x < I32_HALF) (hst2 : ∀ x ∈ st2, x < I32_HALF)
    (hst1 : ∀ x ∈ st1, x < I32_HALF) (hst0 : ∀ x ∈ st0, x < I32_HALF)
    (hts : Generated.Primitives.sha512Compress st3 st2 st1 st0 block = .ok out) :
    RunsTo distProgram distGlobals "sha512Compress"
      [.arr (st3.map jsNumOfNat), .arr (st2.map jsNumOfNat), .arr (st1.map jsNumOfNat), .arr (st0.map jsNumOfNat), .bytes block]
      (encU64Limbs out) := by
  unfold Generated.Primitives.sha512Compress at hts
  have _h1 := bind_ok_ts hts; clear hts; rcases _h1 with ⟨⟨w3_16, w2_16, w1_16, w0_16⟩, hw16, hts⟩
  have _h2 := bind_ok_ts hts; clear hts; rcases _h2 with ⟨⟨w0_80, w1_80, w2_80, w3_80⟩, hw80, hts⟩
  ts_step hts a3_0 ha3_0; ts_step hts a2_0 ha2_0; ts_step hts a1_0 ha1_0; ts_step hts a0_0 ha0_0; ts_step hts b3_0 hb3_0; ts_step hts b2_0 hb2_0; ts_step hts b1_0 hb1_0; ts_step hts b0_0 hb0_0; ts_step hts c3_0 hc3_0; ts_step hts c2_0 hc2_0; ts_step hts c1_0 hc1_0; ts_step hts c0_0 hc0_0; ts_step hts d3_0 hd3_0; ts_step hts d2_0 hd2_0; ts_step hts d1_0 hd1_0; ts_step hts d0_0 hd0_0; ts_step hts e3_0 he3_0; ts_step hts e2_0 he2_0; ts_step hts e1_0 he1_0; ts_step hts e0_0 he0_0; ts_step hts f3_0 hf3_0; ts_step hts f2_0 hf2_0; ts_step hts f1_0 hf1_0; ts_step hts f0_0 hf0_0; ts_step hts g3_0 hg3_0; ts_step hts g2_0 hg2_0; ts_step hts g1_0 hg1_0; ts_step hts g0_0 hg0_0; ts_step hts h3_0 hh3_0; ts_step hts h2_0 hh2_0; ts_step hts h1_0 hh1_0; ts_step hts h0_0 hh0_0;
  have _h3 := bind_ok_ts hts; clear hts
  rcases _h3 with ⟨⟨h3F, h2F, h1F, h0F, g3F, g2F, g1F, g0F, f3F, f2F, f1F, f0F, e3F, e2F, e1F, e0F, d3F, d2F, d1F, d0F, c3F, c2F, c1F, c0F, b3F, b2F, b1F, b0F, a3F, a2F, a1F, a0F⟩, h80, hts⟩
  have _h4 := bind_ok_ts hts; clear hts
  rcases _h4 with ⟨⟨out0F, out1F, out2F, out3F⟩, h8, hts⟩
  cases hts
  have hK512_3 := all_i32_K512_3; have hK512_2 := all_i32_K512_2; have hK512_1 := all_i32_K512_1; have hK512_0 := all_i32_K512_0
  apply runsTo_intro (f := fn_sha512Compress) rfl rfl
  dsimp only [fn_sha512Compress]
  refine exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) ?_)))
  refine exec_seq_forRange_tsForRange
    (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
      (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF) ∧
      envLookup e "st3" = some (.arr (st3.map jsNumOfNat)) ∧ envLookup e "st2" = some (.arr (st2.map jsNumOfNat)) ∧
      envLookup e "st1" = some (.arr (st1.map jsNumOfNat)) ∧ envLookup e "st0" = some (.arr (st0.map jsNumOfNat)) ∧
      envLookup e "block" = some (.bytes block) ∧
      envLookup e "w3" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "w2" = some (.arr (p.2.1.map jsNumOfNat)) ∧
      envLookup e "w1" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "w0" = some (.arr (p.2.2.2.map jsNumOfNat)) ∧ envLookup e "K512_3" = none ∧ envLookup e "K512_2" = none ∧ envLookup e "K512_1" = none ∧ envLookup e "K512_0" = none)
    (eval_num 16) hw16
    ⟨all_i32_nil, all_i32_nil, all_i32_nil, all_i32_nil, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩ ?_ ?_
  · intro i ⟨w3, w2, w1, w0⟩ ⟨w3n, w2n, w1n, w0n⟩ e hi ⟨hw3, hw2, hw1, hw0, e1, e2, e3, e4, e5, e6, e7, e8, e9, hk3, hk2, hk1, hk0⟩ hstep
    dsimp only at hw3 hw2 hw1 hw0 e1 e2 e3 e4 e5 e6 e7 e8 e9
    ts_unwrap hstep
    refine ⟨_, by js_straight, i32_of_all_push hw3 (by js_i32_lt), i32_of_all_push hw2 (by js_i32_lt), i32_of_all_push hw1 (by js_i32_lt), i32_of_all_push hw0 (by js_i32_lt),
            by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
            by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
  · intro e1 ⟨hw3, hw2, hw1, hw0, l1, l2, l3, l4, _, l6, l7, l8, l9, hk3, hk2, hk1, hk0⟩
    refine exec_seq_forRange_tsForRange
      (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
        (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF) ∧
        envLookup e "st3" = some (.arr (st3.map jsNumOfNat)) ∧ envLookup e "st2" = some (.arr (st2.map jsNumOfNat)) ∧
        envLookup e "st1" = some (.arr (st1.map jsNumOfNat)) ∧ envLookup e "st0" = some (.arr (st0.map jsNumOfNat)) ∧
        envLookup e "w0" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "w1" = some (.arr (p.2.1.map jsNumOfNat)) ∧
        envLookup e "w2" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "w3" = some (.arr (p.2.2.2.map jsNumOfNat)) ∧ envLookup e "K512_3" = none ∧ envLookup e "K512_2" = none ∧ envLookup e "K512_1" = none ∧ envLookup e "K512_0" = none)
      (eval_num 64) hw80 ⟨hw0, hw1, hw2, hw3, l1, l2, l3, l4, l9, l8, l7, l6, hk3, hk2, hk1, hk0⟩ ?_ ?_
    · intro t ⟨w0, w1, w2, w3⟩ ⟨w0n, w1n, w2n, w3n⟩ e ht ⟨hw0, hw1, hw2, hw3, l1, l2, l3, l4, l5, l6, l7, l8, hk3, hk2, hk1, hk0⟩ hstep
      dsimp only at hw0 hw1 hw2 hw3 l1 l2 l3 l4 l5 l6 l7 l8
      ts_unwrap hstep; ts_dedup
      refine ⟨_, by js_straight, i32_of_all_push hw0 (by js_i32_lt), i32_of_all_push hw1 (by js_i32_lt), i32_of_all_push hw2 (by js_i32_lt), i32_of_all_push hw3 (by js_i32_lt),
              by js_lookup, by js_lookup, by js_lookup, by js_lookup,
              by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
    · intro e2 ⟨hw0, hw1, hw2, hw3, l1, l2, l3, l4, l5, l6, l7, l8, hk3, hk2, hk1, hk0⟩
      dsimp only at hw0 hw1 hw2 hw3 l1 l2 l3 l4 l5 l6 l7 l8
      js_straight
      refine exec_seq_forRange_tsForRange
        (fun (h3, h2, h1, h0, g3, g2, g1, g0, f3, f2, f1, f0, e3, e2, e1, e0, d3, d2, d1, d0, c3, c2, c1, c0, b3, b2, b1, b0, a3, a2, a1, a0) e =>
          h3 < I32_HALF ∧ h2 < I32_HALF ∧ h1 < I32_HALF ∧ h0 < I32_HALF ∧ g3 < I32_HALF ∧ g2 < I32_HALF ∧ g1 < I32_HALF ∧ g0 < I32_HALF ∧ f3 < I32_HALF ∧ f2 < I32_HALF ∧ f1 < I32_HALF ∧ f0 < I32_HALF ∧ e3 < I32_HALF ∧ e2 < I32_HALF ∧ e1 < I32_HALF ∧ e0 < I32_HALF ∧ d3 < I32_HALF ∧ d2 < I32_HALF ∧ d1 < I32_HALF ∧ d0 < I32_HALF ∧ c3 < I32_HALF ∧ c2 < I32_HALF ∧ c1 < I32_HALF ∧ c0 < I32_HALF ∧ b3 < I32_HALF ∧ b2 < I32_HALF ∧ b1 < I32_HALF ∧ b0 < I32_HALF ∧ a3 < I32_HALF ∧ a2 < I32_HALF ∧ a1 < I32_HALF ∧ a0 < I32_HALF ∧
          envLookup e "st3" = some (.arr (st3.map jsNumOfNat)) ∧ envLookup e "st2" = some (.arr (st2.map jsNumOfNat)) ∧
          envLookup e "st1" = some (.arr (st1.map jsNumOfNat)) ∧ envLookup e "st0" = some (.arr (st0.map jsNumOfNat)) ∧
          envLookup e "w0" = some (.arr (w0_80.map jsNumOfNat)) ∧ envLookup e "w1" = some (.arr (w1_80.map jsNumOfNat)) ∧
          envLookup e "w2" = some (.arr (w2_80.map jsNumOfNat)) ∧ envLookup e "w3" = some (.arr (w3_80.map jsNumOfNat)) ∧
          envLookup e "h3" = some (jsNumOfNat h3) ∧ envLookup e "h2" = some (jsNumOfNat h2) ∧ envLookup e "h1" = some (jsNumOfNat h1) ∧ envLookup e "h0" = some (jsNumOfNat h0) ∧ envLookup e "g3" = some (jsNumOfNat g3) ∧ envLookup e "g2" = some (jsNumOfNat g2) ∧ envLookup e "g1" = some (jsNumOfNat g1) ∧ envLookup e "g0" = some (jsNumOfNat g0) ∧ envLookup e "f3" = some (jsNumOfNat f3) ∧ envLookup e "f2" = some (jsNumOfNat f2) ∧ envLookup e "f1" = some (jsNumOfNat f1) ∧ envLookup e "f0" = some (jsNumOfNat f0) ∧ envLookup e "e3" = some (jsNumOfNat e3) ∧ envLookup e "e2" = some (jsNumOfNat e2) ∧ envLookup e "e1" = some (jsNumOfNat e1) ∧ envLookup e "e0" = some (jsNumOfNat e0) ∧ envLookup e "d3" = some (jsNumOfNat d3) ∧ envLookup e "d2" = some (jsNumOfNat d2) ∧ envLookup e "d1" = some (jsNumOfNat d1) ∧ envLookup e "d0" = some (jsNumOfNat d0) ∧ envLookup e "c3" = some (jsNumOfNat c3) ∧ envLookup e "c2" = some (jsNumOfNat c2) ∧ envLookup e "c1" = some (jsNumOfNat c1) ∧ envLookup e "c0" = some (jsNumOfNat c0) ∧ envLookup e "b3" = some (jsNumOfNat b3) ∧ envLookup e "b2" = some (jsNumOfNat b2) ∧ envLookup e "b1" = some (jsNumOfNat b1) ∧ envLookup e "b0" = some (jsNumOfNat b0) ∧ envLookup e "a3" = some (jsNumOfNat a3) ∧ envLookup e "a2" = some (jsNumOfNat a2) ∧ envLookup e "a1" = some (jsNumOfNat a1) ∧ envLookup e "a0" = some (jsNumOfNat a0) ∧ envLookup e "K512_3" = none ∧ envLookup e "K512_2" = none ∧ envLookup e "K512_1" = none ∧ envLookup e "K512_0" = none)
        (eval_num 80) h80
        ⟨i32_of_arrGet_all hh3_0 hst3, i32_of_arrGet_all hh2_0 hst2, i32_of_arrGet_all hh1_0 hst1, i32_of_arrGet_all hh0_0 hst0, i32_of_arrGet_all hg3_0 hst3, i32_of_arrGet_all hg2_0 hst2, i32_of_arrGet_all hg1_0 hst1, i32_of_arrGet_all hg0_0 hst0, i32_of_arrGet_all hf3_0 hst3, i32_of_arrGet_all hf2_0 hst2, i32_of_arrGet_all hf1_0 hst1, i32_of_arrGet_all hf0_0 hst0, i32_of_arrGet_all he3_0 hst3, i32_of_arrGet_all he2_0 hst2, i32_of_arrGet_all he1_0 hst1, i32_of_arrGet_all he0_0 hst0, i32_of_arrGet_all hd3_0 hst3, i32_of_arrGet_all hd2_0 hst2, i32_of_arrGet_all hd1_0 hst1, i32_of_arrGet_all hd0_0 hst0, i32_of_arrGet_all hc3_0 hst3, i32_of_arrGet_all hc2_0 hst2, i32_of_arrGet_all hc1_0 hst1, i32_of_arrGet_all hc0_0 hst0, i32_of_arrGet_all hb3_0 hst3, i32_of_arrGet_all hb2_0 hst2, i32_of_arrGet_all hb1_0 hst1, i32_of_arrGet_all hb0_0 hst0, i32_of_arrGet_all ha3_0 hst3, i32_of_arrGet_all ha2_0 hst2, i32_of_arrGet_all ha1_0 hst1, i32_of_arrGet_all ha0_0 hst0,
         by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩ ?_ ?_
      · intro t ⟨h3, h2, h1, h0, g3, g2, g1, g0, f3, f2, f1, f0, e3, e2, e1, e0, d3, d2, d1, d0, c3, c2, c1, c0, b3, b2, b1, b0, a3, a2, a1, a0⟩ ⟨h31, h21, h11, h01, g31, g21, g11, g01, f31, f21, f11, f01, e31, e21, e11, e01, d31, d21, d11, d01, c31, c21, c11, c01, b31, b21, b11, b01, a31, a21, a11, a01⟩ e ht inv hstep
        rcases inv with ⟨hh3, hh2, hh1, hh0, hg3, hg2, hg1, hg0, hf3, hf2, hf1, hf0, he3, he2, he1, he0, hd3, hd2, hd1, hd0, hc3, hc2, hc1, hc0, hb3, hb2, hb1, hb0, ha3, ha2, ha1, ha0, s1, s2, s3, s4, w_0, w_1, w_2, w_3, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14, ev15, ev16, ev17, ev18, ev19, ev20, ev21, ev22, ev23, ev24, ev25, ev26, ev27, ev28, ev29, ev30, ev31, hk3, hk2, hk1, hk0⟩
        ts_unwrap hstep
        refine ⟨_, by js_straight, hg3, hg2, hg1, hg0, hf3, hf2, hf1, hf0, he3, he2, he1, he0, by js_i32_lt, by js_i32_lt, by js_i32_lt, by js_i32_lt, hc3, hc2, hc1, hc0, hb3, hb2, hb1, hb0, ha3, ha2, ha1, ha0, by js_i32_lt, by js_i32_lt, by js_i32_lt, by js_i32_lt,
                by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
      · intro e3 inv
        rcases inv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s1, s2, s3, s4, _, _, _, _, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14, ev15, ev16, ev17, ev18, ev19, ev20, ev21, ev22, ev23, ev24, ev25, ev26, ev27, ev28, ev29, ev30, ev31, _, _, _, _⟩
        refine exec_seq (exec_decl (eval_arr (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil)))))))))) ?_
        refine exec_seq (exec_decl (eval_arr (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil)))))))))) ?_
        refine exec_seq (exec_decl (eval_arr (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil)))))))))) ?_
        refine exec_seq (exec_decl (eval_arr (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil)))))))))) ?_
        refine exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) ?_)))
        refine exec_seq_forRange_tsForRange
          (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
            envLookup e "st3" = some (.arr (st3.map jsNumOfNat)) ∧ envLookup e "st2" = some (.arr (st2.map jsNumOfNat)) ∧
            envLookup e "st1" = some (.arr (st1.map jsNumOfNat)) ∧ envLookup e "st0" = some (.arr (st0.map jsNumOfNat)) ∧
            envLookup e "add3" = some (.arr ([a3F, b3F, c3F, d3F, e3F, f3F, g3F, h3F].map jsNumOfNat)) ∧
            envLookup e "add2" = some (.arr ([a2F, b2F, c2F, d2F, e2F, f2F, g2F, h2F].map jsNumOfNat)) ∧
            envLookup e "add1" = some (.arr ([a1F, b1F, c1F, d1F, e1F, f1F, g1F, h1F].map jsNumOfNat)) ∧
            envLookup e "add0" = some (.arr ([a0F, b0F, c0F, d0F, e0F, f0F, g0F, h0F].map jsNumOfNat)) ∧
            envLookup e "out0" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "out1" = some (.arr (p.2.1.map jsNumOfNat)) ∧
            envLookup e "out2" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "out3" = some (.arr (p.2.2.2.map jsNumOfNat)))
          (eval_num 8) h8 ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
        · intro i ⟨o0, o1, o2, o3⟩ ⟨o0n, o1n, o2n, o3n⟩ e hi ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ hstep
          dsimp only at k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
          ts_unwrap hstep
          refine ⟨_, by js_straight, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
                  by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
        · intro e4 ⟨_, _, _, _, _, _, _, _, k9, k10, k11, k12⟩
          refine exec_seq_ret (exec_ret (eval_obj (evalFields_cons (by js_eval) (evalFields_cons (by js_eval) (evalFields_cons (by js_eval) (evalFields_cons (by js_eval) evalFields_nil))))))

/-! ## 8. sha512Core -/

theorem sha512Core_runsTo (msg out : Bytes)
    (hts : Generated.Primitives.sha512Core msg = .ok out) :
    RunsTo distProgram distGlobals "sha512Core" [.bytes msg] (.bytes out) := by
  unfold Generated.Primitives.sha512Core at hts
  ts_step hts pad hpad; ts_step hts len1 hlen1; ts_step hts blocks hblocks
  have _h1 := bind_ok_ts hts; clear hts; rcases _h1 with ⟨⟨st3F, st2F, st1F, st0F⟩, hloop, hts⟩
  ts_step hts chunks hchunks
  apply runsTo_intro (f := fn_sha512Core) rfl rfl
  dsimp only [fn_sha512Core]
  refine exec_seq (exec_decl (eval_call_fn (evalList_cons (by js_eval) evalList_nil) rfl (sha512Pad_runsTo msg pad hpad))) ?_
  js_straight
  refine exec_seq_forRange_tsForRange
    (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
      (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF) ∧
      envLookup e "p" = some (.bytes pad) ∧
      envLookup e "st3" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "st2" = some (.arr (p.2.1.map jsNumOfNat)) ∧
      envLookup e "st1" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "st0" = some (.arr (p.2.2.2.map jsNumOfNat)))
    (by js_eval) hloop
    ⟨all_i32_H512_3, all_i32_H512_2, all_i32_H512_1, all_i32_H512_0, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro k ⟨s3, s2, s1, s0⟩ ⟨s3n, s2n, s1n, s0n⟩ e hk ⟨hs3, hs2, hs1, hs0, hp, h1, h2, h3, h4⟩ hstep
    ts_step hstep t3 ht3; ts_step hstep t4 ht4; ts_step hstep t5 ht5; ts_step hstep sl hsl; ts_step hstep nxt hnxt
    cases hstep
    have heq : t4 = t3 := by rw [ht3] at ht4; cases ht4; rfl
    subst heq; clear ht4
    have hcomp := sha512Compress_runsTo s3 s2 s1 s0 sl nxt hs3 hs2 hs1 hs0 hnxt
    have hnxti := sha512Compress_all_i32 hnxt
    dsimp only at hs3 hs2 hs1 hs0 hp h1 h2 h3 h4
    apply Exists.intro; constructor
    · refine exec_seq (exec_decl (eval_call_fn (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil))))) rfl hcomp)) ?_
      js_straight
    · exact ⟨hnxti.1, hnxti.2.1, hnxti.2.2.1, hnxti.2.2.2, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro e1 ⟨_, _, _, _, _, h1, h2, h3, h4⟩
    refine exec_seq (exec_decl (eval_arr evalList_nil)) ?_
    refine exec_seq_forRange_tsMapRange
      (fun acc e => envLookup e "st3" = some (.arr (st3F.map jsNumOfNat)) ∧ envLookup e "st2" = some (.arr (st2F.map jsNumOfNat)) ∧
                    envLookup e "st1" = some (.arr (st1F.map jsNumOfNat)) ∧ envLookup e "st0" = some (.arr (st0F.map jsNumOfNat)) ∧
                    envLookup e "chunks" = some (.arr (acc.map .bytes)))
      (eval_num 8) hchunks ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
    · intro i acc v e hi ⟨l1, l2, l3, l4, l5⟩ hstep
      ts_unwrap hstep
      refine ⟨_, by js_straight, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
    · intro e2 ⟨_, _, _, _, hc⟩
      js_ret

/-! ## 9. keccakRound (16-bit limbs) -/

private theorem keccakRound_all_i32 {l3 l2 l1 l0 r out}
    (h : Generated.Primitives.keccakRound l3 l2 l1 l0 r = .ok out) :
    (∀ x ∈ out.l3, x < I32_HALF) ∧ (∀ x ∈ out.l2, x < I32_HALF) ∧ (∀ x ∈ out.l1, x < I32_HALF) ∧ (∀ x ∈ out.l0, x < I32_HALF) := by
  unfold Generated.Primitives.keccakRound at h
  rcases bind_ok_ts h with ⟨_, _, h⟩; rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨⟨b3, b2, b1, b0⟩, hb, h⟩
  rcases bind_ok_ts h with ⟨⟨n3, n2, n1, n0⟩, hn, h⟩
  cases h
  have hRC3 := all_i32_KECCAK_RC_3; have hRC2 := all_i32_KECCAK_RC_2; have hRC1 := all_i32_KECCAK_RC_1; have hRC0 := all_i32_KECCAK_RC_0
  have hb_i32 := tsForRange_inv_prop (fun (p : List Nat × List Nat × List Nat × List Nat) =>
    (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF))
    hb ⟨all_i32_nil, all_i32_nil, all_i32_nil, all_i32_nil⟩ (by
      intro i ⟨a3, a2, a1, a0⟩ ⟨c3, c2, c1, c0⟩ _ ⟨h3, h2, h1, h0⟩ hst
      dsimp only at h3 h2 h1 h0
      repeat (rcases bind_ok_ts hst with ⟨_, _, hst⟩)
      split at hst
      · simp only [pure, Except.pure, bind, Except.bind] at hst; ts_unwrap hst; try (cases hst); try dsimp only
        exact ⟨i32_of_all_push h3 (by js_i32_lt), i32_of_all_push h2 (by js_i32_lt), i32_of_all_push h1 (by js_i32_lt), i32_of_all_push h0 (by js_i32_lt)⟩
      · split at hst
        · simp only [pure, Except.pure, bind, Except.bind] at hst; ts_unwrap hst; try (cases hst); try dsimp only
          exact ⟨i32_of_all_push h3 (by js_i32_lt), i32_of_all_push h2 (by js_i32_lt), i32_of_all_push h1 (by js_i32_lt), i32_of_all_push h0 (by js_i32_lt)⟩
        · split at hst
          · simp only [pure, Except.pure, bind, Except.bind] at hst; ts_unwrap hst; try (cases hst); try dsimp only
            exact ⟨i32_of_all_push h3 (by js_i32_lt), i32_of_all_push h2 (by js_i32_lt), i32_of_all_push h1 (by js_i32_lt), i32_of_all_push h0 (by js_i32_lt)⟩
          · simp only [pure, Except.pure, bind, Except.bind] at hst; ts_unwrap hst; try (cases hst); try dsimp only
            exact ⟨i32_of_all_push h3 (by js_i32_lt), i32_of_all_push h2 (by js_i32_lt), i32_of_all_push h1 (by js_i32_lt), i32_of_all_push h0 (by js_i32_lt)⟩)
  rcases hb_i32 with ⟨hb3, hb2, hb1, hb0⟩; dsimp only at hb3 hb2 hb1 hb0
  exact tsForRange_inv_prop (fun (p : List Nat × List Nat × List Nat × List Nat) =>
    (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF))
    hn ⟨all_i32_nil, all_i32_nil, all_i32_nil, all_i32_nil⟩ (by
      intro i ⟨a3, a2, a1, a0⟩ ⟨c3, c2, c1, c0⟩ _ ⟨h3, h2, h1, h0⟩ hst
      dsimp only at h3 h2 h1 h0; ts_unwrap hst
      split at hst
      · simp only [pure, Except.pure, bind, Except.bind] at hst; ts_unwrap hst; try (cases hst); try dsimp only
        exact ⟨i32_of_all_push h3 (by js_i32_lt), i32_of_all_push h2 (by js_i32_lt), i32_of_all_push h1 (by js_i32_lt), i32_of_all_push h0 (by js_i32_lt)⟩
      · simp only [pure, Except.pure, bind, Except.bind] at hst; try (cases hst); try dsimp only
        exact ⟨i32_of_all_push h3 (by js_i32_lt), i32_of_all_push h2 (by js_i32_lt), i32_of_all_push h1 (by js_i32_lt), i32_of_all_push h0 (by js_i32_lt)⟩)

set_option maxHeartbeats 600000 in
theorem keccakRound_runsTo (l3 l2 l1 l0 : List Nat) (r : Nat) (out : U64Limbs)
    (hl3 : ∀ x ∈ l3, x < I32_HALF) (hl2 : ∀ x ∈ l2, x < I32_HALF)
    (hl1 : ∀ x ∈ l1, x < I32_HALF) (hl0 : ∀ x ∈ l0, x < I32_HALF)
    (hts : Generated.Primitives.keccakRound l3 l2 l1 l0 r = .ok out) :
    RunsTo distProgram distGlobals "keccakRound"
      [.arr (l3.map jsNumOfNat), .arr (l2.map jsNumOfNat), .arr (l1.map jsNumOfNat), .arr (l0.map jsNumOfNat), jsNumOfNat r]
      (encU64Limbs out) := by
  unfold Generated.Primitives.keccakRound at hts
  have _h1 := bind_ok_ts hts; clear hts; rcases _h1 with ⟨⟨c3F, c2F, c1F, c0F⟩, hC, hts⟩
  have _h2 := bind_ok_ts hts; clear hts; rcases _h2 with ⟨⟨d3F, d2F, d1F, d0F⟩, hD, hts⟩
  have _h3 := bind_ok_ts hts; clear hts; rcases _h3 with ⟨⟨b3F, b2F, b1F, b0F⟩, hB, hts⟩
  have _h4 := bind_ok_ts hts; clear hts; rcases _h4 with ⟨⟨n3F, n2F, n1F, n0F⟩, hN, hts⟩
  cases hts
  have hMask := all_i32_KECCAK_ROT_MASK
  have hRC3 := all_i32_KECCAK_RC_3; have hRC2 := all_i32_KECCAK_RC_2; have hRC1 := all_i32_KECCAK_RC_1; have hRC0 := all_i32_KECCAK_RC_0
  apply runsTo_intro (f := fn_keccakRound) rfl rfl
  dsimp only [fn_keccakRound]
  refine exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) ?_)))
  -- Loop 1: C
  refine exec_seq_forRange_tsForRange
    (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
      (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF) ∧
      envLookup e "l3" = some (.arr (l3.map jsNumOfNat)) ∧ envLookup e "l2" = some (.arr (l2.map jsNumOfNat)) ∧
      envLookup e "l1" = some (.arr (l1.map jsNumOfNat)) ∧ envLookup e "l0" = some (.arr (l0.map jsNumOfNat)) ∧
      envLookup e "r" = some (jsNumOfNat r) ∧
      envLookup e "c3" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "c2" = some (.arr (p.2.1.map jsNumOfNat)) ∧
      envLookup e "c1" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "c0" = some (.arr (p.2.2.2.map jsNumOfNat)) ∧ envLookup e "KECCAK_ROT_Q" = none ∧ envLookup e "KECCAK_ROT_S" = none ∧ envLookup e "KECCAK_ROT_RS" = none ∧ envLookup e "KECCAK_ROT_MASK" = none ∧ envLookup e "KECCAK_RC_3" = none ∧ envLookup e "KECCAK_RC_2" = none ∧ envLookup e "KECCAK_RC_1" = none ∧ envLookup e "KECCAK_RC_0" = none)
    (eval_num 5) hC
    ⟨all_i32_nil, all_i32_nil, all_i32_nil, all_i32_nil, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩ ?_ ?_
  · intro x ⟨c3, c2, c1, c0⟩ ⟨c3n, c2n, c1n, c0n⟩ e hx ⟨hc3, hc2, hc1, hc0, e1, e2, e3, e4, e5, e6, e7, e8, e9, kn1, kn2, kn3, kn4, kn5, kn6, kn7, kn8⟩ hstep
    dsimp only at hc3 hc2 hc1 hc0 e1 e2 e3 e4 e5 e6 e7 e8 e9
    ts_unwrap hstep; ts_dedup
    refine ⟨_, by js_straight, i32_of_all_push hc3 (by js_i32_lt), i32_of_all_push hc2 (by js_i32_lt), i32_of_all_push hc1 (by js_i32_lt), i32_of_all_push hc0 (by js_i32_lt),
            by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
            by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
  · intro e1 ⟨hc3F, hc2F, hc1F, hc0F, e1_1, e1_2, e1_3, e1_4, e1_5, e1_6, e1_7, e1_8, e1_9, kn1, kn2, kn3, kn4, kn5, kn6, kn7, kn8⟩
    dsimp only at hc3F hc2F hc1F hc0F e1_1 e1_2 e1_3 e1_4 e1_5 e1_6 e1_7 e1_8 e1_9
    refine exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) ?_)))
    -- Loop 2: D
    refine exec_seq_forRange_tsForRange
      (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
        (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF) ∧
        envLookup e "l3" = some (.arr (l3.map jsNumOfNat)) ∧ envLookup e "l2" = some (.arr (l2.map jsNumOfNat)) ∧
        envLookup e "l1" = some (.arr (l1.map jsNumOfNat)) ∧ envLookup e "l0" = some (.arr (l0.map jsNumOfNat)) ∧
        envLookup e "r" = some (jsNumOfNat r) ∧
        envLookup e "c3" = some (.arr (c3F.map jsNumOfNat)) ∧ envLookup e "c2" = some (.arr (c2F.map jsNumOfNat)) ∧
        envLookup e "c1" = some (.arr (c1F.map jsNumOfNat)) ∧ envLookup e "c0" = some (.arr (c0F.map jsNumOfNat)) ∧
        envLookup e "d3" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "d2" = some (.arr (p.2.1.map jsNumOfNat)) ∧
        envLookup e "d1" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "d0" = some (.arr (p.2.2.2.map jsNumOfNat)) ∧ envLookup e "KECCAK_ROT_Q" = none ∧ envLookup e "KECCAK_ROT_S" = none ∧ envLookup e "KECCAK_ROT_RS" = none ∧ envLookup e "KECCAK_ROT_MASK" = none ∧ envLookup e "KECCAK_RC_3" = none ∧ envLookup e "KECCAK_RC_2" = none ∧ envLookup e "KECCAK_RC_1" = none ∧ envLookup e "KECCAK_RC_0" = none)
      (eval_num 5) hD
      ⟨all_i32_nil, all_i32_nil, all_i32_nil, all_i32_nil, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩ ?_ ?_
    · intro x ⟨d3, d2, d1, d0⟩ ⟨d3n, d2n, d1n, d0n⟩ e hx ⟨hd3, hd2, hd1, hd0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, kn1, kn2, kn3, kn4, kn5, kn6, kn7, kn8⟩ hstep
      dsimp only at hd3 hd2 hd1 hd0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
      ts_unwrap hstep; ts_dedup
      refine ⟨_, by js_straight, i32_of_all_push hd3 (by js_i32_lt), i32_of_all_push hd2 (by js_i32_lt), i32_of_all_push hd1 (by js_i32_lt), i32_of_all_push hd0 (by js_i32_lt),
              by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
              by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
    · intro e2 ⟨hd3F, hd2F, hd1F, hd0F, e2_1, e2_2, e2_3, e2_4, e2_5, _, _, _, _, e2_10, e2_11, e2_12, e2_13, kn1, kn2, kn3, kn4, kn5, kn6, kn7, kn8⟩
      dsimp only at hd3F hd2F hd1F hd0F e2_1 e2_2 e2_3 e2_4 e2_5 e2_10 e2_11 e2_12 e2_13
      refine exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) ?_)))
      -- Loop 3: B (Rho + Pi)
      refine exec_seq_forRange_tsForRange
        (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
          (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF) ∧
          envLookup e "l3" = some (.arr (l3.map jsNumOfNat)) ∧ envLookup e "l2" = some (.arr (l2.map jsNumOfNat)) ∧
          envLookup e "l1" = some (.arr (l1.map jsNumOfNat)) ∧ envLookup e "l0" = some (.arr (l0.map jsNumOfNat)) ∧
          envLookup e "r" = some (jsNumOfNat r) ∧
          envLookup e "d3" = some (.arr (d3F.map jsNumOfNat)) ∧ envLookup e "d2" = some (.arr (d2F.map jsNumOfNat)) ∧
          envLookup e "d1" = some (.arr (d1F.map jsNumOfNat)) ∧ envLookup e "d0" = some (.arr (d0F.map jsNumOfNat)) ∧
          envLookup e "b3" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "b2" = some (.arr (p.2.1.map jsNumOfNat)) ∧
          envLookup e "b1" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "b0" = some (.arr (p.2.2.2.map jsNumOfNat)) ∧ envLookup e "KECCAK_ROT_Q" = none ∧ envLookup e "KECCAK_ROT_S" = none ∧ envLookup e "KECCAK_ROT_RS" = none ∧ envLookup e "KECCAK_ROT_MASK" = none ∧ envLookup e "KECCAK_RC_3" = none ∧ envLookup e "KECCAK_RC_2" = none ∧ envLookup e "KECCAK_RC_1" = none ∧ envLookup e "KECCAK_RC_0" = none)
        (eval_num 25) hB
        ⟨all_i32_nil, all_i32_nil, all_i32_nil, all_i32_nil, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩ ?_ ?_
      · intro i ⟨b3, b2, b1, b0⟩ ⟨b3n, b2n, b1n, b0n⟩ e hi ⟨hb3, hb2, hb1, hb0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, kn1, kn2, kn3, kn4, kn5, kn6, kn7, kn8⟩ hstep
        dsimp only at hb3 hb2 hb1 hb0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
        ts_step hstep vx hvx; ts_step hstep vy hvy; ts_step hstep vt1 hvt1; ts_step hstep vt2 hvt2; ts_step hstep vt3 hvt3; ts_step hstep vt4 hvt4; ts_step hstep vsrc hvsrc
        ts_step hstep vcol hvcol
        ts_step hstep vl3 hvl3; ts_step hstep vd3 hvd3; ts_step hstep vt3x hvt3x
        ts_step hstep vl2 hvl2; ts_step hstep vd2 hvd2; ts_step hstep vt2x hvt2x
        ts_step hstep vl1 hvl1; ts_step hstep vd1 hvd1; ts_step hstep vt1x hvt1x
        ts_step hstep vl0 hvl0; ts_step hstep vd0 hvd0; ts_step hstep vt0x hvt0x
        ts_step hstep vq hvq; ts_step hstep vs hvs; ts_step hstep vrs hvrs; ts_step hstep vmask hvmask
        have hvq_safe : vq ≤ MAX_SAFE := by
          have hq32 := i32_of_arrGet_all hvq (all_i32_of_all_decide _ (by decide))
          unfold MAX_SAFE I32_HALF at *; omega
        by_cases hq1 : vq = 1
        · subst hq1; simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hstep; ts_unwrap hstep; try (cases hstep); try dsimp only
          apply Exists.intro; constructor
          · js_straight
            refine exec_seq (exec_if_true (by rw [show true = (1 == 1) by decide]; js_eval) (by js_straight)) (by js_straight)
          · exact ⟨i32_of_all_push hb3 (by js_i32_lt), i32_of_all_push hb2 (by js_i32_lt), i32_of_all_push hb1 (by js_i32_lt), i32_of_all_push hb0 (by js_i32_lt),
                   by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
                   by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
        · simp only [beq_iff_eq, hq1, ↓reduceIte] at hstep
          by_cases hq2 : vq = 2
          · subst hq2; simp only [↓reduceIte, pure, Except.pure, bind, Except.bind] at hstep; ts_unwrap hstep; try (cases hstep); try dsimp only
            apply Exists.intro; constructor
            · js_straight
              refine exec_seq (exec_if_false (by rw [show false = (2 == 1) by decide]; js_eval) (exec_single (exec_if_true (by rw [show true = (2 == 2) by decide]; js_eval) (by js_straight)))) (by js_straight)
            · exact ⟨i32_of_all_push hb3 (by js_i32_lt), i32_of_all_push hb2 (by js_i32_lt), i32_of_all_push hb1 (by js_i32_lt), i32_of_all_push hb0 (by js_i32_lt),
                     by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
                     by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
          · simp only [hq2, ↓reduceIte] at hstep
            by_cases hq3 : vq = 3
            · subst hq3; simp only [↓reduceIte, pure, Except.pure, bind, Except.bind] at hstep; ts_unwrap hstep; try (cases hstep); try dsimp only
              apply Exists.intro; constructor
              · js_straight
                refine exec_seq (exec_if_false (by rw [show false = (3 == 1) by decide]; js_eval) (exec_single (exec_if_false (by rw [show false = (3 == 2) by decide]; js_eval) (exec_single (exec_if_true (by rw [show true = (3 == 3) by decide]; js_eval) (by js_straight)))))) (by js_straight)
              · exact ⟨i32_of_all_push hb3 (by js_i32_lt), i32_of_all_push hb2 (by js_i32_lt), i32_of_all_push hb1 (by js_i32_lt), i32_of_all_push hb0 (by js_i32_lt),
                       by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
                       by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
            · simp only [hq3, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hstep; ts_unwrap hstep; try (cases hstep); try dsimp only
              apply Exists.intro; constructor
              · js_straight
                refine exec_seq (exec_if_false (by rw [show false = (vq == 1) by simp [hq1]]; js_eval) (exec_single (exec_if_false (by rw [show false = (vq == 2) by simp [hq2]]; js_eval) (exec_single (exec_if_false (by rw [show false = (vq == 3) by simp [hq3]]; js_eval) exec_nil))))) (by js_straight)
              · exact ⟨i32_of_all_push hb3 (by js_i32_lt), i32_of_all_push hb2 (by js_i32_lt), i32_of_all_push hb1 (by js_i32_lt), i32_of_all_push hb0 (by js_i32_lt),
                       by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
                       by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
      · intro e3 ⟨hb3F, hb2F, hb1F, hb0F, _, _, _, _, e3_5, _, _, _, _, e3_10, e3_11, e3_12, e3_13, _, _, _, _, kn5, kn6, kn7, kn8⟩
        dsimp only at hb3F hb2F hb1F hb0F e3_5 e3_10 e3_11 e3_12 e3_13
        refine exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) ?_)))
        -- Loop 4: N (Chi + Iota)
        refine exec_seq_forRange_tsForRange
          (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
            envLookup e "r" = some (jsNumOfNat r) ∧
            envLookup e "b3" = some (.arr (b3F.map jsNumOfNat)) ∧ envLookup e "b2" = some (.arr (b2F.map jsNumOfNat)) ∧
            envLookup e "b1" = some (.arr (b1F.map jsNumOfNat)) ∧ envLookup e "b0" = some (.arr (b0F.map jsNumOfNat)) ∧
            envLookup e "n3" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "n2" = some (.arr (p.2.1.map jsNumOfNat)) ∧
            envLookup e "n1" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "n0" = some (.arr (p.2.2.2.map jsNumOfNat)) ∧ envLookup e "KECCAK_RC_3" = none ∧ envLookup e "KECCAK_RC_2" = none ∧ envLookup e "KECCAK_RC_1" = none ∧ envLookup e "KECCAK_RC_0" = none)
          (eval_num 25) hN
          ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩ ?_ ?_
        · intro i ⟨n3, n2, n1, n0⟩ ⟨n3n, n2n, n1n, n0n⟩ e hi ⟨er, eb3, eb2, eb1, eb0, en3, en2, en1, en0, kn5, kn6, kn7, kn8⟩ hstep
          dsimp only at er eb3 eb2 eb1 eb0 en3 en2 en1 en0
          ts_unwrap hstep
          by_cases hi0 : i = 0
          · simp only [hi0, beq_self_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hstep
            ts_unwrap hstep; try (cases hstep); try dsimp only
            apply Exists.intro; constructor
            · have hr_safe : r ≤ MAX_SAFE := safe_of_arrGet_24 (by assumption) rfl
              js_straight; exact exec_single (exec_if_true (by rw [show true = (i == 0) by simp [hi0]]; js_eval) (by js_straight))
            · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
                     by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
          · simp only [beq_iff_eq, hi0, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hstep; try (cases hstep); try dsimp only
            apply Exists.intro; constructor
            · js_straight; exact exec_single (exec_if_false (by rw [show false = (i == 0) by simp [hi0]]; js_eval) (by js_straight))
            · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
                     by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
        · intro e4 ⟨_, _, _, _, _, en3, en2, en1, en0, _, _, _, _⟩
          refine exec_seq_ret (exec_ret (eval_obj (evalFields_cons (by js_eval) (evalFields_cons (by js_eval) (evalFields_cons (by js_eval) (evalFields_cons (by js_eval) evalFields_nil))))))

/-! ## 10. keccakPermute -/

private theorem keccakPermute_all_i32 {a3 a2 a1 a0 out}
    (ha3 : ∀ x ∈ a3, x < I32_HALF) (ha2 : ∀ x ∈ a2, x < I32_HALF)
    (ha1 : ∀ x ∈ a1, x < I32_HALF) (ha0 : ∀ x ∈ a0, x < I32_HALF)
    (h : Generated.Primitives.keccakPermute a3 a2 a1 a0 = .ok out) :
    (∀ x ∈ out.l3, x < I32_HALF) ∧ (∀ x ∈ out.l2, x < I32_HALF) ∧ (∀ x ∈ out.l1, x < I32_HALF) ∧ (∀ x ∈ out.l0, x < I32_HALF) := by
  unfold Generated.Primitives.keccakPermute at h
  rcases bind_ok_ts h with ⟨⟨r3, r2, r1, r0⟩, hloop, h⟩
  cases h
  exact tsForRange_inv_prop (fun (p : List Nat × List Nat × List Nat × List Nat) =>
    (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF))
    hloop ⟨ha3, ha2, ha1, ha0⟩ (by
      intro r ⟨l3, l2, l1, l0⟩ ⟨l3n, l2n, l1n, l0n⟩ _ _ hst
      rcases bind_ok_ts hst with ⟨nxt, hkr, hst⟩; cases hst
      exact keccakRound_all_i32 hkr)

theorem keccakPermute_runsTo (a3 a2 a1 a0 : List Nat) (out : U64Limbs)
    (ha3 : ∀ x ∈ a3, x < I32_HALF) (ha2 : ∀ x ∈ a2, x < I32_HALF)
    (ha1 : ∀ x ∈ a1, x < I32_HALF) (ha0 : ∀ x ∈ a0, x < I32_HALF)
    (hts : Generated.Primitives.keccakPermute a3 a2 a1 a0 = .ok out) :
    RunsTo distProgram distGlobals "keccakPermute"
      [.arr (a3.map jsNumOfNat), .arr (a2.map jsNumOfNat), .arr (a1.map jsNumOfNat), .arr (a0.map jsNumOfNat)]
      (encU64Limbs out) := by
  unfold Generated.Primitives.keccakPermute at hts
  have _h1 := bind_ok_ts hts; clear hts; rcases _h1 with ⟨⟨r3, r2, r1, r0⟩, hloop, hts⟩
  cases hts
  apply runsTo_intro (f := fn_keccakPermute) rfl rfl
  dsimp only [fn_keccakPermute]
  js_straight
  refine exec_seq_forRange_tsForRange
    (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
      (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF) ∧
      envLookup e "l3" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "l2" = some (.arr (p.2.1.map jsNumOfNat)) ∧
      envLookup e "l1" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "l0" = some (.arr (p.2.2.2.map jsNumOfNat)))
    (eval_num 24) hloop ⟨ha3, ha2, ha1, ha0, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro r ⟨l3, l2, l1, l0⟩ ⟨l3n, l2n, l1n, l0n⟩ e hr ⟨h3, h2, h1, h0, e1, e2, e3, e4⟩ hstep
    dsimp only at h3 h2 h1 h0 e1 e2 e3 e4
    ts_step hstep nxt hnxt; cases hstep
    have hkr := keccakRound_runsTo l3 l2 l1 l0 r nxt h3 h2 h1 h0 hnxt
    have hkri := keccakRound_all_i32 hnxt
    apply Exists.intro; constructor
    · refine exec_seq (exec_decl (eval_call_fn (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil))))) rfl hkr)) ?_
      js_straight
    · exact ⟨hkri.1, hkri.2.1, hkri.2.2.1, hkri.2.2.2, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro e1 ⟨_, _, _, _, e1_1, e1_2, e1_3, e1_4⟩
    refine exec_seq_ret (exec_ret (eval_obj (evalFields_cons (by js_eval) (evalFields_cons (by js_eval) (evalFields_cons (by js_eval) (evalFields_cons (by js_eval) evalFields_nil))))))

/-! ## 11. keccakAbsorbBlock -/

private theorem keccakAbsorbBlock_all_i32 {l3 l2 l1 l0 block out}
    (hl3 : ∀ x ∈ l3, x < I32_HALF) (hl2 : ∀ x ∈ l2, x < I32_HALF)
    (hl1 : ∀ x ∈ l1, x < I32_HALF) (hl0 : ∀ x ∈ l0, x < I32_HALF)
    (h : Generated.Primitives.keccakAbsorbBlock l3 l2 l1 l0 block = .ok out) :
    (∀ x ∈ out.l3, x < I32_HALF) ∧ (∀ x ∈ out.l2, x < I32_HALF) ∧ (∀ x ∈ out.l1, x < I32_HALF) ∧ (∀ x ∈ out.l0, x < I32_HALF) := by
  unfold Generated.Primitives.keccakAbsorbBlock at h
  rcases bind_ok_ts h with ⟨⟨x0, x1, x2, x3⟩, hloop, h⟩
  have hx := tsForRange_inv_prop (fun (p : List Nat × List Nat × List Nat × List Nat) =>
    (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF))
    hloop ⟨all_i32_nil, all_i32_nil, all_i32_nil, all_i32_nil⟩ (by
      intro lane ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ _ ⟨h0, h1, h2, h3⟩ hst
      dsimp only at h0 h1 h2 h3
      by_cases h17 : lane < 17
      · simp only [h17, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hst; ts_unwrap hst; try (cases hst); try dsimp only
        exact ⟨i32_of_all_push h0 (by js_i32_lt), i32_of_all_push h1 (by js_i32_lt), i32_of_all_push h2 (by js_i32_lt), i32_of_all_push h3 (by js_i32_lt)⟩
      · simp only [h17, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hst; ts_unwrap hst; try (cases hst); try dsimp only
        exact ⟨i32_of_all_push h0 (by js_i32_lt), i32_of_all_push h1 (by js_i32_lt), i32_of_all_push h2 (by js_i32_lt), i32_of_all_push h3 (by js_i32_lt)⟩)
  exact keccakPermute_all_i32 hx.2.2.2 hx.2.2.1 hx.2.1 hx.1 h

theorem keccakAbsorbBlock_runsTo (l3 l2 l1 l0 : List Nat) (block : Bytes) (out : U64Limbs)
    (hl3 : ∀ x ∈ l3, x < I32_HALF) (hl2 : ∀ x ∈ l2, x < I32_HALF)
    (hl1 : ∀ x ∈ l1, x < I32_HALF) (hl0 : ∀ x ∈ l0, x < I32_HALF)
    (hts : Generated.Primitives.keccakAbsorbBlock l3 l2 l1 l0 block = .ok out) :
    RunsTo distProgram distGlobals "keccakAbsorbBlock"
      [.arr (l3.map jsNumOfNat), .arr (l2.map jsNumOfNat), .arr (l1.map jsNumOfNat), .arr (l0.map jsNumOfNat), .bytes block]
      (encU64Limbs out) := by
  unfold Generated.Primitives.keccakAbsorbBlock at hts
  have _h1 := bind_ok_ts hts; clear hts; rcases _h1 with ⟨⟨x0F, x1F, x2F, x3F⟩, hloop, hts⟩
  apply runsTo_intro (f := fn_keccakAbsorbBlock) rfl rfl
  dsimp only [fn_keccakAbsorbBlock]
  refine exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) ?_)))
  refine exec_seq_forRange_tsForRange
    (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
      (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF) ∧
      envLookup e "l3" = some (.arr (l3.map jsNumOfNat)) ∧ envLookup e "l2" = some (.arr (l2.map jsNumOfNat)) ∧
      envLookup e "l1" = some (.arr (l1.map jsNumOfNat)) ∧ envLookup e "l0" = some (.arr (l0.map jsNumOfNat)) ∧
      envLookup e "block" = some (.bytes block) ∧
      envLookup e "x0" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "x1" = some (.arr (p.2.1.map jsNumOfNat)) ∧
      envLookup e "x2" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "x3" = some (.arr (p.2.2.2.map jsNumOfNat)))
    (eval_num 25) hloop
    ⟨all_i32_nil, all_i32_nil, all_i32_nil, all_i32_nil, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro lane ⟨x0, x1, x2, x3⟩ ⟨x0n, x1n, x2n, x3n⟩ e hlane ⟨hx0, hx1, hx2, hx3, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ hstep
    dsimp only at hx0 hx1 hx2 hx3 e1 e2 e3 e4 e5 e6 e7 e8 e9
    by_cases h17 : lane < 17
    · simp only [h17, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hstep; ts_unwrap hstep; try (cases hstep); try dsimp only
      apply Exists.intro; constructor
      · exact exec_single (exec_if_true (by rw [show true = decide (lane < 17) by simp [h17]]; js_eval) (by js_straight))
      · exact ⟨i32_of_all_push hx0 (by js_i32_lt), i32_of_all_push hx1 (by js_i32_lt), i32_of_all_push hx2 (by js_i32_lt), i32_of_all_push hx3 (by js_i32_lt),
               by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
               by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
    · simp only [h17, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hstep; ts_unwrap hstep; try (cases hstep); try dsimp only
      apply Exists.intro; constructor
      · exact exec_single (exec_if_false (by rw [show false = decide (lane < 17) by simp [h17]]; js_eval) (by js_straight))
      · exact ⟨i32_of_all_push hx0 (by js_i32_lt), i32_of_all_push hx1 (by js_i32_lt), i32_of_all_push hx2 (by js_i32_lt), i32_of_all_push hx3 (by js_i32_lt),
               by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup,
               by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  · intro e1 ⟨hx0F, hx1F, hx2F, hx3F, _, _, _, _, _, ex0, ex1, ex2, ex3⟩
    dsimp only at hx0F hx1F hx2F hx3F ex0 ex1 ex2 ex3
    exact exec_seq_ret (exec_ret (eval_call_fn (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil)))) rfl (keccakPermute_runsTo x3F x2F x1F x0F out hx3F hx2F hx1F hx0F hts)))

/-! ## 12. shake256Core -/

theorem shake256Core_runsTo (msg : Bytes) (outLen : Nat) (out : Bytes)
    (hts : Generated.Primitives.shake256Core msg outLen = .ok out) :
    RunsTo distProgram distGlobals "shake256Core" [.bytes msg, jsNumOfNat outLen] (.bytes out) := by
  unfold Generated.Primitives.shake256Core at hts
  have _h0 := bind_ok_ts hts; clear hts; rcases _h0 with ⟨⟨i3F, i2F, i1F, i0F⟩, hinit, hts⟩
  ts_step hts len1 hlen1; ts_step hts fullBlocks hfb
  have _h1 := bind_ok_ts hts; clear hts; rcases _h1 with ⟨⟨l3B, l2B, l1B, l0B⟩, hblocks, hts⟩
  ts_step hts len2 hlen2; ts_step hts mul1 hmul1; ts_step hts rem hrem
  have hleneq : len2 = len1 := by rw [hlen1] at hlen2; cases hlen2; rfl
  subst hleneq; clear hlen2
  ts_step hts tailNums htail; ts_step hts tailBytes htb; ts_step hts fin hfin
  have _h2 := bind_ok_ts hts; clear hts; rcases _h2 with ⟨⟨l3E, l2E, l1E, l0E, posE, outNumsE⟩, hsq, hts⟩
  apply runsTo_intro (f := fn_shake256Core) rfl rfl
  dsimp only [fn_shake256Core]
  refine exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) (exec_seq (exec_decl (eval_arr evalList_nil)) ?_)))
  -- Loop 1: init 25 zeros
  refine exec_seq_forRange_tsForRange
    (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
      (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF) ∧
      envLookup e "msg" = some (.bytes msg) ∧ envLookup e "outLen" = some (jsNumOfNat outLen) ∧
      envLookup e "init3" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "init2" = some (.arr (p.2.1.map jsNumOfNat)) ∧
      envLookup e "init1" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "init0" = some (.arr (p.2.2.2.map jsNumOfNat)))
    (eval_num 25) hinit
    ⟨all_i32_nil, all_i32_nil, all_i32_nil, all_i32_nil, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro i ⟨a3, a2, a1, a0⟩ ⟨b3, b2, b1, b0⟩ e hi ⟨h3, h2, h1, h0, em, eo, e3, e2, e1, e0⟩ hstep
    dsimp only at h3 h2 h1 h0 em eo e3 e2 e1 e0
    cases hstep
    refine ⟨_, by js_straight, i32_of_all_push h3 (by js_i32_lt), i32_of_all_push h2 (by js_i32_lt), i32_of_all_push h1 (by js_i32_lt), i32_of_all_push h0 (by js_i32_lt),
            by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  · intro e1 ⟨hi3, hi2, hi1, hi0, em, eo, e3, e2, e1_, e0⟩
    dsimp only at hi3 hi2 hi1 hi0 em eo e3 e2 e1_ e0
    js_straight
    -- Loop 2: absorb fullBlocks
    refine exec_seq_forRange_tsForRange
      (fun (p : List Nat × List Nat × List Nat × List Nat) e =>
        (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2, x < I32_HALF) ∧
        envLookup e "msg" = some (.bytes msg) ∧ envLookup e "outLen" = some (jsNumOfNat outLen) ∧ envLookup e "fullBlocks" = some (jsNumOfNat fullBlocks) ∧
        envLookup e "l3" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "l2" = some (.arr (p.2.1.map jsNumOfNat)) ∧
        envLookup e "l1" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "l0" = some (.arr (p.2.2.2.map jsNumOfNat)))
      (by js_eval) hblocks
      ⟨hi3, hi2, hi1, hi0, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
    · intro b ⟨l3, l2, l1, l0⟩ ⟨l3n, l2n, l1n, l0n⟩ e hb ⟨h3, h2, h1, h0, em, eo, ef, el3, el2, el1, el0⟩ hstep
      ts_step hstep t3 ht3; ts_step hstep t4 ht4; ts_step hstep t5 ht5; ts_step hstep sl hsl; ts_step hstep nxt hnxt; cases hstep
      have heq : t4 = t3 := by rw [ht3] at ht4; cases ht4; rfl
      subst heq; clear ht4
      have habs := keccakAbsorbBlock_runsTo l3 l2 l1 l0 sl nxt h3 h2 h1 h0 hnxt
      have habsi := keccakAbsorbBlock_all_i32 h3 h2 h1 h0 hnxt
      dsimp only at h3 h2 h1 h0 em eo ef el3 el2 el1 el0
      apply Exists.intro; constructor
      · refine exec_seq (exec_decl (eval_call_fn (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil))))) rfl habs)) ?_
        js_straight
      · exact ⟨habsi.1, habsi.2.1, habsi.2.2.1, habsi.2.2.2, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
    · intro e2 ⟨hl3B, hl2B, hl1B, hl0B, em, eo, ef, el3, el2, el1, el0⟩
      js_straight
      -- Loop 3: tailNums (136 bytes)
      refine exec_seq_forRange_tsMapRange
        (fun acc e => envLookup e "msg" = some (.bytes msg) ∧ envLookup e "outLen" = some (jsNumOfNat outLen) ∧
                      envLookup e "fullBlocks" = some (jsNumOfNat fullBlocks) ∧ envLookup e "rem" = some (jsNumOfNat rem) ∧
                      envLookup e "l3" = some (.arr (l3B.map jsNumOfNat)) ∧ envLookup e "l2" = some (.arr (l2B.map jsNumOfNat)) ∧
                      envLookup e "l1" = some (.arr (l1B.map jsNumOfNat)) ∧ envLookup e "l0" = some (.arr (l0B.map jsNumOfNat)) ∧
                      envLookup e "tailNums" = some (.arr (acc.map jsNumOfNat)))
        (eval_num 136) htail ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
      · intro i acc v e hi ⟨em, eo, ef, er, el3, el2, el1, el0, et⟩ hstep
        have hfin_step : ∀ (wDom : Nat) (hwDom_i32 : wDom < I32_HALF) (eD : Env),
            envLookup eD "i" = some (jsNumOfNat i) → envLookup eD "withDomain" = some (jsNumOfNat wDom) →
            envLookup eD "tailNums" = some (.arr (acc.map jsNumOfNat)) → envLookup eD "msg" = some (.bytes msg) →
            envLookup eD "outLen" = some (jsNumOfNat outLen) → envLookup eD "fullBlocks" = some (jsNumOfNat fullBlocks) →
            envLookup eD "rem" = some (jsNumOfNat rem) → envLookup eD "l3" = some (.arr (l3B.map jsNumOfNat)) →
            envLookup eD "l2" = some (.arr (l2B.map jsNumOfNat)) → envLookup eD "l1" = some (.arr (l1B.map jsNumOfNat)) →
            envLookup eD "l0" = some (.arr (l0B.map jsNumOfNat)) →
            (if (i == 135) = true then tsBitXor32 wDom 128 else pure wDom) = .ok v →
            ∃ e2, ExecTo distProgram distGlobals eD
              [.decl "withFinal" (.cond (.binop .eq (.var "i") (.num 135)) (.binop .bitXor (.var "withDomain") (.num 128)) (.var "withDomain")),
               .push "tailNums" (.var "withFinal")] (.cont e2) ∧
              envLookup e2 "msg" = some (.bytes msg) ∧ envLookup e2 "outLen" = some (jsNumOfNat outLen) ∧
              envLookup e2 "fullBlocks" = some (jsNumOfNat fullBlocks) ∧ envLookup e2 "rem" = some (jsNumOfNat rem) ∧
              envLookup e2 "l3" = some (.arr (l3B.map jsNumOfNat)) ∧ envLookup e2 "l2" = some (.arr (l2B.map jsNumOfNat)) ∧
              envLookup e2 "l1" = some (.arr (l1B.map jsNumOfNat)) ∧ envLookup e2 "l0" = some (.arr (l0B.map jsNumOfNat)) ∧
              envLookup e2 "tailNums" = some (.arr ((acc ++ [v]).map jsNumOfNat)) := by
          intro wDom hwDom_i32 eD eiD ewD etD emD eoD efD erD el3D el2D el1D el0D hf
          by_cases h135 : i = 135
          · simp only [show (i == 135) = true by simp [h135], ↓reduceIte] at hf
            apply Exists.intro; constructor
            · refine exec_seq (exec_decl (eval_cond_true (by rw [show true = (i == 135) by simp [h135]]; js_eval) (by js_eval))) (by js_straight)
            · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
          · simp only [show (i == 135) = false by simp [h135], Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hf; subst hf
            apply Exists.intro; constructor
            · refine exec_seq (exec_decl (eval_cond_false (by rw [show false = (i == 135) by simp [h135]]; js_eval) (by js_eval))) (by js_straight)
            · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
        have htail_rest : ∀ (base : Nat) (hbase_i32 : base < I32_HALF) (e1 : Env),
            envLookup e1 "i" = some (jsNumOfNat i) → envLookup e1 "rem" = some (jsNumOfNat rem) →
            envLookup e1 "base" = some (jsNumOfNat base) → envLookup e1 "tailNums" = some (.arr (acc.map jsNumOfNat)) →
            envLookup e1 "msg" = some (.bytes msg) → envLookup e1 "outLen" = some (jsNumOfNat outLen) →
            envLookup e1 "fullBlocks" = some (jsNumOfNat fullBlocks) →
            envLookup e1 "l3" = some (.arr (l3B.map jsNumOfNat)) → envLookup e1 "l2" = some (.arr (l2B.map jsNumOfNat)) →
            envLookup e1 "l1" = some (.arr (l1B.map jsNumOfNat)) → envLookup e1 "l0" = some (.arr (l0B.map jsNumOfNat)) →
            (have __do_jp := fun __ite16 =>
              have withDomain := __ite16;
              have __do_jp := fun __ite18 =>
                have withFinal := __ite18; pure withFinal;
              if (i == 135) = true then do let __ite18 ← tsBitXor32 withDomain 128; __do_jp __ite18
              else do let __ite18 ← pure withDomain; __do_jp __ite18;
            if (i == rem) = true then do let __ite16 ← tsBitXor32 base 31; __do_jp __ite16
            else do let __ite16 ← pure base; __do_jp __ite16) = .ok v →
            ∃ e2, ExecTo distProgram distGlobals e1
              [.decl "withDomain" (.cond (.binop .eq (.var "i") (.var "rem")) (.binop .bitXor (.var "base") (.num 31)) (.var "base")),
               .decl "withFinal" (.cond (.binop .eq (.var "i") (.num 135)) (.binop .bitXor (.var "withDomain") (.num 128)) (.var "withDomain")),
               .push "tailNums" (.var "withFinal")] (.cont e2) ∧
              envLookup e2 "msg" = some (.bytes msg) ∧ envLookup e2 "outLen" = some (jsNumOfNat outLen) ∧
              envLookup e2 "fullBlocks" = some (jsNumOfNat fullBlocks) ∧ envLookup e2 "rem" = some (jsNumOfNat rem) ∧
              envLookup e2 "l3" = some (.arr (l3B.map jsNumOfNat)) ∧ envLookup e2 "l2" = some (.arr (l2B.map jsNumOfNat)) ∧
              envLookup e2 "l1" = some (.arr (l1B.map jsNumOfNat)) ∧ envLookup e2 "l0" = some (.arr (l0B.map jsNumOfNat)) ∧
              envLookup e2 "tailNums" = some (.arr ((acc ++ [v]).map jsNumOfNat)) := by
          intro base hbase_i32 e1 ei er1 eb et1 em1 eo1 ef1 el31 el21 el11 el01 hr
          by_cases hrem_eq : i = rem
          · simp only [show (i == rem) = true by simp [hrem_eq], ↓reduceIte] at hr
            ts_step hr wDom hwDom
            have hwDom_i32 : wDom < I32_HALF := by js_i32_lt
            have hr1 : (if (i == 135) = true then tsBitXor32 wDom 128 else pure wDom) = .ok v := by
              simpa only [bind_pure_ts] using hr
            have hdecl : ExecStmtTo distProgram distGlobals e1 (.decl "withDomain" (.cond (.binop .eq (.var "i") (.var "rem")) (.binop .bitXor (.var "base") (.num 31)) (.var "base"))) (.cont (envDecl e1 "withDomain" (jsNumOfNat wDom))) :=
              exec_decl (eval_cond_true (by rw [show true = (i == rem) by simp [hrem_eq]]; js_eval) (by js_eval))
            rcases hfin_step wDom hwDom_i32 (envDecl e1 "withDomain" (jsNumOfNat wDom)) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) hr1 with ⟨e2, he2, hinv2⟩
            exact ⟨e2, exec_seq hdecl he2, hinv2⟩
          · simp only [show (i == rem) = false by simp [hrem_eq], Bool.false_eq_true, ↓reduceIte] at hr
            ts_step hr base0 hbase0; cases hbase0
            have hr1 : (if (i == 135) = true then tsBitXor32 base 128 else pure base) = .ok v := by
              simpa only [bind_pure_ts] using hr
            have hdecl : ExecStmtTo distProgram distGlobals e1 (.decl "withDomain" (.cond (.binop .eq (.var "i") (.var "rem")) (.binop .bitXor (.var "base") (.num 31)) (.var "base"))) (.cont (envDecl e1 "withDomain" (jsNumOfNat base))) :=
              exec_decl (eval_cond_false (by rw [show false = (i == rem) by simp [hrem_eq]]; js_eval) (by js_eval))
            rcases hfin_step base hbase_i32 (envDecl e1 "withDomain" (jsNumOfNat base)) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) hr1 with ⟨e2, he2, hinv2⟩
            exact ⟨e2, exec_seq hdecl he2, hinv2⟩
        by_cases hlt : i < rem
        · simp only [hlt, ↓reduceIte] at hstep
          ts_step hstep base hbase
          ts_step hbase t11 ht11; ts_step hbase t12 ht12; ts_dedup
          have hbase_i32 : base < I32_HALF := by js_i32_lt
          have hdecl : ExecStmtTo distProgram distGlobals (envSet e "i" (jsNumOfNat i)) (.decl "base" (.cond (.binop .lt (.var "i") (.var "rem")) (.index (.var "msg") (.binop .add (.binop .mul (.var "fullBlocks") (.num 136)) (.var "i"))) (.num 0))) (.cont (envDecl (envSet e "i" (jsNumOfNat i)) "base" (jsNumOfNat base))) :=
            exec_decl (eval_cond_true (by rw [show true = decide (i < rem) by simp [hlt]]; js_eval) (by js_eval))
          rcases htail_rest base hbase_i32 (envDecl (envSet e "i" (jsNumOfNat i)) "base" (jsNumOfNat base)) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) hstep with ⟨e2, he2, hinv2⟩
          exact ⟨e2, exec_seq hdecl he2, hinv2⟩
        · simp only [hlt, ↓reduceIte] at hstep
          have hdecl : ExecStmtTo distProgram distGlobals (envSet e "i" (jsNumOfNat i)) (.decl "base" (.cond (.binop .lt (.var "i") (.var "rem")) (.index (.var "msg") (.binop .add (.binop .mul (.var "fullBlocks") (.num 136)) (.var "i"))) (.num 0))) (.cont (envDecl (envSet e "i" (jsNumOfNat i)) "base" (jsNumOfNat 0))) :=
            exec_decl (eval_cond_false (by rw [show false = decide (i < rem) by simp [hlt]]; js_eval) (eval_num 0))
          rcases htail_rest 0 (by unfold I32_HALF; omega) (envDecl (envSet e "i" (jsNumOfNat i)) "base" (jsNumOfNat 0)) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) hstep with ⟨e2, he2, hinv2⟩
          exact ⟨e2, exec_seq hdecl he2, hinv2⟩
      · intro e3 ⟨em, eo, ef, er, el3, el2, el1, el0, et⟩
        have hfin_runs := keccakAbsorbBlock_runsTo l3B l2B l1B l0B tailBytes fin hl3B hl2B hl1B hl0B hfin
        have hfin_i32 := keccakAbsorbBlock_all_i32 hl3B hl2B hl1B hl0B hfin
        refine exec_seq (exec_decl (eval_call_fn (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil))))) rfl hfin_runs)) ?_
        js_straight
        -- Loop 4: squeeze outLen bytes
        refine exec_seq_forRange_tsForRange
          (fun (p : List Nat × List Nat × List Nat × List Nat × Nat × List Nat) e =>
            (∀ x ∈ p.1, x < I32_HALF) ∧ (∀ x ∈ p.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.1, x < I32_HALF) ∧ (∀ x ∈ p.2.2.2.1, x < I32_HALF) ∧
            p.2.2.2.2.1 ≤ 136 ∧
            envLookup e "l3" = some (.arr (p.1.map jsNumOfNat)) ∧ envLookup e "l2" = some (.arr (p.2.1.map jsNumOfNat)) ∧
            envLookup e "l1" = some (.arr (p.2.2.1.map jsNumOfNat)) ∧ envLookup e "l0" = some (.arr (p.2.2.2.1.map jsNumOfNat)) ∧
            envLookup e "pos" = some (jsNumOfNat p.2.2.2.2.1) ∧ envLookup e "outNums" = some (.arr (p.2.2.2.2.2.map jsNumOfNat)))
          (by js_eval) hsq
          ⟨hfin_i32.1, hfin_i32.2.1, hfin_i32.2.2.1, hfin_i32.2.2.2, Nat.zero_le 136, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
        · intro i ⟨l3, l2, l1, l0, pos, outNums⟩ ⟨l3n, l2n, l1n, l0n, posn, outNumsn⟩ e hi ⟨h3, h2, h1, h0, hposLe, el3, el2, el1, el0, ep, eo_⟩ hstep
          dsimp only at h3 h2 h1 h0 hposLe el3 el2 el1 el0 ep eo_
          have hsq_cont : ∀ (b3 b2 b1 b0 : List Nat) (bpos : Nat) (eA : Env),
              (∀ x ∈ b3, x < I32_HALF) → (∀ x ∈ b2, x < I32_HALF) → (∀ x ∈ b1, x < I32_HALF) → (∀ x ∈ b0, x < I32_HALF) → bpos < 136 →
              envLookup eA "l3" = some (.arr (b3.map jsNumOfNat)) → envLookup eA "l2" = some (.arr (b2.map jsNumOfNat)) →
              envLookup eA "l1" = some (.arr (b1.map jsNumOfNat)) → envLookup eA "l0" = some (.arr (b0.map jsNumOfNat)) →
              envLookup eA "pos" = some (jsNumOfNat bpos) → envLookup eA "outNums" = some (.arr (outNums.map jsNumOfNat)) →
              (do let lane ← tsDivFloor bpos 8; let bi ← tsMod bpos 8
                  let limb01 ← if bi < 2 then tsArrGet b0 lane else tsArrGet b1 lane
                  let limb23 ← if bi < 6 then tsArrGet b2 lane else tsArrGet b3 lane
                  let limb := if bi < 4 then limb01 else limb23
                  let t31 ← tsMod bi 2; let t32 ← tsMul t31 8; let t33 ← tsUshr32 limb t32; let t34 ← tsBitAnd32 t33 255
                  let t35 ← tsAdd bpos 1; pure (b3, b2, b1, b0, t35, outNums ++ [t34])) =
              .ok (l3n, l2n, l1n, l0n, posn, outNumsn) →
              ∃ eB, ExecTo distProgram distGlobals eA
                [.decl "lane" (.mcall (.var "Math") "floor" [.binop .div (.var "pos") (.num 8)]),
                 .decl "bi" (.binop .mod (.var "pos") (.num 8)),
                 .decl "limb01" (.cond (.binop .lt (.var "bi") (.num 2)) (.index (.var "l0") (.var "lane")) (.index (.var "l1") (.var "lane"))),
                 .decl "limb23" (.cond (.binop .lt (.var "bi") (.num 6)) (.index (.var "l2") (.var "lane")) (.index (.var "l3") (.var "lane"))),
                 .decl "limb" (.cond (.binop .lt (.var "bi") (.num 4)) (.var "limb01") (.var "limb23")),
                 .push "outNums" (.binop .bitAnd (.binop .ushr (.var "limb") (.binop .mul (.binop .mod (.var "bi") (.num 2)) (.num 8))) (.num 255)),
                 .assign "pos" (.binop .add (.var "pos") (.num 1))] (.cont eB) ∧
              (∀ x ∈ l3n, x < I32_HALF) ∧ (∀ x ∈ l2n, x < I32_HALF) ∧ (∀ x ∈ l1n, x < I32_HALF) ∧ (∀ x ∈ l0n, x < I32_HALF) ∧
              posn ≤ 136 ∧
              envLookup eB "l3" = some (.arr (l3n.map jsNumOfNat)) ∧ envLookup eB "l2" = some (.arr (l2n.map jsNumOfNat)) ∧
              envLookup eB "l1" = some (.arr (l1n.map jsNumOfNat)) ∧ envLookup eB "l0" = some (.arr (l0n.map jsNumOfNat)) ∧
              envLookup eB "pos" = some (jsNumOfNat posn) ∧ envLookup eB "outNums" = some (.arr (outNumsn.map jsNumOfNat)) := by
            intro b3 b2 b1 b0 bpos eA hb3 hb2 hb1 hb0 hbposLt eAl3 eAl2 eAl1 eAl0 eAp eAo hrest
            ts_step hrest lane hlane; ts_step hrest bi hbi
            have h01 : ∃ limb01, (if bi < 2 then tsArrGet b0 lane else tsArrGet b1 lane) = .ok limb01 ∧
                (have __do_jp := fun limb23 =>
                  let limb := if bi < 4 then limb01 else limb23
                  do let t31 ← tsMod bi 2; let t32 ← tsMul t31 8; let t33 ← tsUshr32 limb t32; let t34 ← tsBitAnd32 t33 255; let t35 ← tsAdd bpos 1; pure (b3, b2, b1, b0, t35, outNums ++ [t34]);
                if bi < 6 then do let limb23 ← tsArrGet b2 lane; __do_jp limb23 else do let limb23 ← tsArrGet b3 lane; __do_jp limb23) = .ok (l3n, l2n, l1n, l0n, posn, outNumsn) := by
              by_cases h2lt : bi < 2
              · simp only [h2lt, ↓reduceIte] at hrest ⊢; ts_step hrest v hv; exact ⟨v, hv, hrest⟩
              · simp only [h2lt, ↓reduceIte] at hrest ⊢; ts_step hrest v hv; exact ⟨v, hv, hrest⟩
            rcases h01 with ⟨limb01, hlimb01, hrest⟩
            have h23 : ∃ limb23, (if bi < 6 then tsArrGet b2 lane else tsArrGet b3 lane) = .ok limb23 ∧
                (let limb := if bi < 4 then limb01 else limb23
                 do let t31 ← tsMod bi 2; let t32 ← tsMul t31 8; let t33 ← tsUshr32 limb t32; let t34 ← tsBitAnd32 t33 255; let t35 ← tsAdd bpos 1; pure (b3, b2, b1, b0, t35, outNums ++ [t34])) = .ok (l3n, l2n, l1n, l0n, posn, outNumsn) := by
              by_cases h6lt : bi < 6
              · simp only [h6lt, ↓reduceIte] at hrest ⊢; ts_step hrest v hv; exact ⟨v, hv, hrest⟩
              · simp only [h6lt, ↓reduceIte] at hrest ⊢; ts_step hrest v hv; exact ⟨v, hv, hrest⟩
            rcases h23 with ⟨limb23, hlimb23, hrest⟩
            generalize hlimb_eq : (if bi < 4 then limb01 else limb23) = limb at hrest
            ts_step hrest t31 ht31; ts_step hrest t32 ht32; ts_step hrest t33 ht33; ts_step hrest t34 ht34; ts_step hrest t35 ht35; cases hrest
            have hposn_le : posn ≤ 136 := by unfold tsAdd at ht35; split at ht35 <;> cases ht35; omega
            apply Exists.intro; constructor
            · refine exec_seq (exec_decl (by js_eval)) (exec_seq (exec_decl (by js_eval)) ?_)
              refine exec_seq (exec_decl (v := jsNumOfNat limb01) ?_) (exec_seq (exec_decl (v := jsNumOfNat limb23) ?_) (exec_seq (exec_decl (v := jsNumOfNat limb) ?_) (by js_straight)))
              · by_cases h2lt : bi < 2
                · simp only [h2lt, ↓reduceIte] at hlimb01; exact eval_cond_true (by rw [show true = decide (bi < 2) by simp [h2lt]]; js_eval) (by js_eval)
                · simp only [h2lt, ↓reduceIte] at hlimb01; exact eval_cond_false (by rw [show false = decide (bi < 2) by simp [h2lt]]; js_eval) (by js_eval)
              · by_cases h6lt : bi < 6
                · simp only [h6lt, ↓reduceIte] at hlimb23; exact eval_cond_true (by rw [show true = decide (bi < 6) by simp [h6lt]]; js_eval) (by js_eval)
                · simp only [h6lt, ↓reduceIte] at hlimb23; exact eval_cond_false (by rw [show false = decide (bi < 6) by simp [h6lt]]; js_eval) (by js_eval)
              · by_cases h4lt : bi < 4
                · rw [← hlimb_eq]; simp only [h4lt, ↓reduceIte]; exact eval_cond_true (by rw [show true = decide (bi < 4) by simp [h4lt]]; js_eval) (by js_eval)
                · rw [← hlimb_eq]; simp only [h4lt, ↓reduceIte]; exact eval_cond_false (by rw [show false = decide (bi < 4) by simp [h4lt]]; js_eval) (by js_eval)
            · exact ⟨hb3, hb2, hb1, hb0, hposn_le, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
          by_cases hp136 : pos = 136
          · subst hp136; simp only [beq_self_eq_true, ↓reduceIte] at hstep
            ts_step hstep nxt hnxt
            have hkp := keccakPermute_runsTo l3 l2 l1 l0 nxt h3 h2 h1 h0 hnxt
            have hkpi := keccakPermute_all_i32 h3 h2 h1 h0 hnxt
            have hifE : ExecStmtTo distProgram distGlobals (envSet e "i" (jsNumOfNat i))
                (.ifStmt (.binop .eq (.var "pos") (.num 136)) [.decl "nxt" (.call "keccakPermute" [.var "l3", .var "l2", .var "l1", .var "l0"]), .assign "l3" (.prop (.var "nxt") "l3"), .assign "l2" (.prop (.var "nxt") "l2"), .assign "l1" (.prop (.var "nxt") "l1"), .assign "l0" (.prop (.var "nxt") "l0"), .assign "pos" (.num 0)] [])
                (.cont (envSet (envSet (envSet (envSet (envSet (envDecl (envSet e "i" (jsNumOfNat i)) "nxt" (encU64Limbs nxt)) "l3" (.arr (nxt.l3.map jsNumOfNat))) "l2" (.arr (nxt.l2.map jsNumOfNat))) "l1" (.arr (nxt.l1.map jsNumOfNat))) "l0" (.arr (nxt.l0.map jsNumOfNat))) "pos" (jsNumOfNat 0))) :=
              exec_if_true (by rw [show true = (136 == 136) by decide]; js_eval) (exec_seq (exec_decl (eval_call_fn (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) (evalList_cons (by js_eval) evalList_nil)))) rfl hkp)) (by js_straight))
            rcases hsq_cont nxt.l3 nxt.l2 nxt.l1 nxt.l0 0 (envSet (envSet (envSet (envSet (envSet (envDecl (envSet e "i" (jsNumOfNat i)) "nxt" (encU64Limbs nxt)) "l3" (.arr (nxt.l3.map jsNumOfNat))) "l2" (.arr (nxt.l2.map jsNumOfNat))) "l1" (.arr (nxt.l1.map jsNumOfNat))) "l0" (.arr (nxt.l0.map jsNumOfNat))) "pos" (jsNumOfNat 0)) hkpi.1 hkpi.2.1 hkpi.2.2.1 hkpi.2.2.2 (by decide) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) hstep with ⟨eB, heB, hinvB⟩
            exact ⟨eB, exec_seq hifE heB, hinvB⟩
          · simp only [show (pos == 136) = false by simp [hp136], Bool.false_eq_true, ↓reduceIte] at hstep
            have hposSafe : pos ≤ MAX_SAFE := by unfold MAX_SAFE; omega
            have hifE : ExecStmtTo distProgram distGlobals (envSet e "i" (jsNumOfNat i))
                (.ifStmt (.binop .eq (.var "pos") (.num 136)) [.decl "nxt" (.call "keccakPermute" [.var "l3", .var "l2", .var "l1", .var "l0"]), .assign "l3" (.prop (.var "nxt") "l3"), .assign "l2" (.prop (.var "nxt") "l2"), .assign "l1" (.prop (.var "nxt") "l1"), .assign "l0" (.prop (.var "nxt") "l0"), .assign "pos" (.num 0)] [])
                (.cont (envSet e "i" (jsNumOfNat i))) := exec_if_false (by rw [show false = (pos == 136) by simp [hp136]]; js_eval) exec_nil
            rcases hsq_cont l3 l2 l1 l0 pos (envSet e "i" (jsNumOfNat i)) h3 h2 h1 h0 (by omega) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) (by js_lookup) hstep with ⟨eB, heB, hinvB⟩
            exact ⟨eB, exec_seq hifE heB, hinvB⟩
        · intro e4 ⟨_, _, _, _, _, _, _, _, _, _, eout⟩
          js_ret

/-! ## 13. hmacSha256Core -/

private theorem eval_sha256Core {env e1 msg out}
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes msg))
    (hts : Generated.Primitives.sha256Core msg = .ok out) :
    EvalTo distProgram distGlobals env (.call "sha256Core" [e1]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 evalList_nil) rfl (sha256Core_runsTo msg out hts)

private theorem eval_sha512Core {env e1 msg out}
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes msg))
    (hts : Generated.Primitives.sha512Core msg = .ok out) :
    EvalTo distProgram distGlobals env (.call "sha512Core" [e1]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 evalList_nil) rfl (sha512Core_runsTo msg out hts)

private theorem exec_seq_hmac_pad_loop {env rest r}
    (blockSize padByte : Nat) (k : Bytes) (arrName : String) (padNums : List Nat)
    (hk : envLookup env "k" = some (.bytes k))
    (harr : envLookup env arrName = some (.arr []))
    (hneI : arrName ≠ "i") (hneB : arrName ≠ "b") (hneK : arrName ≠ "k")
    (hpadLt : padByte < 2 ^ 31)
    (hblkS : blockSize ≤ 10000)
    (hmap : tsMapRange blockSize (fun i => do
      let l ← tsBytesLen k
      let b ← if i < l then tsBytesGet k i else pure 0
      tsBitXor32 b padByte) = .ok padNums)
    (hcont : ∀ eFin,
      envLookup eFin "k" = some (.bytes k) →
      envLookup eFin arrName = some (.arr (padNums.map jsNumOfNat)) →
      (∀ name, name ≠ "i" → name ≠ "b" → name ≠ arrName → envLookup eFin name = envLookup env name) →
      ExecTo distProgram distGlobals eFin rest r) :
    ExecTo distProgram distGlobals env
      (.forRange "i" (.num blockSize)
        [.decl "b" (.cond (.binop .lt (.var "i") (.prop (.var "k") "length")) (.index (.var "k") (.var "i")) (.num 0)),
         .push arrName (.binop .bitXor (.var "b") (.num padByte))] :: rest) r := by
  refine exec_seq_forRange_tsMapRange
    (fun acc e =>
      envLookup e "k" = some (.bytes k) ∧
      envLookup e arrName = some (.arr (acc.map jsNumOfNat)) ∧
      (∀ name, name ≠ "i" → name ≠ "b" → name ≠ arrName → envLookup e name = envLookup env name))
    (eval_num blockSize) hmap ?_ ?_ ?_
  · exact ⟨by rw [envLookup_decl_ne env (by decide), hk], by rw [envLookup_decl_ne env hneI.symm, harr]; rfl,
           fun name hni _ _ => envLookup_decl_ne env hni.symm (jsNumOfNat 0)⟩
  · intro i acc v e hiLt ⟨hke, harre, hpres⟩ hstep
    ts_step hstep lk hlk
    have hiS : i ≤ MAX_SAFE := by unfold MAX_SAFE; omega
    have hlkS : lk ≤ MAX_SAFE := safe_of_tsBytesLen hlk
    have hbStep : ∃ b, b < 2 ^ 31 ∧
        EvalTo distProgram distGlobals (envSet e "i" (jsNumOfNat i))
          (.cond (.binop .lt (.var "i") (.prop (.var "k") "length")) (.index (.var "k") (.var "i")) (.num 0))
          (jsNumOfNat b) ∧
        tsBitXor32 b padByte = .ok v := by
      by_cases hlt : i < lk
      · simp only [hlt, ↓reduceIte] at hstep
        ts_step hstep b hb
        refine ⟨b, lt_2p31_of_bytesGet hb, ?_, hstep⟩
        refine eval_cond_true ?_ (by js_eval)
        rw [show true = decide (i < lk) by simp [hlt]]; js_eval
      · simp only [hlt, ↓reduceIte] at hstep
        refine ⟨0, by omega, ?_, hstep⟩
        refine eval_cond_false ?_ (eval_num 0)
        rw [show false = decide (i < lk) by simp [hlt]]; js_eval
    rcases hbStep with ⟨b, hbLt, hbEv, hxor⟩
    have hpushEv : EvalTo distProgram distGlobals (envDecl (envSet e "i" (jsNumOfNat i)) "b" (jsNumOfNat b))
        (.binop .bitXor (.var "b") (.num padByte)) (jsNumOfNat v) :=
      eval_bitXor_nat_ts (eval_var_local (envLookup_decl_eq _ _ _)) (eval_num padByte) hxor (i32_of_tsBitXor32_lt hxor hbLt hpadLt)
    have harrLkp : envLookup (envDecl (envSet e "i" (jsNumOfNat i)) "b" (jsNumOfNat b)) arrName = some (.arr (acc.map jsNumOfNat)) := by
      rw [envLookup_decl_ne _ hneB.symm, envLookup_set_ne _ hneI.symm, harre]
    refine ⟨_, exec_seq (exec_decl hbEv) (exec_seq (exec_push hpushEv harrLkp) exec_nil), ?_, ?_, ?_⟩
    · rw [envLookup_set_ne _ hneK, envLookup_decl_ne _ (by decide), envLookup_set_ne _ (by decide), hke]
    · rw [envLookup_set_eq, eval_arr_push_map]
    · intro name hni hnb hna
      rw [envLookup_set_ne _ hna.symm, envLookup_decl_ne _ hnb.symm, envLookup_set_ne _ hni.symm, hpres name hni hnb hna]
  · intro eFin ⟨hkf, harrf, hpresf⟩
    exact hcont eFin hkf harrf hpresf

theorem hmacSha256Core_runsTo (key msg out : Bytes)
    (hts : Generated.Primitives.hmacSha256Core key msg = .ok out) :
    RunsTo distProgram distGlobals "hmacSha256Core" [.bytes key, .bytes msg] (.bytes out) := by
  unfold Generated.Primitives.hmacSha256Core at hts
  ts_step hts len1 hlen1
  have hlen1S : len1 ≤ MAX_SAFE := safe_of_tsBytesLen hlen1
  apply runsTo_intro (f := fn_hmacSha256Core) rfl rfl
  dsimp only [fn_hmacSha256Core]
  have hkStep : ∃ k,
      EvalTo distProgram distGlobals (["key", "msg"].zip [.bytes key, .bytes msg]).reverse
        (.cond (.binop .gt (.prop (.var "key") "length") (.num 64)) (.call "sha256Core" [.var "key"]) (.var "key"))
        (.bytes k) ∧
      (do
        let ipadNums ← tsMapRange 64 fun i => do
          let l ← tsBytesLen k
          let b ← if i < l then tsBytesGet k i else pure 0
          tsBitXor32 b 54
        let r8 ← tsBytesFromNums ipadNums
        let r9 ← tsBytesConcat [r8, msg]
        let inner ← Generated.Primitives.sha256Core r9
        let opadNums ← tsMapRange 64 fun i => do
          let l ← tsBytesLen k
          let b ← if i < l then tsBytesGet k i else pure 0
          tsBitXor32 b 92
        let r15 ← tsBytesFromNums opadNums
        let r16 ← tsBytesConcat [r15, inner]
        Generated.Primitives.sha256Core r16) = .ok out := by
    by_cases hgt : len1 > 64
    · simp only [hgt, ↓reduceIte] at hts
      ts_step hts k hk
      refine ⟨k, ?_, by simpa [bind, Except.bind, pure, Except.pure] using hts⟩
      refine eval_cond_true ?_ (by js_eval_with [eval_sha256Core])
      rw [show true = decide (len1 > 64) by simp [hgt]]; js_eval
    · simp only [hgt, ↓reduceIte] at hts
      refine ⟨key, ?_, by simpa [bind, Except.bind, pure, Except.pure] using hts⟩
      refine eval_cond_false ?_ (by js_eval)
      rw [show false = decide (len1 > 64) by simp [hgt]]; js_eval
  rcases hkStep with ⟨k, hkEv, hrest⟩
  ts_step hrest ipadNums hipad; ts_step hrest r8 hr8; ts_step hrest r9 hr9; ts_step hrest inner hinner
  ts_step hrest opadNums hopad; ts_step hrest r15 hr15; ts_step hrest r16 hr16
  refine exec_seq (exec_decl hkEv) ?_
  js_straight
  refine exec_seq_hmac_pad_loop 64 54 k "ipadNums" ipadNums (by js_lookup) (by js_lookup) (by decide) (by decide) (by decide) (by decide) (by decide) hipad ?_
  intro e1 hk1 hip1 hpres1
  have hmsg1 : envLookup e1 "msg" = some (.bytes msg) := by rw [hpres1 "msg" (by decide) (by decide) (by decide)]; js_lookup
  js_straight_with [eval_sha256Core]
  refine exec_seq_hmac_pad_loop 64 92 k "opadNums" opadNums (by js_lookup) (by js_lookup) (by decide) (by decide) (by decide) (by decide) (by decide) hopad ?_
  intro e2 hk2 hop2 hpres2
  have hinner2 : envLookup e2 "inner" = some (.bytes inner) := by rw [hpres2 "inner" (by decide) (by decide) (by decide)]; js_lookup
  js_straight_with [eval_sha256Core]

/-! ## 14. hmacSha512Core -/

theorem hmacSha512Core_runsTo (key msg out : Bytes)
    (hts : Generated.Primitives.hmacSha512Core key msg = .ok out) :
    RunsTo distProgram distGlobals "hmacSha512Core" [.bytes key, .bytes msg] (.bytes out) := by
  unfold Generated.Primitives.hmacSha512Core at hts
  ts_step hts len1 hlen1
  have hlen1S : len1 ≤ MAX_SAFE := safe_of_tsBytesLen hlen1
  apply runsTo_intro (f := fn_hmacSha512Core) rfl rfl
  dsimp only [fn_hmacSha512Core]
  have hkStep : ∃ k,
      EvalTo distProgram distGlobals (["key", "msg"].zip [.bytes key, .bytes msg]).reverse
        (.cond (.binop .gt (.prop (.var "key") "length") (.num 128)) (.call "sha512Core" [.var "key"]) (.var "key"))
        (.bytes k) ∧
      (do
        let ipadNums ← tsMapRange 128 fun i => do
          let l ← tsBytesLen k
          let b ← if i < l then tsBytesGet k i else pure 0
          tsBitXor32 b 54
        let r8 ← tsBytesFromNums ipadNums
        let r9 ← tsBytesConcat [r8, msg]
        let inner ← Generated.Primitives.sha512Core r9
        let opadNums ← tsMapRange 128 fun i => do
          let l ← tsBytesLen k
          let b ← if i < l then tsBytesGet k i else pure 0
          tsBitXor32 b 92
        let r15 ← tsBytesFromNums opadNums
        let r16 ← tsBytesConcat [r15, inner]
        Generated.Primitives.sha512Core r16) = .ok out := by
    by_cases hgt : len1 > 128
    · simp only [hgt, ↓reduceIte] at hts
      ts_step hts k hk
      refine ⟨k, ?_, by simpa [bind, Except.bind, pure, Except.pure] using hts⟩
      refine eval_cond_true ?_ (by js_eval_with [eval_sha512Core])
      rw [show true = decide (len1 > 128) by simp [hgt]]; js_eval
    · simp only [hgt, ↓reduceIte] at hts
      refine ⟨key, ?_, by simpa [bind, Except.bind, pure, Except.pure] using hts⟩
      refine eval_cond_false ?_ (by js_eval)
      rw [show false = decide (len1 > 128) by simp [hgt]]; js_eval
  rcases hkStep with ⟨k, hkEv, hrest⟩
  ts_step hrest ipadNums hipad; ts_step hrest r8 hr8; ts_step hrest r9 hr9; ts_step hrest inner hinner
  ts_step hrest opadNums hopad; ts_step hrest r15 hr15; ts_step hrest r16 hr16
  refine exec_seq (exec_decl hkEv) ?_
  js_straight
  refine exec_seq_hmac_pad_loop 128 54 k "ipadNums" ipadNums (by js_lookup) (by js_lookup) (by decide) (by decide) (by decide) (by decide) (by decide) hipad ?_
  intro e1 hk1 hip1 hpres1
  have hmsg1 : envLookup e1 "msg" = some (.bytes msg) := by rw [hpres1 "msg" (by decide) (by decide) (by decide)]; js_lookup
  js_straight_with [eval_sha512Core]
  refine exec_seq_hmac_pad_loop 128 92 k "opadNums" opadNums (by js_lookup) (by js_lookup) (by decide) (by decide) (by decide) (by decide) (by decide) hopad ?_
  intro e2 hk2 hop2 hpres2
  have hinner2 : envLookup e2 "inner" = some (.bytes inner) := by rw [hpres2 "inner" (by decide) (by decide) (by decide)]; js_lookup
  js_straight_with [eval_sha512Core]

/-! ## 15. bytesEqualCore -/

theorem bytesEqualCore_runsTo (a b : Bytes) (out : Bool)
    (hts : Generated.Primitives.bytesEqualCore a b = .ok out) :
    RunsTo distProgram distGlobals "bytesEqualCore" [.bytes a, .bytes b] (.bool out) := by
  unfold Generated.Primitives.bytesEqualCore at hts
  ts_step hts la1 hla1; ts_step hts lb hlb
  apply runsTo_intro (f := fn_bytesEqualCore) rfl rfl
  dsimp only [fn_bytesEqualCore]
  by_cases hne : la1 ≠ lb
  · simp only [show (la1 != lb) = true by simp [hne], ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hts
    cases hts
    exact exec_seq_ret (exec_if_true (by rw [show true = (la1 != lb) by simp [hne]]; js_eval) (exec_seq_ret (exec_ret (eval_bool false))))
  · have heq : la1 = lb := Classical.not_not.mp hne; subst heq
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hts
    ts_step hts la2 hla2
    have heq2 : la2 = la1 := by rw [hla1] at hla2; cases hla2; rfl
    subst heq2; clear hla2
    ts_step hts diffF hloop
    cases hts
    refine exec_seq (exec_if_false (by rw [show false = (la2 != la2) by simp]; js_eval) exec_nil) ?_
    refine exec_seq (exec_decl (eval_num 0)) ?_
    refine exec_seq_forRange_tsForRange
      (fun diff e => diff < I32_HALF ∧ envLookup e "a" = some (.bytes a) ∧ envLookup e "b" = some (.bytes b) ∧ envLookup e "diff" = some (jsNumOfNat diff))
      (by js_eval) hloop ⟨by unfold I32_HALF; omega, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
    · intro i diff diff1 e hi ⟨hdiff, ha, hb, hd⟩ hstep
      ts_unwrap hstep
      refine ⟨_, by js_straight, by js_i32_lt, by js_lookup, by js_lookup, by js_lookup⟩
    · intro eF ⟨hdiffF, _, _, hd⟩
      have hdiff_safe : diffF ≤ MAX_SAFE := by unfold MAX_SAFE I32_HALF at *; omega
      exact exec_seq_ret (exec_ret (by js_eval))

end CoreJS.BridgePrimitives
