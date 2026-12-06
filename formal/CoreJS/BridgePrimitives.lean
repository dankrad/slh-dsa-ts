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

/-! ## 1. rotr32 -/

theorem rotr32_u32 {x r out} (h : Generated.Primitives.rotr32 x r = .ok out) : out < U32_LIMIT := by
  unfold Generated.Primitives.rotr32 at h
  rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩
  rcases bind_ok_ts h with ⟨_, _, h⟩
  exact u32_of_tsU32 h

theorem rotr32_runsTo (x r out : Nat)
    (hts : Generated.Primitives.rotr32 x r = .ok out) :
    RunsTo distProgram distGlobals "rotr32" [jsNumOfNat x, jsNumOfNat r] (jsNumOfNat out) := by
  unfold Generated.Primitives.rotr32 at hts
  ts_unwrap hts
  apply runsTo_intro (f := fn_rotr32) rfl rfl
  dsimp only [fn_rotr32]
  js_ret

private theorem eval_rotr32 {env e1 e2 x r out}
    (h1 : EvalTo distProgram distGlobals env e1 (jsNumOfNat x))
    (h2 : EvalTo distProgram distGlobals env e2 (jsNumOfNat r))
    (hts : Generated.Primitives.rotr32 x r = .ok out) :
    EvalU32 distProgram distGlobals env (.call "rotr32" [e1, e2]) out :=
  evalU32_of_nat_lt (eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (rotr32_runsTo x r out hts)) (rotr32_u32 hts)


local macro "js_decl_r" : tactic => `(tactic| refine exec_seq (exec_decl (by js_eval_with [eval_rotr32])) ?_)
local macro "js_assign_r" : tactic => `(tactic| refine exec_seq (exec_assign (by js_eval_with [eval_rotr32])) ?_)
local macro "js_push_r" : tactic => `(tactic| refine exec_seq (exec_push (by js_eval_with [eval_rotr32]) (by js_lookup)) ?_)

/-! ## 2. primToByteBig -/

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

/-! ## 3. sha256Pad -/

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

/-! ## 4. sha256Compress -/

theorem sha256Compress_runsTo (st : List Nat) (block : Bytes) (out : List Nat)
    (hts : Generated.Primitives.sha256Compress st block = .ok out) :
    RunsTo distProgram distGlobals "sha256Compress" [.arr (st.map jsNumOfNat), .bytes block] (.arr (out.map jsNumOfNat)) := by
  unfold Generated.Primitives.sha256Compress at hts
  ts_step hts w0 hw0; ts_step hts w1 hw1
  ts_step hts a0 ha0; ts_step hts b0 hb0; ts_step hts c0 hc0; ts_step hts d0 hd0
  ts_step hts e0 he0; ts_step hts f0 hf0; ts_step hts g0 hg0; ts_step hts h0 hh0
  have _ht := bind_ok_ts hts; clear hts
  rcases _ht with ⟨⟨hF, gF, fF, eF, dF, cF, bF, aF⟩, hloop, hts⟩
  ts_unwrap hts
  apply runsTo_intro (f := fn_sha256Compress) rfl rfl
  dsimp only [fn_sha256Compress]
  refine exec_seq (exec_decl (eval_arr evalList_nil)) ?_
  -- Loop 1: w[0..15]
  refine exec_seq_forRange_tsMapRange
    (fun acc env => envLookup env "st" = some (.arr (st.map jsNumOfNat)) ∧
                    envLookup env "block" = some (.bytes block) ∧
                    envLookup env "w" = some (.arr (acc.map jsNumOfNat)) ∧
                    envLookup env "K256" = none)
    (eval_num 16) hw0 ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup_none⟩ ?_ ?_
  · intro i acc v env hi ⟨hst, hblk, hw, hk⟩ hstep
    ts_unwrap hstep
    apply Exists.intro; constructor
    · js_decl; js_push; exact exec_nil
    · exact ⟨by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none⟩
  intro e1 ⟨hst1, _, hw1e, hk1⟩
  -- Loop 2: w[16..63]
  refine exec_seq_forRange_tsForRange
    (fun acc env => envLookup env "st" = some (.arr (st.map jsNumOfNat)) ∧
                    envLookup env "w" = some (.arr (acc.map jsNumOfNat)) ∧
                    envLookup env "K256" = none)
    (eval_num 48) hw1 ⟨by js_lookup, by js_lookup, by js_lookup_none⟩ ?_ ?_
  · intro t acc acc' env ht ⟨hst, hw, hk⟩ hstep
    ts_unwrap hstep
    apply Exists.intro; constructor
    · js_decl_r; js_decl_r; js_decl_r; js_decl_r; js_decl_r; js_push; exact exec_nil
    · exact ⟨by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none⟩
  intro e2 ⟨hst2, hw2e, hk2⟩
  -- 8 state vars
  js_decl_r; js_decl_r; js_decl_r; js_decl_r; js_decl_r; js_decl_r; js_decl_r; js_decl_r
  clear ha0 hb0 hc0 hd0 he0 hf0 hg0 hh0
  -- Loop 3: 64 rounds
  refine exec_seq_forRange_tsForRange
    (fun (s : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) env =>
      let (h, g, f, e, d, c, b, a) := s
      envLookup env "st" = some (.arr (st.map jsNumOfNat)) ∧
      envLookup env "w" = some (.arr (w1.map jsNumOfNat)) ∧
      envLookup env "a" = some (jsNumOfNat a) ∧ envLookup env "b" = some (jsNumOfNat b) ∧
      envLookup env "c" = some (jsNumOfNat c) ∧ envLookup env "d" = some (jsNumOfNat d) ∧
      envLookup env "e" = some (jsNumOfNat e) ∧ envLookup env "f" = some (jsNumOfNat f) ∧
      envLookup env "g" = some (jsNumOfNat g) ∧ envLookup env "h" = some (jsNumOfNat h) ∧
      envLookup env "K256" = none)
    (eval_num 64) hloop
    ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none⟩
    ?_ ?_
  · intro t ⟨h, g, f, e, d, c, b, a⟩ s' env ht ⟨hst, hw, ha, hb, hc, hd, he, hf, hg, hh, hk⟩ hstep
    ts_unwrap hstep
    apply Exists.intro; constructor
    · js_decl_r; js_decl_r; js_decl_r; js_decl_r; js_decl_r; js_decl_r
      js_assign; js_assign; js_assign; js_assign; js_assign; js_assign; js_assign; js_assign
      exact exec_nil
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none⟩
  intro e3 ⟨hst3, _, ha3, hb3, hc3, hd3, he3, hf3, hg3, hh3, _⟩
  js_ret


private theorem eval_primToByteBig {env e1 e2 v len out}
    (h1 : EvalTo distProgram distGlobals env e1 (.big (Int.ofNat v)))
    (h2 : EvalTo distProgram distGlobals env e2 (jsNumOfNat len))
    (hts : Generated.Primitives.primToByteBig v len = .ok out) :
    EvalTo distProgram distGlobals env (.call "primToByteBig" [e1, e2]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (primToByteBig_runsTo v len out hts)

private theorem eval_sha256Pad {env e1 msg out}
    (h1 : EvalTo distProgram distGlobals env e1 (.bytes msg))
    (hts : Generated.Primitives.sha256Pad msg = .ok out) :
    EvalTo distProgram distGlobals env (.call "sha256Pad" [e1]) (.bytes out) :=
  eval_call_fn (evalList_cons h1 evalList_nil) rfl (sha256Pad_runsTo msg out hts)

private theorem eval_sha256Compress {env e1 e2 st blk out}
    (h1 : EvalTo distProgram distGlobals env e1 (.arr (st.map jsNumOfNat)))
    (h2 : EvalTo distProgram distGlobals env e2 (.bytes blk))
    (hts : Generated.Primitives.sha256Compress st blk = .ok out) :
    EvalTo distProgram distGlobals env (.call "sha256Compress" [e1, e2]) (.arr (out.map jsNumOfNat)) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (sha256Compress_runsTo st blk out hts)

/-! ## 5. sha256Core -/

theorem sha256Core_runsTo (msg out : Bytes)
    (hts : Generated.Primitives.sha256Core msg = .ok out) :
    RunsTo distProgram distGlobals "sha256Core" [.bytes msg] (.bytes out) := by
  unfold Generated.Primitives.sha256Core at hts
  ts_step hts p hp; ts_step hts plen hplen; ts_step hts blocks hblocks
  ts_step hts stF hfor; ts_step hts chunks hchunks
  apply runsTo_intro (f := fn_sha256Core) rfl rfl
  dsimp only [fn_sha256Core]
  js_straight_with [eval_sha256Pad]
  refine exec_seq_forRange_tsForRange
    (fun st env => envLookup env "p" = some (.bytes p) ∧ envLookup env "st" = some (.arr (st.map jsNumOfNat)))
    (by js_eval) hfor ⟨by js_lookup, by js_lookup⟩ ?_ ?_
  · intro k st st' env hk ⟨hpv, hst⟩ hstep
    ts_unwrap hstep; ts_dedup
    apply Exists.intro; constructor
    · js_straight_with [eval_sha256Compress]
    · exact ⟨by js_lookup, by js_lookup⟩
  intro e1 ⟨_, hst1⟩
  js_straight
  refine exec_seq_forRange_tsMapRange
    (fun acc env => envLookup env "st" = some (.arr (stF.map jsNumOfNat)) ∧ envLookup env "chunks" = some (.arr (acc.map JSVal.bytes)))
    (eval_num 8) hchunks ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup⟩
  · intro i acc v env hi ⟨hst, hch⟩ hstep
    ts_unwrap hstep; ts_dedup
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  intro e2 ⟨_, hch2⟩
  js_straight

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

/-! ## 7. sha512Compress -/

set_option maxHeartbeats 400000 in
theorem sha512Compress_runsTo (stHi stLo : List Nat) (block : Bytes) (out : U64State)
    (hts : Generated.Primitives.sha512Compress stHi stLo block = .ok out) :
    RunsTo distProgram distGlobals "sha512Compress"
      [.arr (stHi.map jsNumOfNat), .arr (stLo.map jsNumOfNat), .bytes block] (encU64State out) := by
  unfold Generated.Primitives.sha512Compress at hts
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨wHi0, wLo0⟩, hw0, hts⟩
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨wLo1, wHi1⟩, hw1, hts⟩
  ts_step hts ah0 hah0; ts_step hts al0 hal0; ts_step hts bh0 hbh0; ts_step hts bl0 hbl0
  ts_step hts ch0 hch0; ts_step hts cl0 hcl0; ts_step hts dh0 hdh0; ts_step hts dl0 hdl0
  ts_step hts eh0 heh0; ts_step hts el0 hel0; ts_step hts fh0 hfh0; ts_step hts fl0 hfl0
  ts_step hts gh0 hgh0; ts_step hts gl0 hgl0; ts_step hts hh0 hhh0; ts_step hts hl0 hhl0
  have _ht := bind_ok_ts hts; clear hts
  rcases _ht with ⟨⟨hhF, hlF, ghF, glF, fhF, flF, elF, ehF, dhF, dlF, chF, clF, bhF, blF, alF, ahF⟩, hloop, hts⟩
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨outLo, outHi⟩, hout, hts⟩
  ts_unwrap hts
  apply runsTo_intro (f := fn_sha512Compress) rfl rfl
  dsimp only [fn_sha512Compress]
  js_straight
  -- Loop 1: 16 words
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "stHi" = some (.arr (stHi.map jsNumOfNat)) ∧
      envLookup env "stLo" = some (.arr (stLo.map jsNumOfNat)) ∧
      envLookup env "block" = some (.bytes block) ∧
      envLookup env "wHi" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "wLo" = some (.arr (s.2.map jsNumOfNat)) ∧
      envLookup env "K512_HI" = none ∧ envLookup env "K512_LO" = none)
    (eval_num 16) hw0
    ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none⟩ ?_ ?_
  · intro i ⟨wh, wl⟩ s' env hi ⟨hsh, hsl, hblk, hwh, hwl, hk1, hk2⟩ hstep
    ts_unwrap hstep; ts_dedup
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none⟩
  intro e1 ⟨hsh1, hsl1, _, hwh1, hwl1, hk1_1, hk2_1⟩
  -- Loop 2: 64 schedule words
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "stHi" = some (.arr (stHi.map jsNumOfNat)) ∧
      envLookup env "stLo" = some (.arr (stLo.map jsNumOfNat)) ∧
      envLookup env "wLo" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "wHi" = some (.arr (s.2.map jsNumOfNat)) ∧
      envLookup env "K512_HI" = none ∧ envLookup env "K512_LO" = none)
    (eval_num 64) hw1
    ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none⟩ ?_ ?_
  · intro t ⟨wl, wh⟩ s' env ht ⟨hsh, hsl, hwl, hwh, hk1, hk2⟩ hstep
    ts_unwrap hstep; ts_dedup
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none⟩
  intro e2 ⟨hsh2, hsl2, hwl2, hwh2, hk1_2, hk2_2⟩
  -- 16 state vars
  js_straight
  clear hah0 hal0 hbh0 hbl0 hch0 hcl0 hdh0 hdl0 heh0 hel0 hfh0 hfl0 hgh0 hgl0 hhh0 hhl0
  -- Loop 3: 80 rounds
  refine exec_seq_forRange_tsForRange
    (fun s env =>
      let (hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah) := s
      envLookup env "stHi" = some (.arr (stHi.map jsNumOfNat)) ∧
      envLookup env "stLo" = some (.arr (stLo.map jsNumOfNat)) ∧
      envLookup env "wHi" = some (.arr (wHi1.map jsNumOfNat)) ∧
      envLookup env "wLo" = some (.arr (wLo1.map jsNumOfNat)) ∧
      envLookup env "ah" = some (jsNumOfNat ah) ∧ envLookup env "al" = some (jsNumOfNat al) ∧
      envLookup env "bh" = some (jsNumOfNat bh) ∧ envLookup env "bl" = some (jsNumOfNat bl) ∧
      envLookup env "ch" = some (jsNumOfNat ch) ∧ envLookup env "cl" = some (jsNumOfNat cl) ∧
      envLookup env "dh" = some (jsNumOfNat dh) ∧ envLookup env "dl" = some (jsNumOfNat dl) ∧
      envLookup env "eh" = some (jsNumOfNat eh) ∧ envLookup env "el" = some (jsNumOfNat el) ∧
      envLookup env "fh" = some (jsNumOfNat fh) ∧ envLookup env "fl" = some (jsNumOfNat fl) ∧
      envLookup env "gh" = some (jsNumOfNat gh) ∧ envLookup env "gl" = some (jsNumOfNat gl) ∧
      envLookup env "hh" = some (jsNumOfNat hh) ∧ envLookup env "hl" = some (jsNumOfNat hl) ∧
      envLookup env "K512_HI" = none ∧ envLookup env "K512_LO" = none)
    (eval_num 80) hloop ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup,
           by js_lookup, by js_lookup, by js_lookup, by js_lookup,
           by js_lookup, by js_lookup, by js_lookup, by js_lookup,
           by js_lookup, by js_lookup, by js_lookup, by js_lookup,
           by js_lookup, by js_lookup, by js_lookup, by js_lookup,
           by js_lookup_none, by js_lookup_none⟩
  · intro t ⟨hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah⟩ s' env ht
      ⟨hsh, hsl, hwh, hwl, hah, hal, hbh, hbl, hch, hcl, hdh, hdl, heh, hel, hfh, hfl, hgh, hgl, hhh, hhl, hk1, hk2⟩ hstep
    ts_unwrap hstep; ts_dedup
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup,
             by js_lookup, by js_lookup, by js_lookup, by js_lookup,
             by js_lookup, by js_lookup, by js_lookup, by js_lookup,
             by js_lookup, by js_lookup, by js_lookup, by js_lookup,
             by js_lookup, by js_lookup, by js_lookup, by js_lookup,
             by js_lookup_none, by js_lookup_none⟩
  intro e3 ⟨hsh3, hsl3, _, _, hah3, hal3, hbh3, hbl3, hch3, hcl3, hdh3, hdl3, heh3, hel3, hfh3, hfl3, hgh3, hgl3, hhh3, hhl3, _, _⟩
  js_straight
  -- Loop 4: 8 state additions
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "stHi" = some (.arr (stHi.map jsNumOfNat)) ∧
      envLookup env "stLo" = some (.arr (stLo.map jsNumOfNat)) ∧
      envLookup env "addH" = some (.arr ([ahF, bhF, chF, dhF, ehF, fhF, ghF, hhF].map jsNumOfNat)) ∧
      envLookup env "addL" = some (.arr ([alF, blF, clF, dlF, elF, flF, glF, hlF].map jsNumOfNat)) ∧
      envLookup env "outLo" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "outHi" = some (.arr (s.2.map jsNumOfNat)))
    (eval_num 8) hout
    ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro i ⟨ol, oh⟩ s' env hi ⟨hsh, hsl, hadH, hadL, hol, hoh⟩ hstep
    ts_unwrap hstep; ts_dedup
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  intro e4 ⟨_, _, _, _, hol4, hoh4⟩
  unfold encU64State
  js_straight

private theorem eval_sha512Compress {env e1 e2 e3 stHi stLo blk out}
    (h1 : EvalTo distProgram distGlobals env e1 (.arr (stHi.map jsNumOfNat)))
    (h2 : EvalTo distProgram distGlobals env e2 (.arr (stLo.map jsNumOfNat)))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes blk))
    (hts : Generated.Primitives.sha512Compress stHi stLo blk = .ok out) :
    EvalTo distProgram distGlobals env (.call "sha512Compress" [e1, e2, e3]) (encU64State out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 evalList_nil))) rfl (sha512Compress_runsTo stHi stLo blk out hts)

/-! ## 8. sha512Core -/

theorem sha512Core_runsTo (msg out : Bytes)
    (hts : Generated.Primitives.sha512Core msg = .ok out) :
    RunsTo distProgram distGlobals "sha512Core" [.bytes msg] (.bytes out) := by
  unfold Generated.Primitives.sha512Core at hts
  ts_step hts p hp; ts_step hts plen hplen; ts_step hts blocks hblocks
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨stHiF, stLoF⟩, hfor, hts⟩
  ts_step hts chunks hchunks
  apply runsTo_intro (f := fn_sha512Core) rfl rfl
  dsimp only [fn_sha512Core]
  js_straight_with [eval_sha512Pad]
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "p" = some (.bytes p) ∧
      envLookup env "stHi" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "stLo" = some (.arr (s.2.map jsNumOfNat)))
    (by js_eval) hfor ⟨by js_lookup, by js_lookup, by js_lookup⟩ ?_ ?_
  · intro k ⟨sh, sl⟩ s' env hk ⟨hpv, hsh, hsl⟩ hstep
    ts_unwrap hstep; ts_dedup
    apply Exists.intro; constructor
    · js_straight_with [eval_sha512Compress]
    · exact ⟨by js_lookup, by js_lookup, by js_lookup⟩
  intro e1 ⟨_, hsh1, hsl1⟩
  js_straight
  refine exec_seq_forRange_tsMapRange
    (fun acc env =>
      envLookup env "stHi" = some (.arr (stHiF.map jsNumOfNat)) ∧
      envLookup env "stLo" = some (.arr (stLoF.map jsNumOfNat)) ∧
      envLookup env "chunks" = some (.arr (acc.map JSVal.bytes)))
    (eval_num 8) hchunks ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup⟩
  · intro i acc v env hi ⟨hsh, hsl, hch⟩ hstep
    ts_unwrap hstep; ts_dedup
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  intro e2 ⟨_, _, hch2⟩
  js_straight




private theorem exec_single {prog globals env s env'} (h : ExecStmtTo prog globals env s (.cont env')) :
    ExecTo prog globals env [s] (.cont env') := exec_seq h exec_nil

private theorem bind_pure_ts {α : Type} (x : TSM α) : (x >>= pure) = x := by cases x <;> rfl

/-! ## 9. keccakRound -/

private theorem keccak_rot_lt64 {src rot : Nat}
    (h : tsArrGet Generated.Primitives.KECCAK_ROT src = .ok rot) : rot < 64 := by
  unfold tsArrGet at h; split at h <;> cases h
  have hall : Generated.Primitives.KECCAK_ROT.all (· < 64) = true := by decide
  have hmem : Generated.Primitives.KECCAK_ROT[src]'(by assumption) ∈ Generated.Primitives.KECCAK_ROT :=
    List.getElem_mem _
  have := (List.all_eq_true.mp hall) _ hmem
  simpa using this

private theorem keccak_rc_hi_safe {r v : Nat}
    (h : tsArrGet Generated.Primitives.KECCAK_RC_HI r = .ok v) : r ≤ MAX_SAFE := by
  unfold tsArrGet at h; split at h <;> cases h
  rename_i hlt
  have hlen : Generated.Primitives.KECCAK_RC_HI.length = 24 := rfl
  unfold MAX_SAFE; omega

theorem keccakRound_runsTo (hi lo : List Nat) (r : Nat) (out : U64State)
    (hts : Generated.Primitives.keccakRound hi lo r = .ok out) :
    RunsTo distProgram distGlobals "keccakRound"
      [.arr (hi.map jsNumOfNat), .arr (lo.map jsNumOfNat), jsNumOfNat r] (encU64State out) := by
  unfold Generated.Primitives.keccakRound at hts
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨cHi, cLo⟩, hc, hts⟩
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨dHi, dLo⟩, hd, hts⟩
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨bHi, bLo⟩, hb, hts⟩
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨nHi, nLo⟩, hn, hts⟩
  ts_unwrap hts
  apply runsTo_intro (f := fn_keccakRound) rfl rfl
  dsimp only [fn_keccakRound]
  js_straight
  -- Loop 1: theta cHi/cLo
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "hi" = some (.arr (hi.map jsNumOfNat)) ∧
      envLookup env "lo" = some (.arr (lo.map jsNumOfNat)) ∧
      envLookup env "r" = some (jsNumOfNat r) ∧
      envLookup env "cHi" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "cLo" = some (.arr (s.2.map jsNumOfNat)) ∧
      envLookup env "KECCAK_ROT" = none ∧
      envLookup env "KECCAK_RC_HI" = none ∧
      envLookup env "KECCAK_RC_LO" = none)
    (eval_num 5) hc ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
  · intro x ⟨ch, cl⟩ s' env hx ⟨hhi, hlo, hr, hch, hcl, hk1, hk2, hk3⟩ hstep
    clear hc hd hb hn
    ts_unwrap hstep; ts_dedup
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
  intro e1 ⟨hhi1, hlo1, hr1, hcHi1, hcLo1, hk1_1, hk2_1, hk3_1⟩
  js_straight
  -- Loop 2: theta dHi/dLo
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "hi" = some (.arr (hi.map jsNumOfNat)) ∧
      envLookup env "lo" = some (.arr (lo.map jsNumOfNat)) ∧
      envLookup env "r" = some (jsNumOfNat r) ∧
      envLookup env "cHi" = some (.arr (cHi.map jsNumOfNat)) ∧
      envLookup env "cLo" = some (.arr (cLo.map jsNumOfNat)) ∧
      envLookup env "dHi" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "dLo" = some (.arr (s.2.map jsNumOfNat)) ∧
      envLookup env "KECCAK_ROT" = none ∧
      envLookup env "KECCAK_RC_HI" = none ∧
      envLookup env "KECCAK_RC_LO" = none)
    (eval_num 5) hd ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
  · intro x ⟨dh, dl⟩ s' env hx ⟨hhi, hlo, hr, hch, hcl, hdh, hdl, hk1, hk2, hk3⟩ hstep
    clear hc hd hb hn
    ts_unwrap hstep; ts_dedup
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
  intro e2 ⟨hhi2, hlo2, hr2, _, _, hdHi2, hdLo2, hk1_2, hk2_2, hk3_2⟩
  js_straight
  -- Loop 3: rho + pi (25 lanes)
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "hi" = some (.arr (hi.map jsNumOfNat)) ∧
      envLookup env "lo" = some (.arr (lo.map jsNumOfNat)) ∧
      envLookup env "r" = some (jsNumOfNat r) ∧
      envLookup env "dHi" = some (.arr (dHi.map jsNumOfNat)) ∧
      envLookup env "dLo" = some (.arr (dLo.map jsNumOfNat)) ∧
      envLookup env "bHi" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "bLo" = some (.arr (s.2.map jsNumOfNat)) ∧
      envLookup env "KECCAK_ROT" = none ∧
      envLookup env "KECCAK_RC_HI" = none ∧
      envLookup env "KECCAK_RC_LO" = none)
    (eval_num 25) hb ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
  · intro i ⟨bh, bl⟩ s' env hiLt ⟨hhi, hlo, hr, hdh, hdl, hbh, hbl, hk1, hk2, hk3⟩ hstep
    clear hc hd hb hn
    ts_step hstep x hx; ts_step hstep y hy
    ts_step hstep t51 ht51; ts_step hstep t52 ht52; ts_step hstep t53 ht53
    ts_step hstep t54 ht54; ts_step hstep src hsrc
    ts_step hstep el56 hel56; ts_step hstep t57 ht57; ts_step hstep el58 hel58
    ts_step hstep t59 ht59; ts_step hstep th hth
    ts_step hstep el61 hel61; ts_step hstep t62 ht62; ts_step hstep el63 hel63
    ts_step hstep t64 ht64; ts_step hstep tl htl
    ts_step hstep rot hrot
    have hrotLt : rot < 64 := keccak_rot_lt64 hrot
    have hrotS : rot ≤ MAX_SAFE := by unfold MAX_SAFE; omega
    ts_dedup
    by_cases h0 : rot = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte] at hstep
      ts_unwrap hstep
      apply Exists.intro; constructor
      · js_straight
        refine exec_seq (exec_if_true ?_ (by js_straight)) exec_nil
        rw [show true = (rot == 0) by simp [h0]]
        js_eval
      · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
    · have h0f : (rot == 0) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases h32 : rot < 32
      · simp only [h32, ↓reduceIte] at hstep
        ts_unwrap hstep; ts_dedup
        apply Exists.intro; constructor
        · js_straight
          refine exec_single (exec_if_false (by rw [← h0f]; js_eval) (exec_single (exec_if_true (by rw [show true = decide (rot < 32) by simp [h32]]; js_eval) (by js_straight))))
        · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
      · simp only [h32, ↓reduceIte] at hstep
        ts_unwrap hstep; ts_dedup
        apply Exists.intro; constructor
        · js_straight
          refine exec_single (exec_if_false (by rw [← h0f]; js_eval) (exec_single (exec_if_false (by rw [show false = decide (rot < 32) by simp [h32]]; js_eval) (by js_straight))))
        · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none, by js_lookup_none⟩
  intro e3 ⟨_, _, hr3, _, _, hbHi3, hbLo3, _, hk2_3, hk3_3⟩
  js_straight
  -- Loop 4: chi + iota (25 lanes)
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "r" = some (jsNumOfNat r) ∧
      envLookup env "bHi" = some (.arr (bHi.map jsNumOfNat)) ∧
      envLookup env "bLo" = some (.arr (bLo.map jsNumOfNat)) ∧
      envLookup env "nHi" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "nLo" = some (.arr (s.2.map jsNumOfNat)) ∧
      envLookup env "KECCAK_RC_HI" = none ∧
      envLookup env "KECCAK_RC_LO" = none)
    (eval_num 25) hn ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup_none, by js_lookup_none⟩
  · intro i ⟨nh, nl⟩ s' env hiLt ⟨hr, hbh, hbl, hnh, hnl, hk2, hk3⟩ hstep
    clear hc hd hb hn
    ts_step hstep d88 hd88; ts_step hstep row hrow
    ts_step hstep t90 ht90; ts_step hstep t91 ht91; ts_step hstep i1 hi1
    ts_step hstep t93 ht93; ts_step hstep t94 ht94; ts_step hstep i2 hi2
    ts_step hstep el96 hel96; ts_step hstep el97 hel97; ts_step hstep n98 hn98; ts_step hstep u99 hu99
    ts_step hstep el100 hel100; ts_step hstep t101 ht101; ts_step hstep t102 ht102; ts_step hstep vh hvh
    ts_step hstep el104 hel104; ts_step hstep el105 hel105; ts_step hstep n106 hn106; ts_step hstep u107 hu107
    ts_step hstep el108 hel108; ts_step hstep t109 ht109; ts_step hstep t110 ht110; ts_step hstep vl hvl
    have hiS : i ≤ MAX_SAFE := by unfold MAX_SAFE; omega
    by_cases h0 : i = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte] at hstep
      ts_step hstep rcHi hrcHi
      have hrS : r ≤ MAX_SAFE := keccak_rc_hi_safe hrcHi
      ts_unwrap hstep; ts_dedup
      apply Exists.intro; constructor
      · js_straight
        refine exec_seq (exec_if_true ?_ (by js_straight)) exec_nil
        rw [show true = (i == 0) by simp [h0]]; js_eval
      · exact ⟨by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none⟩
    · have h0f : (i == 0) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hstep
      ts_unwrap hstep; ts_dedup
      apply Exists.intro; constructor
      · js_straight
        refine exec_seq (exec_if_false ?_ (by js_straight)) exec_nil
        rw [← h0f]; js_eval
      · exact ⟨by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup, by js_lookup_none, by js_lookup_none⟩
  intro e4 ⟨_, _, _, hnHi4, hnLo4, _, _⟩
  unfold encU64State
  js_straight

private theorem eval_keccakRound {env e1 e2 e3 hi lo r out}
    (h1 : EvalTo distProgram distGlobals env e1 (.arr (hi.map jsNumOfNat)))
    (h2 : EvalTo distProgram distGlobals env e2 (.arr (lo.map jsNumOfNat)))
    (h3 : EvalTo distProgram distGlobals env e3 (jsNumOfNat r))
    (hts : Generated.Primitives.keccakRound hi lo r = .ok out) :
    EvalTo distProgram distGlobals env (.call "keccakRound" [e1, e2, e3]) (encU64State out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 evalList_nil))) rfl (keccakRound_runsTo hi lo r out hts)

/-! ## 10. keccakPermute -/

theorem keccakPermute_runsTo (aHi aLo : List Nat) (out : U64State)
    (hts : Generated.Primitives.keccakPermute aHi aLo = .ok out) :
    RunsTo distProgram distGlobals "keccakPermute"
      [.arr (aHi.map jsNumOfNat), .arr (aLo.map jsNumOfNat)] (encU64State out) := by
  unfold Generated.Primitives.keccakPermute at hts
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨hiF, loF⟩, hfor, hts⟩
  ts_unwrap hts
  apply runsTo_intro (f := fn_keccakPermute) rfl rfl
  dsimp only [fn_keccakPermute]
  js_straight
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "hi" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "lo" = some (.arr (s.2.map jsNumOfNat)))
    (eval_num 24) hfor ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup⟩
  · intro r ⟨hi, lo⟩ s' env hr ⟨hhi, hlo⟩ hstep
    ts_unwrap hstep
    apply Exists.intro; constructor
    · js_straight_with [eval_keccakRound]
    · exact ⟨by js_lookup, by js_lookup⟩
  intro e1 ⟨hhi1, hlo1⟩
  unfold encU64State
  js_straight

private theorem eval_keccakPermute {env e1 e2 aHi aLo out}
    (h1 : EvalTo distProgram distGlobals env e1 (.arr (aHi.map jsNumOfNat)))
    (h2 : EvalTo distProgram distGlobals env e2 (.arr (aLo.map jsNumOfNat)))
    (hts : Generated.Primitives.keccakPermute aHi aLo = .ok out) :
    EvalTo distProgram distGlobals env (.call "keccakPermute" [e1, e2]) (encU64State out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 evalList_nil)) rfl (keccakPermute_runsTo aHi aLo out hts)

/-! ## 11. keccakAbsorbBlock -/

theorem keccakAbsorbBlock_runsTo (hi lo : List Nat) (block : Bytes) (out : U64State)
    (hts : Generated.Primitives.keccakAbsorbBlock hi lo block = .ok out) :
    RunsTo distProgram distGlobals "keccakAbsorbBlock"
      [.arr (hi.map jsNumOfNat), .arr (lo.map jsNumOfNat), .bytes block] (encU64State out) := by
  unfold Generated.Primitives.keccakAbsorbBlock at hts
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨xHi, xLo⟩, hfor, hts⟩
  apply runsTo_intro (f := fn_keccakAbsorbBlock) rfl rfl
  dsimp only [fn_keccakAbsorbBlock]
  js_straight
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "hi" = some (.arr (hi.map jsNumOfNat)) ∧
      envLookup env "lo" = some (.arr (lo.map jsNumOfNat)) ∧
      envLookup env "block" = some (.bytes block) ∧
      envLookup env "xHi" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "xLo" = some (.arr (s.2.map jsNumOfNat)))
    (eval_num 25) hfor ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro lane ⟨xh, xl⟩ s' env hlane ⟨hhi, hlo, hblk, hxh, hxl⟩ hstep
    clear hfor
    have hlaneS : lane ≤ MAX_SAFE := by unfold MAX_SAFE; omega
    by_cases h17 : lane < 17
    · simp only [h17, ↓reduceIte] at hstep
      ts_unwrap hstep; ts_dedup
      apply Exists.intro; constructor
      · refine exec_seq (exec_if_true ?_ (by js_straight)) exec_nil
        rw [show true = decide (lane < 17) by simp [h17]]; js_eval
      · exact ⟨by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
    · simp only [h17, ↓reduceIte] at hstep
      ts_unwrap hstep; ts_dedup
      apply Exists.intro; constructor
      · refine exec_seq (exec_if_false ?_ (by js_straight)) exec_nil
        rw [show false = decide (lane < 17) by simp [h17]]; js_eval
      · exact ⟨by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  intro e1 ⟨_, _, _, hxHi1, hxLo1⟩
  js_straight_with [eval_keccakPermute]

private theorem eval_keccakAbsorbBlock {env e1 e2 e3 hi lo blk out}
    (h1 : EvalTo distProgram distGlobals env e1 (.arr (hi.map jsNumOfNat)))
    (h2 : EvalTo distProgram distGlobals env e2 (.arr (lo.map jsNumOfNat)))
    (h3 : EvalTo distProgram distGlobals env e3 (.bytes blk))
    (hts : Generated.Primitives.keccakAbsorbBlock hi lo blk = .ok out) :
    EvalTo distProgram distGlobals env (.call "keccakAbsorbBlock" [e1, e2, e3]) (encU64State out) :=
  eval_call_fn (evalList_cons h1 (evalList_cons h2 (evalList_cons h3 evalList_nil))) rfl (keccakAbsorbBlock_runsTo hi lo blk out hts)

/-! ## 12. shake256Core -/

theorem shake256Core_runsTo (msg : Bytes) (outLen : Nat) (out : Bytes)
    (hts : Generated.Primitives.shake256Core msg outLen = .ok out) :
    RunsTo distProgram distGlobals "shake256Core" [.bytes msg, jsNumOfNat outLen] (.bytes out) := by
  unfold Generated.Primitives.shake256Core at hts
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨initHi, initLo⟩, hinit, hts⟩
  ts_step hts len1 hlen1; ts_step hts fullBlocks hfb
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨hi1, lo1⟩, habs, hts⟩
  ts_step hts len8 hlen8; ts_step hts t9 ht9; ts_step hts rem hrem
  have hleneq : len8 = len1 := by rw [hlen1] at hlen8; cases hlen8; rfl
  subst hleneq; clear hlen8
  ts_step hts tailNums htail; ts_step hts r19 hr19; ts_step hts fin hfin
  have _ht := bind_ok_ts hts; clear hts; rcases _ht with ⟨⟨hiF, loF, posF, outNums⟩, hsqz, hts⟩
  apply runsTo_intro (f := fn_shake256Core) rfl rfl
  dsimp only [fn_shake256Core]
  js_straight
  -- Loop 1: 25 zeros
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "msg" = some (.bytes msg) ∧
      envLookup env "outLen" = some (jsNumOfNat outLen) ∧
      envLookup env "initHi" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "initLo" = some (.arr (s.2.map jsNumOfNat)))
    (eval_num 25) hinit ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro i ⟨ih, il⟩ s' env hiLt ⟨hmsg, hol, hih, hil⟩ hstep
    ts_unwrap hstep
    apply Exists.intro; constructor
    · js_straight
    · exact ⟨by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  intro e1 ⟨hmsg1, hol1, hih1, hil1⟩
  js_straight
  -- Loop 2: fullBlocks absorb
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat) env =>
      envLookup env "msg" = some (.bytes msg) ∧
      envLookup env "outLen" = some (jsNumOfNat outLen) ∧
      envLookup env "fullBlocks" = some (jsNumOfNat fullBlocks) ∧
      envLookup env "hi" = some (.arr (s.1.map jsNumOfNat)) ∧
      envLookup env "lo" = some (.arr (s.2.map jsNumOfNat)))
    (by js_eval) habs ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro b ⟨hi, lo⟩ s' env hbLt ⟨hmsg, hol, hfbv, hhi, hlo⟩ hstep
    clear hinit habs htail hsqz
    ts_unwrap hstep; ts_dedup
    apply Exists.intro; constructor
    · js_straight_with [eval_keccakAbsorbBlock]
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  intro e2 ⟨hmsg2, hol2, hfb2, hhi2, hlo2⟩
  js_straight
  -- Loop 3: 136 tail padding bytes
  refine exec_seq_forRange_tsMapRange
    (fun acc env =>
      envLookup env "msg" = some (.bytes msg) ∧
      envLookup env "outLen" = some (jsNumOfNat outLen) ∧
      envLookup env "fullBlocks" = some (jsNumOfNat fullBlocks) ∧
      envLookup env "rem" = some (jsNumOfNat rem) ∧
      envLookup env "hi" = some (.arr (hi1.map jsNumOfNat)) ∧
      envLookup env "lo" = some (.arr (lo1.map jsNumOfNat)) ∧
      envLookup env "tailNums" = some (.arr (acc.map jsNumOfNat)))
    (eval_num 136) htail ?_ ?_ ?_
  · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro i acc v env hiLt ⟨hmsg, hol, hfbv, hremv, hhi, hlo, htn⟩ hstep
    clear hinit habs htail hsqz
    have hiS : i ≤ MAX_SAFE := by unfold MAX_SAFE; omega
    have hremS : rem ≤ MAX_SAFE := safe_of_tsSub hrem
    -- Evaluate each of the 3 ternary branches cleanly by splitting on the conditions!
    have hbaseStep : ∃ base, base < 2 ^ 31 ∧
        EvalTo distProgram distGlobals (envSet env "i" (jsNumOfNat i))
          (.cond (.binop .lt (.var "i") (.var "rem"))
            (.index (.var "msg") (.binop .add (.binop .mul (.var "fullBlocks") (.num 136)) (.var "i")))
            (.num 0))
          (jsNumOfNat base) ∧
        (if (i == rem) = true then do let x ← tsBitXor32 base 31; (if (i == 135) = true then tsBitXor32 x 128 else pure x)
         else (if (i == 135) = true then tsBitXor32 base 128 else pure base)) = .ok v := by
      dsimp only at hstep
      by_cases h1 : i < rem
      · simp only [h1, ↓reduceIte] at hstep
        ts_step hstep base hbase
        ts_step hbase t11 ht11; ts_step hbase t12 ht12; ts_dedup
        refine ⟨base, lt_2p31_of_bytesGet hbase, ?_, by simpa [bind_pure_ts] using hstep⟩
        refine eval_cond_true ?_ ?_
        · rw [show true = decide (i < rem) by simp [h1]]; js_eval
        · js_eval
      · simp only [h1, ↓reduceIte] at hstep
        refine ⟨0, by omega, ?_, by simpa [bind_pure_ts] using hstep⟩
        refine eval_cond_false ?_ (eval_num 0)
        rw [show false = decide (i < rem) by simp [h1]]; js_eval
    rcases hbaseStep with ⟨base, hbaseLt, hbaseEv, hstep2⟩
    have hwdStep : ∃ wd, wd < 2 ^ 31 ∧
        EvalTo distProgram distGlobals (envDecl (envSet env "i" (jsNumOfNat i)) "base" (jsNumOfNat base))
          (.cond (.binop .eq (.var "i") (.var "rem")) (.binop .bitXor (.var "base") (.num 31)) (.var "base"))
          (jsNumOfNat wd) ∧
        (if (i == 135) = true then tsBitXor32 wd 128 else pure wd) = .ok v := by
      by_cases h2 : i = rem
      · simp only [show (i == rem) = true by simp [h2], ↓reduceIte] at hstep2
        ts_step hstep2 wd hwd
        have hwdLt : wd < 2 ^ 31 := by unfold tsBitXor32 at hwd; split at hwd <;> cases hwd; exact Nat.xor_lt_two_pow hbaseLt (by decide)
        refine ⟨wd, hwdLt, ?_, hstep2⟩
        refine eval_cond_true ?_ (by js_eval)
        rw [show true = (i == rem) by simp [h2]]; js_eval
      · have h2f : (i == rem) = false := beq_false_of_ne h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hstep2
        refine ⟨base, hbaseLt, ?_, hstep2⟩
        refine eval_cond_false ?_ (by js_eval)
        rw [← h2f]; js_eval
    rcases hwdStep with ⟨wd, hwdLt, hwdEv, hstep3⟩
    have hwfEv : EvalTo distProgram distGlobals
        (envDecl (envDecl (envSet env "i" (jsNumOfNat i)) "base" (jsNumOfNat base)) "withDomain" (jsNumOfNat wd))
        (.cond (.binop .eq (.var "i") (.num 135)) (.binop .bitXor (.var "withDomain") (.num 128)) (.var "withDomain"))
        (jsNumOfNat v) := by
      by_cases h3 : i = 135
      · simp only [h3, beq_self_eq_true, ↓reduceIte] at hstep3
        refine eval_cond_true ?_ (by js_eval)
        rw [show true = (i == 135) by simp [h3]]; js_eval
      · have h3f : (i == 135) = false := beq_false_of_ne h3
        simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hstep3; cases hstep3
        refine eval_cond_false ?_ (by js_eval)
        rw [← h3f]; js_eval
    apply Exists.intro; constructor
    · refine exec_seq (exec_decl hbaseEv) (exec_seq (exec_decl hwdEv) (exec_seq (exec_decl hwfEv) (by js_straight)))
    · exact ⟨by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  intro e3 ⟨_, hol3, _, _, hhi3, hlo3, htn3⟩
  js_straight_with [eval_keccakAbsorbBlock]
  -- Loop 4: squeeze outLen bytes
  refine exec_seq_forRange_tsForRange
    (fun (s : List Nat × List Nat × Nat × List Nat) env =>
      let (hi, lo, pos, outNums) := s
      pos ≤ 136 ∧
      envLookup env "hi" = some (.arr (hi.map jsNumOfNat)) ∧
      envLookup env "lo" = some (.arr (lo.map jsNumOfNat)) ∧
      envLookup env "pos" = some (jsNumOfNat pos) ∧
      envLookup env "outNums" = some (.arr (outNums.map jsNumOfNat)))
    (by js_eval) hsqz ?_ ?_ ?_
  · exact ⟨by omega, by js_lookup, by js_lookup, by js_lookup, by js_lookup⟩
  · intro i ⟨hi, lo, pos, outN⟩ s' env hiLt ⟨hposLe, hhi, hlo, hpos, houtN⟩ hstep
    clear hinit habs htail hsqz
    have hposS : pos ≤ MAX_SAFE := by unfold MAX_SAFE; omega
    dsimp only at hstep
    -- Split on pos == 136 first (unfolds Lean do join-point!)
    have hstepIf : ∃ hi' lo' pos' eMid,
        pos' < 136 ∧
        ExecStmtTo distProgram distGlobals (envSet env "i" (jsNumOfNat i))
          (.ifStmt (.binop .eq (.var "pos") (.num 136))
            [.decl "nxt" (.call "keccakPermute" [.var "hi", .var "lo"]),
             .assign "hi" (.prop (.var "nxt") "hi"),
             .assign "lo" (.prop (.var "nxt") "lo"),
             .assign "pos" (.num 0)] [])
          (.cont eMid) ∧
        envLookup eMid "hi" = some (.arr (hi'.map jsNumOfNat)) ∧
        envLookup eMid "lo" = some (.arr (lo'.map jsNumOfNat)) ∧
        envLookup eMid "pos" = some (jsNumOfNat pos') ∧
        envLookup eMid "outNums" = some (.arr (outN.map jsNumOfNat)) ∧
        (do
          let lane ← tsDivFloor pos' 8
          let bi ← tsMod pos' 8
          let word ← if bi < 4 then tsArrGet lo' lane else tsArrGet hi' lane
          let t27 ← tsMod bi 4
          let t28 ← tsMul t27 8
          let t29 ← tsUshr32 word t28
          let t30 ← tsBitAnd32 t29 255
          let posNext ← tsAdd pos' 1
          pure (hi', lo', posNext, outN ++ [t30])) = .ok s' := by
      by_cases h136 : pos = 136
      · simp only [h136, beq_self_eq_true, ↓reduceIte] at hstep
        ts_step hstep nxt hnxt
        refine ⟨nxt.hi, nxt.lo, 0, envSet (envSet (envSet (envDecl (envSet env "i" (jsNumOfNat i)) "nxt" (encU64State nxt)) "hi" (.arr (nxt.hi.map jsNumOfNat))) "lo" (.arr (nxt.lo.map jsNumOfNat))) "pos" (jsNumOfNat 0), by omega, ?_, ?_, ?_, ?_, ?_, by simpa [bind, Except.bind, pure, Except.pure] using hstep⟩
        · refine exec_if_true ?_ (by js_straight_with [eval_keccakPermute])
          rw [show true = (pos == 136) by simp [h136]]; js_eval
        · js_lookup
        · js_lookup
        · js_lookup
        · js_lookup
      · have h136f : (pos == 136) = false := beq_false_of_ne h136
        simp only [h136f, Bool.false_eq_true, ↓reduceIte] at hstep
        refine ⟨hi, lo, pos, envSet env "i" (jsNumOfNat i), by omega, ?_, by js_lookup, by js_lookup, by js_lookup, by js_lookup, by simpa [bind, Except.bind, pure, Except.pure] using hstep⟩
        refine exec_if_false ?_ exec_nil
        rw [← h136f]; js_eval
    rcases hstepIf with ⟨hi', lo', pos', eMid, hpos'Lt, hifExec, hhi', hlo', hpos', hout', hrest⟩
    ts_step hrest lane hlane; ts_step hrest bi hbi
    have hbiS : bi ≤ MAX_SAFE := safe_of_tsMod hbi
    have hwordStep : ∃ word,
        EvalTo distProgram distGlobals (envDecl (envDecl eMid "lane" (jsNumOfNat lane)) "bi" (jsNumOfNat bi))
          (.cond (.binop .lt (.var "bi") (.num 4)) (.index (.var "lo") (.var "lane")) (.index (.var "hi") (.var "lane")))
          (jsNumOfNat word) ∧
        (do
          let t27 ← tsMod bi 4
          let t28 ← tsMul t27 8
          let t29 ← tsUshr32 word t28
          let t30 ← tsBitAnd32 t29 255
          let posNext ← tsAdd pos' 1
          pure (hi', lo', posNext, outN ++ [t30])) = .ok s' := by
      by_cases h4 : bi < 4
      · simp only [h4, ↓reduceIte] at hrest
        ts_step hrest word hword
        refine ⟨word, ?_, hrest⟩
        refine eval_cond_true ?_ (by js_eval)
        rw [show true = decide (bi < 4) by simp [h4]]; js_eval
      · simp only [h4, ↓reduceIte] at hrest
        ts_step hrest word hword
        refine ⟨word, ?_, hrest⟩
        refine eval_cond_false ?_ (by js_eval)
        rw [show false = decide (bi < 4) by simp [h4]]; js_eval
    rcases hwordStep with ⟨word, hwordEv, htailStep⟩
    ts_step htailStep t27 ht27; ts_step htailStep t28 ht28; ts_step htailStep t29 ht29
    ts_step htailStep t30 ht30; ts_step htailStep posNext hposNext; cases htailStep
    have hposNextLe : posNext ≤ 136 := by
      unfold tsAdd at hposNext; split at hposNext <;> cases hposNext; omega
    apply Exists.intro; constructor
    · refine exec_seq hifExec (exec_seq (exec_decl (by js_eval)) (exec_seq (exec_decl (by js_eval)) (exec_seq (exec_decl hwordEv) (by js_straight))))
    · exact ⟨hposNextLe, by js_lookup, by js_lookup, by js_lookup, by rw [← eval_arr_push_map]; js_lookup⟩
  intro e4 ⟨_, _, _, _, hout4⟩
  js_straight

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
  ts_step hts la hla; ts_step hts lb hlb
  have hlaS : la ≤ MAX_SAFE := safe_of_tsBytesLen hla
  have hlbS : lb ≤ MAX_SAFE := safe_of_tsBytesLen hlb
  apply runsTo_intro (f := fn_bytesEqualCore) rfl rfl
  dsimp only [fn_bytesEqualCore]
  by_cases hne : la != lb
  · simp only [hne, ↓reduceIte] at hts; cases hts
    refine exec_seq_ret (exec_if_true ?_ (exec_seq_ret (exec_ret (eval_bool false))))
    rw [show true = (la != lb) by simp [hne]]; js_eval
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hts
    ts_step hts la3 hla3
    have heq : la3 = la := by rw [hla] at hla3; cases hla3; rfl
    subst heq; clear hla3
    ts_step hts diffF hfor; cases hts
    refine exec_seq (exec_if_false ?_ exec_nil) ?_
    · rw [show false = (la3 != lb) by cases h : (la3 != lb) <;> simp_all]; js_eval
    js_straight
    refine exec_seq_forRange_tsForRange
      (fun diff env =>
        diff < U32_LIMIT ∧
        envLookup env "a" = some (.bytes a) ∧
        envLookup env "b" = some (.bytes b) ∧
        envLookup env "diff" = some (jsNumOfNat diff))
      (by js_eval) hfor ?_ ?_ ?_
    · exact ⟨by unfold U32_LIMIT; omega, by js_lookup, by js_lookup, by js_lookup⟩
    · intro i diff diff' env hiLt ⟨hdiffLt, ha, hb, hd⟩ hstep
      clear hfor
      ts_unwrap hstep
      have hdiff'Lt : diff' < U32_LIMIT := u32_of_tsU32 (by assumption)
      apply Exists.intro; constructor
      · js_straight
      · exact ⟨hdiff'Lt, by js_lookup, by js_lookup, by js_lookup⟩
    intro e1 ⟨hdiffLt, _, _, hd1⟩
    have hdS : diffF ≤ MAX_SAFE := safe_of_u32 hdiffLt
    exact exec_seq_ret (exec_ret (by js_eval))



end CoreJS.BridgePrimitives
