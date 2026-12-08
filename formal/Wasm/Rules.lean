import Wasm.Eval
import Wasm.PrimitivesModule

/-!
# WebAssembly Operational Proof Rules, Memory Framing, and CT Loop Induction
-/

namespace Wasm.Rules

open Wasm
open Wasm.PrimitivesModule

/-! ## 0. Small Core Helpers -/

theorem lt_size_of_getElem?_eq_some {α : Type} {xs : Array α} {i : Nat} {v : α}
    (h : xs[i]? = some v) : i < xs.size := by
  match Nat.lt_or_ge i xs.size with
  | .inl hlt => exact hlt
  | .inr hge => rw [getElem?_neg xs i (Nat.not_lt.mpr hge)] at h; cases h

theorem getElem_of_getElem?_eq_some {α : Type} {xs : Array α} {i : Nat} {v : α}
    (h : xs[i]? = some v) (hlt : i < xs.size) : xs[i]'hlt = v := by
  rw [getElem?_pos xs i hlt] at h; exact Option.some.inj h

theorem set_eq_setIfInBounds {α : Type} (xs : Array α) (i : Nat) (v : α) (h : i < xs.size) :
    xs.set i v h = xs.set! i v := by
  simp [Array.set!, Array.setIfInBounds, h]

theorem getLsbD_zeroExtend' {w v : Nat} (x : BitVec w) (i : Nat) :
    (x.zeroExtend v).getLsbD i = (decide (i < v) && x.getLsbD i) :=
  BitVec.getLsbD_setWidth v x i

theorem getLsbD_truncate' {w v : Nat} (x : BitVec w) (i : Nat) :
    (x.truncate v).getLsbD i = (decide (i < v) && x.getLsbD i) :=
  BitVec.getLsbD_setWidth v x i

private theorem getLsbD_ge' {w : Nat} (x : BitVec w) (i : Nat) (h : w ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h)
  rw [Nat.div_eq_of_lt hlt]
  rfl

theorem getLsbD_zext_shl {w : Nat} (b : BitVec 8) (k j : Nat) (hj : j < w) :
    (b.zeroExtend w <<< k).getLsbD j =
      (decide (k ≤ j) && decide (j - k < 8) && b.getLsbD (j - k)) := by
  simp only [BitVec.getLsbD_shiftLeft, getLsbD_zeroExtend', hj, decide_true, Bool.true_and]
  by_cases h : j < k
  · simp [h, show ¬(k ≤ j) by omega]
  · by_cases h8 : j - k < 8
    · simp [h, h8, show k ≤ j by omega, show j - k < w by omega]
    · simp [h, h8, show k ≤ j by omega, show j - k < w by omega, getLsbD_ge' b (j - k) (by omega)]

/-! ## 1. Fuel Monotonicity -/

private theorem eval_mono_all (mod : Module) :
    ∀ f1 f2, f1 ≤ f2 →
      (∀ i st r, evalInstr mod f1 i st = .ok r → evalInstr mod f2 i st = .ok r) ∧
      (∀ b st r, evalLoop mod f1 b st = .ok r → evalLoop mod f2 b st = .ok r) ∧
      (∀ is st r, evalInstrs mod f1 is st = .ok r → evalInstrs mod f2 is st = .ok r) := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 _
    refine ⟨?_, ?_, ?_⟩
    · intro i st r h; simp [evalInstr] at h
    · intro b st r h; simp [evalLoop] at h
    · intro is st r h; simp [evalInstrs] at h
  | succ f1 ih =>
    intro f2 hle
    cases f2 with
    | zero => omega
    | succ f2 =>
      have hle' : f1 ≤ f2 := by omega
      obtain ⟨ihI, ihL, ihIs⟩ := ih f2 hle'
      refine ⟨?_, ?_, ?_⟩
      · intro i st r h
        cases i with
        | block body =>
          simp only [evalInstr, bind, Except.bind] at h ⊢
          cases h1 : evalInstrs mod f1 body st with
          | error e => rw [h1] at h; cases h
          | ok res =>
            rw [h1] at h
            rw [ihIs body st res h1]
            exact h
        | loop body =>
          simp only [evalInstr] at h ⊢
          exact ihL body st r h
        | ifElse tb eb =>
          simp only [evalInstr, bind, Except.bind] at h ⊢
          cases hp : popI32 st.stack with
          | error e => rw [hp] at h; cases h
          | ok cv =>
            rw [hp] at h
            dsimp only at h ⊢
            cases h1 : evalInstrs mod f1 (if (cv.1 != 0#32) = true then tb else eb) { st with stack := cv.2 } with
            | error e => rw [h1] at h; cases h
            | ok res =>
              rw [h1] at h
              rw [ihIs _ _ res h1]
              exact h
        | call fIdx =>
          simp only [evalInstr, bind, Except.bind] at h ⊢
          cases hf : mod.funcs[fIdx]? with
          | none => rw [hf] at h; cases h
          | some fn =>
            rw [hf] at h
            dsimp only at h ⊢
            cases hp : popN fn.params.length st.stack with
            | error e => rw [hp] at h; cases h
            | ok ar =>
              rw [hp] at h
              dsimp only at h ⊢
              split at h
              · cases h
              · rename_i hchk
                simp only [hchk]
                cases h1 : evalInstrs mod f1 fn.body { stack := [], locals := (ar.1 ++ fn.locals.map defaultVal).toArray, mem := st.mem } with
                | error e => rw [h1] at h; cases h
                | ok res =>
                  rw [h1] at h
                  rw [ihIs _ _ res h1]
                  exact h
        | _ => exact h
      · intro b st r h
        simp only [evalLoop, bind, Except.bind] at h ⊢
        cases h1 : evalInstrs mod f1 b st with
        | error e => rw [h1] at h; cases h
        | ok res =>
          rw [h1] at h
          rw [ihIs b st res h1]
          rcases res with ⟨out, st1, tr1⟩
          cases out with
          | normal => exact h
          | returning => exact h
          | branch d =>
            cases d with
            | succ d' => exact h
            | zero =>
              dsimp only at h ⊢
              cases h2 : evalLoop mod f1 b st1 with
              | error e => rw [h2] at h; cases h
              | ok res2 =>
                rw [h2] at h
                rw [ihL b st1 res2 h2]
                exact h
      · intro is st r h
        cases is with
        | nil =>
          simp only [evalInstrs] at h ⊢
          exact h
        | cons i is' =>
          simp only [evalInstrs, bind, Except.bind] at h ⊢
          cases h1 : evalInstr mod f1 i st with
          | error e => rw [h1] at h; cases h
          | ok res =>
            rw [h1] at h
            rw [ihI i st res h1]
            rcases res with ⟨out, st1, tr1⟩
            cases out with
            | normal =>
              dsimp only at h ⊢
              cases h2 : evalInstrs mod f1 is' st1 with
              | error e => rw [h2] at h; cases h
              | ok res2 =>
                rw [h2] at h
                rw [ihIs is' st1 res2 h2]
                exact h
            | branch d => exact h
            | returning => exact h

theorem evalInstr_mono {mod f1 f2 i st r} (hle : f1 ≤ f2)
    (h : evalInstr mod f1 i st = .ok r) : evalInstr mod f2 i st = .ok r :=
  (eval_mono_all mod f1 f2 hle).1 i st r h

theorem evalLoop_mono {mod f1 f2 b st r} (hle : f1 ≤ f2)
    (h : evalLoop mod f1 b st = .ok r) : evalLoop mod f2 b st = .ok r :=
  (eval_mono_all mod f1 f2 hle).2.1 b st r h

theorem evalInstrs_mono {mod f1 f2 is st r} (hle : f1 ≤ f2)
    (h : evalInstrs mod f1 is st = .ok r) : evalInstrs mod f2 is st = .ok r :=
  (eval_mono_all mod f1 f2 hle).2.2 is st r h

/-! ## 2. Fuel-Erased Big-Step Calculus (Steps) -/

def Steps (mod : Module) (st : State) (is : List Instr) (out : Outcome) (st' : State)
    (tr : List WasmLeak) : Prop :=
  ∃ fuel, evalInstrs mod fuel is st = .ok (out, st', tr)

theorem steps_nil (mod : Module) (st : State) : Steps mod st [] .normal st [] :=
  ⟨1, rfl⟩

theorem steps_single {mod st i out st' tr}
    (h : ∃ f, evalInstr mod f i st = .ok (out, st', tr)) :
    Steps mod st [i] out st' tr := by
  rcases h with ⟨f, hf⟩
  have hf' : evalInstr mod (f + 1) i st = .ok (out, st', tr) :=
    evalInstr_mono (by omega) hf
  refine ⟨f + 2, ?_⟩
  simp only [evalInstrs, bind, Except.bind, hf']
  cases out <;> simp

theorem steps_cons {mod st i is st1 out st2 tr1 tr2}
    (h1 : ∃ f, evalInstr mod f i st = .ok (.normal, st1, tr1))
    (h2 : Steps mod st1 is out st2 tr2) :
    Steps mod st (i :: is) out st2 (tr1 ++ tr2) := by
  rcases h1 with ⟨f1, hf1⟩
  rcases h2 with ⟨f2, hf2⟩
  have hf1' := evalInstr_mono (Nat.le_max_left f1 f2) hf1
  have hf2' := evalInstrs_mono (Nat.le_max_right f1 f2) hf2
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalInstrs, bind, Except.bind, hf1', hf2']

theorem steps_cons0 {mod st i is st1 out st2 tr2}
    (h1 : ∃ f, evalInstr mod f i st = .ok (.normal, st1, []))
    (h2 : Steps mod st1 is out st2 tr2) :
    Steps mod st (i :: is) out st2 tr2 :=
  steps_cons h1 h2

theorem steps_cons1 {mod st i is st1 out st2 e tr2}
    (h1 : ∃ f, evalInstr mod f i st = .ok (.normal, st1, [e]))
    (h2 : Steps mod st1 is out st2 tr2) :
    Steps mod st (i :: is) out st2 (e :: tr2) :=
  steps_cons h1 h2

theorem steps_cons_abort {mod st i is out st1 tr1}
    (hne : out ≠ .normal)
    (h1 : ∃ f, evalInstr mod f i st = .ok (out, st1, tr1)) :
    Steps mod st (i :: is) out st1 tr1 := by
  rcases h1 with ⟨f1, hf1⟩
  refine ⟨f1 + 1, ?_⟩
  cases out with
  | normal => exact absurd rfl hne
  | branch _ => simp only [evalInstrs, bind, Except.bind, hf1]
  | returning => simp only [evalInstrs, bind, Except.bind, hf1]

/-! ### 1-Step Instruction Combinators -/

theorem step_u32 {mod stk locs mem n is out st' tr}
    (h : Steps mod { stack := .i32 (BitVec.ofNat 32 n) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem } (u32 n :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, u32]⟩ h

theorem step_u64 {mod stk locs mem n is out st' tr}
    (h : Steps mod { stack := .i64 (BitVec.ofNat 64 n) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem } (u64 n :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, u64]⟩ h

theorem step_i32Const {mod stk locs mem v is out st' tr}
    (h : Steps mod { stack := .i32 v :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem } (.i32Const v :: is) out st' tr :=
  steps_cons0 ⟨1, rfl⟩ h

theorem step_i64Const {mod stk locs mem v is out st' tr}
    (h : Steps mod { stack := .i64 v :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem } (.i64Const v :: is) out st' tr :=
  steps_cons0 ⟨1, rfl⟩ h

theorem step_drop {mod v stk locs mem is out st' tr}
    (h : Steps mod { stack := stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := v :: stk, locals := locs, mem := mem } (.drop :: is) out st' tr :=
  steps_cons0 ⟨1, rfl⟩ h

theorem step_localGet {mod stk locs mem idx v is out st' tr}
    (hloc : locs[idx]? = some v)
    (h : Steps mod { stack := v :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem } (.localGet idx :: is) out st' tr := by
  have hlt := lt_size_of_getElem?_eq_some hloc
  have hget := getElem_of_getElem?_eq_some hloc hlt
  exact steps_cons0 ⟨1, by simp [evalInstr, hlt, hget]⟩ h

theorem step_localSet {mod v stk locs mem idx is out st' tr}
    (hlt : idx < locs.size)
    (h : Steps mod { stack := stk, locals := locs.set! idx v, mem := mem } is out st' tr) :
    Steps mod { stack := v :: stk, locals := locs, mem := mem } (.localSet idx :: is) out st' tr := by
  have hset := set_eq_setIfInBounds locs idx v hlt
  exact steps_cons0 ⟨1, by simp [evalInstr, hlt, hset]⟩ h

theorem step_localTee {mod v stk locs mem idx is out st' tr}
    (hlt : idx < locs.size)
    (h : Steps mod { stack := v :: stk, locals := locs.set! idx v, mem := mem } is out st' tr) :
    Steps mod { stack := v :: stk, locals := locs, mem := mem } (.localTee idx :: is) out st' tr := by
  have hset := set_eq_setIfInBounds locs idx v hlt
  exact steps_cons0 ⟨1, by simp [evalInstr, hlt, hset]⟩ h

theorem step_i32Add {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (a + b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32Add :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32Sub {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (a - b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32Sub :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32Mul {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (a * b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32Mul :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32And {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (a &&& b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32And :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32Or {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (a ||| b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32Or :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32Xor {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (a ^^^ b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32Xor :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32Shl {mod stk locs mem is out st' tr} {a b : BitVec 32}
    (h : Steps mod { stack := .i32 (a <<< (b.toNat % 32)) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32Shl :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32ShrU {mod stk locs mem is out st' tr} {a b : BitVec 32}
    (h : Steps mod { stack := .i32 (a >>> (b.toNat % 32)) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32ShrU :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32Rotr {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (a.rotateRight (b.toNat % 32)) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32Rotr :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32Eq {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (if a == b then 1#32 else 0#32) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32Eq :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32Eqz {mod a stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (if a == 0#32 then 1#32 else 0#32) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 a :: stk, locals := locs, mem := mem } (.i32Eqz :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32LtU {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (if a.toNat < b.toNat then 1#32 else 0#32) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32LtU :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32GeU {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (if a.toNat ≥ b.toNat then 1#32 else 0#32) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32GeU :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i64Add {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i64 (a + b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i64 b :: .i64 a :: stk, locals := locs, mem := mem } (.i64Add :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI64, bind, Except.bind]⟩ h

theorem step_i64And {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i64 (a &&& b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i64 b :: .i64 a :: stk, locals := locs, mem := mem } (.i64And :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI64, bind, Except.bind]⟩ h

theorem step_i64Or {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i64 (a ||| b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i64 b :: .i64 a :: stk, locals := locs, mem := mem } (.i64Or :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI64, bind, Except.bind]⟩ h

theorem step_i64Xor {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i64 (a ^^^ b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i64 b :: .i64 a :: stk, locals := locs, mem := mem } (.i64Xor :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI64, bind, Except.bind]⟩ h

theorem step_i64Shl {mod stk locs mem is out st' tr} {a b : BitVec 64}
    (h : Steps mod { stack := .i64 (a <<< (b.toNat % 64)) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i64 b :: .i64 a :: stk, locals := locs, mem := mem } (.i64Shl :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI64, bind, Except.bind]⟩ h

theorem step_i64ShrU {mod stk locs mem is out st' tr} {a b : BitVec 64}
    (h : Steps mod { stack := .i64 (a >>> (b.toNat % 64)) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i64 b :: .i64 a :: stk, locals := locs, mem := mem } (.i64ShrU :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI64, bind, Except.bind]⟩ h

theorem step_i64Rotl {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i64 (a.rotateLeft (b.toNat % 64)) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i64 b :: .i64 a :: stk, locals := locs, mem := mem } (.i64Rotl :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI64, bind, Except.bind]⟩ h

theorem step_i64Rotr {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i64 (a.rotateRight (b.toNat % 64)) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i64 b :: .i64 a :: stk, locals := locs, mem := mem } (.i64Rotr :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI64, bind, Except.bind]⟩ h

theorem step_i64ExtendI32U {mod a stk locs mem is out st' tr}
    (h : Steps mod { stack := .i64 (a.zeroExtend 64) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 a :: stk, locals := locs, mem := mem } (.i64ExtendI32U :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32WrapI64 {mod a stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (a.truncate 32) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i64 a :: stk, locals := locs, mem := mem } (.i32WrapI64 :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI64, bind, Except.bind]⟩ h

theorem step_i32Load {mod a off stk locs mem v is out st' tr}
    (hl : memLoad32LE mem (a.toNat + off) = .ok v)
    (h : Steps mod { stack := .i32 v :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 a :: stk, locals := locs, mem := mem } (.i32Load off :: is) out st'
      (.load (a.toNat + off) 4 :: tr) :=
  steps_cons1 ⟨1, by simp [evalInstr, popI32, bind, Except.bind, hl]⟩ h

theorem step_i32Load8U {mod a off stk locs mem b is out st' tr}
    (hl : memLoad8 mem (a.toNat + off) = .ok b)
    (h : Steps mod { stack := .i32 (b.zeroExtend 32) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 a :: stk, locals := locs, mem := mem } (.i32Load8U off :: is) out st'
      (.load (a.toNat + off) 1 :: tr) :=
  steps_cons1 ⟨1, by simp [evalInstr, popI32, bind, Except.bind, hl]⟩ h

theorem step_i64Load {mod a off stk locs mem v is out st' tr}
    (hl : memLoad64LE mem (a.toNat + off) = .ok v)
    (h : Steps mod { stack := .i64 v :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 a :: stk, locals := locs, mem := mem } (.i64Load off :: is) out st'
      (.load (a.toNat + off) 8 :: tr) :=
  steps_cons1 ⟨1, by simp [evalInstr, popI32, bind, Except.bind, hl]⟩ h

theorem step_i32Store {mod a v off stk locs mem mem1 is out st' tr}
    (hs : memStore32LE mem (a.toNat + off) v = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i32 v :: .i32 a :: stk, locals := locs, mem := mem } (.i32Store off :: is) out st'
      (.store (a.toNat + off) 4 :: tr) :=
  steps_cons1 ⟨1, by simp [evalInstr, popI32, bind, Except.bind, hs]⟩ h

theorem step_i32Store8 {mod a v off stk locs mem mem1 is out st' tr}
    (hs : memStore8 mem (a.toNat + off) (v.truncate 8) = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i32 v :: .i32 a :: stk, locals := locs, mem := mem } (.i32Store8 off :: is) out st'
      (.store (a.toNat + off) 1 :: tr) :=
  steps_cons1 ⟨1, by simp [evalInstr, popI32, bind, Except.bind, hs]⟩ h

theorem step_i64Store {mod a v off stk locs mem mem1 is out st' tr}
    (hs : memStore64LE mem (a.toNat + off) v = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i64 v :: .i32 a :: stk, locals := locs, mem := mem } (.i64Store off :: is) out st'
      (.store (a.toNat + off) 8 :: tr) :=
  steps_cons1 ⟨1, by simp [evalInstr, popI64, popI32, bind, Except.bind, hs]⟩ h

theorem step_memFill {mod dst v len stk locs mem mem1 is out st' tr}
    (hf : memFill mem dst.toNat (v.truncate 8) len.toNat = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i32 len :: .i32 v :: .i32 dst :: stk, locals := locs, mem := mem } (.memoryFill :: is) out st'
      (.fill dst.toNat len.toNat :: tr) :=
  steps_cons1 ⟨1, by simp [evalInstr, popI32, bind, Except.bind, hf]⟩ h

theorem step_br {mod d st is} :
    Steps mod st (.br d :: is) (.branch d) st [] :=
  steps_cons_abort (by simp) ⟨1, rfl⟩

theorem step_brIf_true {mod d c stk locs mem is} (hc : c ≠ 0#32) :
    Steps mod { stack := .i32 c :: stk, locals := locs, mem := mem } (.brIf d :: is)
      (.branch d) { stack := stk, locals := locs, mem := mem } [.br true] :=
  steps_cons_abort (by simp) ⟨1, by simp [evalInstr, popI32, bind, Except.bind, bne_iff_ne.mpr hc]⟩

theorem step_brIf_false {mod d stk locs mem is out st' tr}
    (h : Steps mod { stack := stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 0#32 :: stk, locals := locs, mem := mem } (.brIf d :: is)
      out st' (.br false :: tr) :=
  steps_cons1 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_return {mod st is} :
    Steps mod st (.ret :: is) .returning st [] :=
  steps_cons_abort (by decide) ⟨1, rfl⟩

theorem steps_append {mod st is1 is2 st1 out st2 tr1 tr2}
    (h1 : Steps mod st is1 .normal st1 tr1)
    (h2 : Steps mod st1 is2 out st2 tr2) :
    Steps mod st (is1 ++ is2) out st2 (tr1 ++ tr2) := by
  induction is1 generalizing st tr1 with
  | nil =>
    rcases h1 with ⟨f, hf⟩
    cases f with
    | zero => simp [evalInstrs] at hf
    | succ f =>
      simp only [evalInstrs, Except.ok.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨_, rfl, rfl⟩
      simpa using h2
  | cons i rest ih =>
    rcases h1 with ⟨f, hf⟩
    cases f with
    | zero => simp [evalInstrs] at hf
    | succ f =>
      simp only [evalInstrs, bind, Except.bind] at hf
      cases hi : evalInstr mod f i st with
      | error e => rw [hi] at hf; cases hf
      | ok res =>
        rw [hi] at hf
        rcases res with ⟨out1, stM, trI⟩
        cases out1 with
        | branch _ => simp at hf
        | returning => simp at hf
        | normal =>
          dsimp only at hf
          cases hr : evalInstrs mod f rest stM with
          | error e => rw [hr] at hf; cases hf
          | ok res2 =>
            rw [hr] at hf
            rcases res2 with ⟨out2, stE, trR⟩
            simp only [Except.ok.injEq, Prod.mk.injEq] at hf
            rcases hf with ⟨rfl, rfl, rfl⟩
            have htail := ih ⟨f, hr⟩
            simpa [List.append_assoc] using steps_cons ⟨f, hi⟩ htail

theorem steps_append0 {mod st is1 is2 st1 out st2 tr2}
    (h1 : Steps mod st is1 .normal st1 [])
    (h2 : Steps mod st1 is2 out st2 tr2) :
    Steps mod st (is1 ++ is2) out st2 tr2 :=
  steps_append h1 h2

theorem steps_append_right0 {mod st is1 is2 st1 out st2 tr1}
    (h1 : Steps mod st is1 .normal st1 tr1)
    (h2 : Steps mod st1 is2 out st2 []) :
    Steps mod st (is1 ++ is2) out st2 tr1 := by
  simpa using steps_append h1 h2

theorem steps_append_abort {mod st is1 is2 out st1 tr1}
    (hne : out ≠ .normal)
    (h1 : Steps mod st is1 out st1 tr1) :
    Steps mod st (is1 ++ is2) out st1 tr1 := by
  induction is1 generalizing st tr1 with
  | nil =>
    rcases h1 with ⟨f, hf⟩
    cases f with
    | zero => simp [evalInstrs] at hf
    | succ f =>
      simp only [evalInstrs, Except.ok.injEq, Prod.mk.injEq] at hf
      exact absurd hf.1.symm hne
  | cons i rest ih =>
    rcases h1 with ⟨f, hf⟩
    cases f with
    | zero => simp [evalInstrs] at hf
    | succ f =>
      simp only [evalInstrs, bind, Except.bind] at hf
      cases hi : evalInstr mod f i st with
      | error e => rw [hi] at hf; cases hf
      | ok res =>
        rw [hi] at hf
        rcases res with ⟨out1, stM, trI⟩
        cases out1 with
        | normal =>
          dsimp only at hf
          cases hr : evalInstrs mod f rest stM with
          | error e => rw [hr] at hf; cases hf
          | ok res2 =>
            rw [hr] at hf
            rcases res2 with ⟨out2, stE, trR⟩
            simp only [Except.ok.injEq, Prod.mk.injEq] at hf
            rcases hf with ⟨rfl, rfl, rfl⟩
            exact steps_cons ⟨f, hi⟩ (ih ⟨f, hr⟩)
        | branch d =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hf
          rcases hf with ⟨rfl, rfl, rfl⟩
          exact steps_cons_abort hne ⟨f, hi⟩
        | returning =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hf
          rcases hf with ⟨rfl, rfl, rfl⟩
          exact steps_cons_abort hne ⟨f, hi⟩

theorem steps_if_true_normal {mod stk locs mem c tb eb st' tr}
    (hc : c ≠ 0#32)
    (h : Steps mod { stack := stk, locals := locs, mem := mem } tb .normal st' tr) :
    Steps mod { stack := .i32 c :: stk, locals := locs, mem := mem } [.ifElse tb eb]
      .normal st' (.br true :: tr) := by
  rcases h with ⟨f, hf⟩
  have hne : (c != 0#32) = true := bne_iff_ne.mpr hc
  apply steps_single
  refine ⟨f + 1, ?_⟩
  simp [evalInstr, popI32, bind, Except.bind, hne, hf]

theorem steps_if_true_ret {mod stk locs mem c tb eb st' tr}
    (hc : c ≠ 0#32)
    (h : Steps mod { stack := stk, locals := locs, mem := mem } tb .returning st' tr) :
    Steps mod { stack := .i32 c :: stk, locals := locs, mem := mem } [.ifElse tb eb]
      .returning st' (.br true :: tr) := by
  rcases h with ⟨f, hf⟩
  have hne : (c != 0#32) = true := bne_iff_ne.mpr hc
  apply steps_single
  refine ⟨f + 1, ?_⟩
  simp [evalInstr, popI32, bind, Except.bind, hne, hf]

theorem steps_if_false_normal {mod stk locs mem tb eb st' tr}
    (h : Steps mod { stack := stk, locals := locs, mem := mem } eb .normal st' tr) :
    Steps mod { stack := .i32 0#32 :: stk, locals := locs, mem := mem } [.ifElse tb eb]
      .normal st' (.br false :: tr) := by
  rcases h with ⟨f, hf⟩
  apply steps_single
  refine ⟨f + 1, ?_⟩
  simp [evalInstr, popI32, bind, Except.bind, hf]

theorem popN_append (rev stk : List Val) :
    popN rev.length (rev ++ stk) = .ok (rev.reverse, stk) := by
  induction rev with
  | nil => rfl
  | cons v vs ih =>
    simp [popN, bind, Except.bind, ih]

theorem popN_append_reverse (args stk : List Val) :
    popN args.length (args.reverse ++ stk) = .ok (args, stk) := by
  have h := popN_append args.reverse stk
  simpa using h

theorem steps_call_void {mod fIdx fn args stk locs mem calleeSt out tr}
    (hfn : mod.funcs[fIdx]? = some fn)
    (hlen : args.length = fn.params.length)
    (htypes : checkArgTypes args fn.params = true)
    (hres : fn.results = [])
    (hout : out = .normal ∨ out = .returning)
    (hbody : Steps mod { stack := [], locals := (args ++ fn.locals.map defaultVal).toArray, mem := mem }
      fn.body out calleeSt tr) :
    Steps mod { stack := args.reverse ++ stk, locals := locs, mem := mem } [.call fIdx]
      .normal { stack := stk, locals := locs, mem := calleeSt.mem } tr := by
  rcases hbody with ⟨f, hf⟩
  apply steps_single
  refine ⟨f + 1, ?_⟩
  have hpop : popN fn.params.length (args.reverse ++ stk) = .ok (args, stk) := by
    rw [← hlen]; exact popN_append_reverse args stk
  simp only [evalInstr, hfn, bind, Except.bind, hpop, htypes, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hf]
  rcases hout with rfl | rfl <;> simp [hres, popN, checkArgTypes]

theorem runsExport_of_steps {mod name fIdx fn args mem out st' resVals rest tr}
    (hexp : lookupExport mod name = some fIdx)
    (hfn : mod.funcs[fIdx]? = some fn)
    (htypes : checkArgTypes args fn.params = true)
    (hout : out = .normal ∨ out = .returning)
    (hbody : Steps mod { stack := [], locals := (args ++ fn.locals.map defaultVal).toArray, mem := mem }
      fn.body out st' tr)
    (hpop : popN fn.results.length st'.stack = .ok (resVals, rest))
    (hrtypes : checkArgTypes resVals fn.results = true) :
    RunsExport mod name args mem resVals st'.mem tr := by
  rcases hbody with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  simp only [evalExport, hexp, hfn, htypes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, hf]
  rcases hout with rfl | rfl <;> simp [hpop, hrtypes]

/-! ## 3. Universal Constant-Time wasmFor Induction Rule -/

private theorem evalLoop_wasmFor_ct {mod idx bound body n nLocals stk}
    (hn : n < 2 ^ 32)
    (hidx : idx < nLocals)
    (Inv : Nat → Array Val → Mem → Prop)
    (hbound : ∀ k ≤ n, ∀ locs mem, Inv k locs mem → locs.size = nLocals →
      Steps mod { stack := .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem } bound
        .normal { stack := .i32 (BitVec.ofNat 32 n) :: .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem } [])
    (hstep : ∀ k < n, ∃ tr_k, ∀ locs mem,
      Inv k locs mem → locs.size = nLocals → locs[idx]? = some (.i32 (BitVec.ofNat 32 k)) →
      ∃ locs' mem',
        Steps mod { stack := stk, locals := locs, mem := mem } body .normal
          { stack := stk, locals := locs', mem := mem' } tr_k ∧
        locs'.size = nLocals ∧
        locs'[idx]? = some (.i32 (BitVec.ofNat 32 k)) ∧
        Inv (k + 1) (locs'.set! idx (.i32 (BitVec.ofNat 32 (k + 1)))) mem') :
    ∀ rem, rem ≤ n →
      ∃ tr_rem, ∀ locs mem,
        Inv (n - rem) locs mem → locs.size = nLocals →
        locs[idx]? = some (.i32 (BitVec.ofNat 32 (n - rem))) →
        ∃ locs' mem',
          (∃ f, evalLoop mod f
            ([.localGet idx] ++ bound ++ [.i32GeU, .brIf 1] ++ body ++
             [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0])
            { stack := stk, locals := locs, mem := mem } =
            .ok (.branch 0, { stack := stk, locals := locs', mem := mem' }, tr_rem)) ∧
          locs'.size = nLocals ∧
          locs'[idx]? = some (.i32 (BitVec.ofNat 32 n)) ∧
          Inv n locs' mem' := by
  intro rem
  induction rem with
  | zero =>
    intro _
    refine ⟨[.br true], ?_⟩
    intro locs mem hinv hsize hloc
    simp only [Nat.sub_zero] at hinv hloc ⊢
    have hidx' : idx < locs.size := by omega
    have hget := getElem_of_getElem?_eq_some hloc hidx'
    have h1 : Steps mod { stack := stk, locals := locs, mem := mem } [.localGet idx]
        .normal { stack := .i32 (BitVec.ofNat 32 n) :: stk, locals := locs, mem := mem } [] := by
      apply steps_single; refine ⟨1, ?_⟩; simp [evalInstr, hidx', hget]
    have h2 := hbound n (Nat.le_refl n) locs mem hinv hsize
    have h3 : Steps mod { stack := .i32 (BitVec.ofNat 32 n) :: .i32 (BitVec.ofNat 32 n) :: stk, locals := locs, mem := mem }
        [.i32GeU, .brIf 1] (.branch 1) { stack := stk, locals := locs, mem := mem } [.br true] := by
      apply step_i32GeU
      simp only [ge_iff_le, Nat.le_refl, ↓reduceIte]
      exact step_brIf_true (by decide)
    have hprefix : Steps mod { stack := stk, locals := locs, mem := mem }
        ([.localGet idx] ++ bound ++ [.i32GeU, .brIf 1]) (.branch 1)
        { stack := stk, locals := locs, mem := mem } [.br true] := by
      have h12 := steps_append0 h1 h2
      simpa [List.append_assoc] using steps_append0 h12 h3
    have hall : Steps mod { stack := stk, locals := locs, mem := mem }
        ([.localGet idx] ++ bound ++ [.i32GeU, .brIf 1] ++ body ++
         [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0])
        (.branch 1) { stack := stk, locals := locs, mem := mem } [.br true] := by
      have hpa := steps_append_abort (by decide) hprefix (is2 := body ++ [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0])
      simpa [List.append_assoc] using hpa
    rcases hall with ⟨f, hf⟩
    refine ⟨locs, mem, ⟨f + 1, ?_⟩, hsize, hloc, hinv⟩
    unfold evalLoop
    simp only [bind, Except.bind]
    rw [hf]
  | succ rem ih =>
    intro hle
    let k := n - (rem + 1)
    have hk_lt : k < n := by omega
    have hk1 : k + 1 = n - rem := by omega
    obtain ⟨tr_k, hbody_k⟩ := hstep k hk_lt
    obtain ⟨tr_rest, hrest⟩ := ih (by omega)
    refine ⟨[.br false] ++ tr_k ++ tr_rest, ?_⟩
    intro locs mem hinv hsize hloc
    have h1 : Steps mod { stack := stk, locals := locs, mem := mem } [.localGet idx]
        .normal { stack := .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem } [] :=
      step_localGet hloc (steps_nil _ _)
    have h2 := hbound k (by omega) locs mem hinv hsize
    have hnotge : ¬ ((BitVec.ofNat 32 k).toNat ≥ (BitVec.ofNat 32 n).toNat) := by
      simp only [BitVec.toNat_ofNat]
      have hkmod : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
      have hnmod : n % 2 ^ 32 = n := Nat.mod_eq_of_lt hn
      omega
    have h3 : Steps mod { stack := .i32 (BitVec.ofNat 32 n) :: .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem }
        [.i32GeU, .brIf 1] .normal { stack := stk, locals := locs, mem := mem } [.br false] := by
      apply step_i32GeU
      simp only [hnotge, ↓reduceIte]
      exact step_brIf_false (steps_nil _ _)
    obtain ⟨locs1, mem1, hbody, hsize1, hloc1, hinv1⟩ := hbody_k locs mem hinv hsize hloc
    have hidx1 : idx < locs1.size := by omega
    have hadd : BitVec.ofNat 32 k + BitVec.ofNat 32 1 = BitVec.ofNat 32 (k + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    let locs2 := locs1.set! idx (.i32 (BitVec.ofNat 32 (k + 1)))
    have h4 : Steps mod { stack := stk, locals := locs1, mem := mem1 }
        [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0]
        (.branch 0) { stack := stk, locals := locs2, mem := mem1 } [] := by
      apply step_localGet hloc1
      apply step_u32
      apply step_i32Add
      rw [hadd]
      exact step_localSet hidx1 step_br
    have hiter : Steps mod { stack := stk, locals := locs, mem := mem }
        ([.localGet idx] ++ bound ++ [.i32GeU, .brIf 1] ++ body ++
         [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0])
        (.branch 0) { stack := stk, locals := locs2, mem := mem1 } ([.br false] ++ tr_k) := by
      have ha := steps_append (steps_append0 (steps_append0 h1 h2) h3) hbody
      have hb := steps_append_right0 ha h4
      simpa [List.append_assoc] using hb
    have hsize2 : locs2.size = nLocals := by simp [locs2, hsize1]
    have hloc2 : locs2[idx]? = some (.i32 (BitVec.ofNat 32 (n - rem))) := by
      rw [← hk1]
      simp [locs2, hidx1]
    have hinv2 : Inv (n - rem) locs2 mem1 := by
      simpa [locs2, hk1] using hinv1
    obtain ⟨locs', mem', ⟨f2, hf2⟩, hsize', hloc', hinv'⟩ := hrest locs2 mem1 hinv2 hsize2 hloc2
    rcases hiter with ⟨f1, hf1⟩
    have hf1' := evalInstrs_mono (Nat.le_max_left f1 f2) hf1
    have hf2' := evalLoop_mono (Nat.le_max_right f1 f2) hf2
    refine ⟨locs', mem', ⟨max f1 f2 + 1, ?_⟩, hsize', hloc', hinv'⟩
    unfold evalLoop
    simp only [bind, Except.bind]
    rw [hf1']
    dsimp only
    rw [hf2']

theorem steps_wasmFor_ct {mod idx bound body n nLocals stk}
    (hn : n < 2 ^ 32)
    (hidx : idx < nLocals)
    (Inv : Nat → Array Val → Mem → Prop)
    (hbound : ∀ k ≤ n, ∀ locs mem, Inv k locs mem → locs.size = nLocals →
      Steps mod { stack := .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem } bound
        .normal { stack := .i32 (BitVec.ofNat 32 n) :: .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem } [])
    (hstep : ∀ k < n, ∃ tr_k, ∀ locs mem,
      Inv k locs mem → locs.size = nLocals → locs[idx]? = some (.i32 (BitVec.ofNat 32 k)) →
      ∃ locs' mem',
        Steps mod { stack := stk, locals := locs, mem := mem } body .normal
          { stack := stk, locals := locs', mem := mem' } tr_k ∧
        locs'.size = nLocals ∧
        locs'[idx]? = some (.i32 (BitVec.ofNat 32 k)) ∧
        Inv (k + 1) (locs'.set! idx (.i32 (BitVec.ofNat 32 (k + 1)))) mem') :
    ∃ tr_all, ∀ locs mem,
      locs.size = nLocals →
      Inv 0 (locs.set! idx (.i32 0#32)) mem →
      ∃ locs' mem',
        Steps mod { stack := stk, locals := locs, mem := mem } (wasmFor idx bound body)
          .normal { stack := stk, locals := locs', mem := mem' } tr_all ∧
        locs'.size = nLocals ∧
        locs'[idx]? = some (.i32 (BitVec.ofNat 32 n)) ∧
        Inv n locs' mem' := by
  obtain ⟨tr_loop, hloop⟩ := evalLoop_wasmFor_ct hn hidx Inv hbound hstep n (Nat.le_refl n)
  refine ⟨tr_loop, ?_⟩
  intro locs mem hsize hinv0
  have hidx' : idx < locs.size := by omega
  let locs0 := locs.set! idx (.i32 0#32)
  have hsize0 : locs0.size = nLocals := by simp [locs0, hsize]
  have hloc0 : locs0[idx]? = some (.i32 (BitVec.ofNat 32 0)) := by
    simp [locs0, hidx']
  simp only [Nat.sub_self] at hloop
  obtain ⟨locs', mem', ⟨fl, hfl⟩, hsize', hloc', hinv'⟩ := hloop locs0 mem hinv0 hsize0 hloc0
  have hinit : Steps mod { stack := stk, locals := locs, mem := mem } [u32 0, .localSet idx]
      .normal { stack := stk, locals := locs0, mem := mem } [] :=
    step_u32 (step_localSet hidx' (steps_nil _ _))
  have hblk : Steps mod { stack := stk, locals := locs0, mem := mem }
      [.block [.loop ([.localGet idx] ++ bound ++ [.i32GeU, .brIf 1] ++ body ++
        [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0])]]
      .normal { stack := stk, locals := locs', mem := mem' } tr_loop := by
    apply steps_single
    refine ⟨fl + 3, ?_⟩
    simp only [evalInstr, bind, Except.bind, evalInstrs]
    rw [hfl]
  refine ⟨locs', mem', ?_, hsize', hloc', hinv'⟩
  simpa [wasmFor] using steps_append0 hinit hblk

theorem steps_bound_const (mod : Module) (n : Nat) (stk : List Val) (locs : Array Val) (mem : Mem) :
    Steps mod { stack := stk, locals := locs, mem := mem } [u32 n]
      .normal { stack := .i32 (BitVec.ofNat 32 n) :: stk, locals := locs, mem := mem } [] := by
  apply steps_single; exact ⟨1, by simp [evalInstr, u32]⟩

theorem steps_bound_local (mod : Module) (bIdx : Nat) (n : Nat) (stk : List Val) (locs : Array Val) (mem : Mem)
    (h : locs[bIdx]? = some (.i32 (BitVec.ofNat 32 n))) :
    Steps mod { stack := stk, locals := locs, mem := mem } [.localGet bIdx]
      .normal { stack := .i32 (BitVec.ofNat 32 n) :: stk, locals := locs, mem := mem } [] := by
  have hb := lt_size_of_getElem?_eq_some h
  have hget := getElem_of_getElem?_eq_some h hb
  apply steps_single; exact ⟨1, by simp [evalInstr, hb, hget]⟩

/-! ## 4. Linear Memory Framing and Read/Write Lemmas -/

structure MemEqOutside (m1 m2 : Mem) (lo hi : Nat) : Prop where
  size_eq : m1.size = m2.size
  eq_out : ∀ i, (i < lo ∨ hi ≤ i) → ∀ (h1 : i < m1.size) (h2 : i < m2.size), m1[i]'h1 = m2[i]'h2

structure MemEqOutside2 (m1 m2 : Mem) (lo1 hi1 lo2 hi2 : Nat) : Prop where
  size_eq : m1.size = m2.size
  eq_out : ∀ i, (i < lo1 ∨ hi1 ≤ i) → (i < lo2 ∨ hi2 ≤ i) →
    ∀ (h1 : i < m1.size) (h2 : i < m2.size), m1[i]'h1 = m2[i]'h2

theorem memEqOutside_refl (m : Mem) (lo hi : Nat) : MemEqOutside m m lo hi :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

theorem memEqOutside_trans {m1 m2 m3 lo hi}
    (h12 : MemEqOutside m1 m2 lo hi) (h23 : MemEqOutside m2 m3 lo hi) :
    MemEqOutside m1 m3 lo hi :=
  ⟨h12.size_eq.trans h23.size_eq, fun i hout h1 h3 =>
    (h12.eq_out i hout h1 (h12.size_eq ▸ h1)).trans (h23.eq_out i hout (h12.size_eq ▸ h1) h3)⟩

theorem memEqOutside_mono {m1 m2 lo1 hi1 lo2 hi2}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (h : MemEqOutside m1 m2 lo1 hi1) : MemEqOutside m1 m2 lo2 hi2 :=
  ⟨h.size_eq, fun i hout h1 h2 => h.eq_out i (by omega) h1 h2⟩

theorem memEqOutside2_refl (m : Mem) (lo1 hi1 lo2 hi2 : Nat) :
    MemEqOutside2 m m lo1 hi1 lo2 hi2 :=
  ⟨rfl, fun _ _ _ _ _ => rfl⟩

theorem memEqOutside2_trans {m1 m2 m3 lo1 hi1 lo2 hi2}
    (h12 : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (h23 : MemEqOutside2 m2 m3 lo1 hi1 lo2 hi2) :
    MemEqOutside2 m1 m3 lo1 hi1 lo2 hi2 :=
  ⟨h12.size_eq.trans h23.size_eq, fun i h1 h2 hi1 hi3 =>
    (h12.eq_out i h1 h2 hi1 (h12.size_eq ▸ hi1)).trans (h23.eq_out i h1 h2 (h12.size_eq ▸ hi1) hi3)⟩

theorem memEqOutside_to_2_left {m1 m2 lo1 hi1 lo2 hi2}
    (h : MemEqOutside m1 m2 lo1 hi1) : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2 :=
  ⟨h.size_eq, fun i h1 _ hi1 hi2 => h.eq_out i h1 hi1 hi2⟩

theorem memEqOutside_to_2_right {m1 m2 lo1 hi1 lo2 hi2}
    (h : MemEqOutside m1 m2 lo2 hi2) : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2 :=
  ⟨h.size_eq, fun i _ h2 hi1 hi2 => h.eq_out i h2 hi1 hi2⟩

private theorem pack_le32_eq (v : BitVec 32) :
    ((v.truncate 8).zeroExtend 32 |||
      (((v >>> 8).truncate 8).zeroExtend 32 <<< 8) |||
      (((v >>> 16).truncate 8).zeroExtend 32 <<< 16) |||
      (((v >>> 24).truncate 8).zeroExtend 32 <<< 24)) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, getLsbD_zext_shl _ _ j hj, getLsbD_zeroExtend',
    BitVec.getLsbD_ushiftRight]
  have hcase : (j < 8) ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) := by omega
  rcases hcase with h | h | h | h
  · simp [h, show ¬(8 ≤ j) by omega, show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega, hj]
  · simp [show ¬(j < 8) by omega, h.1, show j - 8 < 8 by omega,
      show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega, show 8 + (j - 8) = j by omega]
  · simp [show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega, h.1, show j - 16 < 8 by omega,
      show ¬(24 ≤ j) by omega, show 16 + (j - 16) = j by omega]
  · simp [show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega, show ¬(j - 16 < 8) by omega,
      h.1, show j - 24 < 8 by omega, show 24 + (j - 24) = j by omega]

private theorem pack_le64_eq (v : BitVec 64) :
    ((v.truncate 8).zeroExtend 64 |||
      (((v >>> 8).truncate 8).zeroExtend 64 <<< 8) |||
      (((v >>> 16).truncate 8).zeroExtend 64 <<< 16) |||
      (((v >>> 24).truncate 8).zeroExtend 64 <<< 24) |||
      (((v >>> 32).truncate 8).zeroExtend 64 <<< 32) |||
      (((v >>> 40).truncate 8).zeroExtend 64 <<< 40) |||
      (((v >>> 48).truncate 8).zeroExtend 64 <<< 48) |||
      (((v >>> 56).truncate 8).zeroExtend 64 <<< 56)) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, getLsbD_zext_shl _ _ j hj, getLsbD_zeroExtend',
    BitVec.getLsbD_ushiftRight]
  have hcase : (j < 8) ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) ∨
      (32 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 56) ∨ (56 ≤ j ∧ j < 64) := by omega
  rcases hcase with h | h | h | h | h | h | h | h
  · simp [h, hj, show ¬(8 ≤ j) by omega, show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega,
      show ¬(32 ≤ j) by omega, show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega]
  · simp [h.1, show ¬(j < 8) by omega, show j - 8 < 8 by omega, show 8 + (j - 8) = j by omega,
      show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega, show ¬(32 ≤ j) by omega,
      show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega]
  · simp [h.1, show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega, show j - 16 < 8 by omega,
      show 16 + (j - 16) = j by omega, show ¬(24 ≤ j) by omega, show ¬(32 ≤ j) by omega,
      show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega]
  · simp [h.1, show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega, show ¬(j - 16 < 8) by omega,
      show j - 24 < 8 by omega, show 24 + (j - 24) = j by omega, show ¬(32 ≤ j) by omega,
      show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega]
  · simp [h.1, show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega, show ¬(j - 16 < 8) by omega,
      show ¬(j - 24 < 8) by omega, show j - 32 < 8 by omega, show 32 + (j - 32) = j by omega,
      show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega]
  · simp [h.1, show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega, show ¬(j - 16 < 8) by omega,
      show ¬(j - 24 < 8) by omega, show ¬(j - 32 < 8) by omega, show j - 40 < 8 by omega,
      show 40 + (j - 40) = j by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega]
  · simp [h.1, show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega, show ¬(j - 16 < 8) by omega,
      show ¬(j - 24 < 8) by omega, show ¬(j - 32 < 8) by omega, show ¬(j - 40 < 8) by omega,
      show j - 48 < 8 by omega, show 48 + (j - 48) = j by omega, show ¬(56 ≤ j) by omega]
  · simp [h.1, show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega, show ¬(j - 16 < 8) by omega,
      show ¬(j - 24 < 8) by omega, show ¬(j - 32 < 8) by omega, show ¬(j - 40 < 8) by omega,
      show ¬(j - 48 < 8) by omega, show j - 56 < 8 by omega, show 56 + (j - 56) = j by omega]

theorem memStore8_ok {m : Mem} {addr : Nat} {b : BitVec 8} (h : addr < m.size) :
    ∃ m', memStore8 m addr b = .ok m' ∧ m'.size = m.size ∧
      MemEqOutside m m' addr (addr + 1) ∧ memLoad8 m' addr = .ok b := by
  refine ⟨m.set addr b h, ?_, by simp, ?_, ?_⟩
  · simp [memStore8, h]
  · refine ⟨by simp, fun i hout hi hi2 => ?_⟩
    have hne : addr ≠ i := by omega
    simp [Array.getElem_set, hne]
  · simp [memLoad8, h]

theorem memStore32LE_ok {m : Mem} {addr : Nat} {v : BitVec 32} (h : addr + 4 ≤ m.size) :
    ∃ m', memStore32LE m addr v = .ok m' ∧ m'.size = m.size ∧
      MemEqOutside m m' addr (addr + 4) ∧ memLoad32LE m' addr = .ok v := by
  let m1 := m.set addr (v.truncate 8) (by omega)
  let m2 := m1.set (addr + 1) ((v >>> 8).truncate 8) (by simp [m1]; omega)
  let m3 := m2.set (addr + 2) ((v >>> 16).truncate 8) (by simp [m2, m1]; omega)
  let m4 := m3.set (addr + 3) ((v >>> 24).truncate 8) (by simp [m3, m2, m1]; omega)
  have hm4_sz : m4.size = m.size := by simp [m4, m3, m2, m1]
  refine ⟨m4, ?_, hm4_sz, ?_, ?_⟩
  · simp [memStore32LE, h, m4, m3, m2, m1]
  · refine ⟨hm4_sz.symm, fun i hout hi hi2 => ?_⟩
    have h0 : addr ≠ i := by omega
    have h1 : addr + 1 ≠ i := by omega
    have h2 : addr + 2 ≠ i := by omega
    have h3 : addr + 3 ≠ i := by omega
    simp [m4, m3, m2, m1, Array.getElem_set, h0, h1, h2, h3]
  · have hsz4 : addr + 4 ≤ m4.size := by omega
    simp only [memLoad32LE, hsz4, ↓reduceDIte]
    congr 1
    have gb0 : m4[addr]'(by omega) = v.truncate 8 := by
      simp [m4, m3, m2, m1, Array.getElem_set]
    have gb1 : m4[addr + 1]'(by omega) = (v >>> 8).truncate 8 := by
      simp [m4, m3, m2, m1, Array.getElem_set]
    have gb2 : m4[addr + 2]'(by omega) = (v >>> 16).truncate 8 := by
      simp [m4, m3, m2, m1, Array.getElem_set]
    have gb3 : m4[addr + 3]'(by omega) = (v >>> 24).truncate 8 := by
      simp [m4]
    rw [gb0, gb1, gb2, gb3]
    exact pack_le32_eq v

theorem memStore64LE_ok {m : Mem} {addr : Nat} {v : BitVec 64} (h : addr + 8 ≤ m.size) :
    ∃ m', memStore64LE m addr v = .ok m' ∧ m'.size = m.size ∧
      MemEqOutside m m' addr (addr + 8) ∧ memLoad64LE m' addr = .ok v := by
  let m1 := m.set addr (v.truncate 8) (by omega)
  let m2 := m1.set (addr + 1) ((v >>> 8).truncate 8) (by simp [m1]; omega)
  let m3 := m2.set (addr + 2) ((v >>> 16).truncate 8) (by simp [m2, m1]; omega)
  let m4 := m3.set (addr + 3) ((v >>> 24).truncate 8) (by simp [m3, m2, m1]; omega)
  let m5 := m4.set (addr + 4) ((v >>> 32).truncate 8) (by simp [m4, m3, m2, m1]; omega)
  let m6 := m5.set (addr + 5) ((v >>> 40).truncate 8) (by simp [m5, m4, m3, m2, m1]; omega)
  let m7 := m6.set (addr + 6) ((v >>> 48).truncate 8) (by simp [m6, m5, m4, m3, m2, m1]; omega)
  let m8 := m7.set (addr + 7) ((v >>> 56).truncate 8) (by simp [m7, m6, m5, m4, m3, m2, m1]; omega)
  have hm8_sz : m8.size = m.size := by simp [m8, m7, m6, m5, m4, m3, m2, m1]
  refine ⟨m8, ?_, hm8_sz, ?_, ?_⟩
  · simp [memStore64LE, h, m8, m7, m6, m5, m4, m3, m2, m1]
  · refine ⟨hm8_sz.symm, fun i hout hi hi2 => ?_⟩
    simp [m8, m7, m6, m5, m4, m3, m2, m1, Array.getElem_set,
      show addr ≠ i by omega, show addr + 1 ≠ i by omega,
      show addr + 2 ≠ i by omega, show addr + 3 ≠ i by omega,
      show addr + 4 ≠ i by omega, show addr + 5 ≠ i by omega,
      show addr + 6 ≠ i by omega, show addr + 7 ≠ i by omega]
  · have hsz8 : addr + 8 ≤ m8.size := by omega
    simp only [memLoad64LE, hsz8, ↓reduceDIte]
    congr 1
    have gb0 : m8[addr]'(by omega) = v.truncate 8 := by
      simp [m8, m7, m6, m5, m4, m3, m2, m1, Array.getElem_set]
    have gb1 : m8[addr + 1]'(by omega) = (v >>> 8).truncate 8 := by
      simp [m8, m7, m6, m5, m4, m3, m2, m1, Array.getElem_set]
    have gb2 : m8[addr + 2]'(by omega) = (v >>> 16).truncate 8 := by
      simp [m8, m7, m6, m5, m4, m3, m2, m1, Array.getElem_set]
    have gb3 : m8[addr + 3]'(by omega) = (v >>> 24).truncate 8 := by
      simp [m8, m7, m6, m5, m4, m3, m2, m1, Array.getElem_set]
    have gb4 : m8[addr + 4]'(by omega) = (v >>> 32).truncate 8 := by
      simp [m8, m7, m6, m5, m4, m3, m2, m1, Array.getElem_set]
    have gb5 : m8[addr + 5]'(by omega) = (v >>> 40).truncate 8 := by
      simp [m8, m7, m6, m5, m4, m3, m2, m1, Array.getElem_set]
    have gb6 : m8[addr + 6]'(by omega) = (v >>> 48).truncate 8 := by
      simp [m8, m7, m6, m5, m4, m3, m2, m1, Array.getElem_set]
    have gb7 : m8[addr + 7]'(by omega) = (v >>> 56).truncate 8 := by
      simp [m8]
    rw [gb0, gb1, gb2, gb3, gb4, gb5, gb6, gb7]
    exact pack_le64_eq v

theorem memFillGo_props (m : Mem) (dst : Nat) (b : BitVec 8) (len : Nat) (h : dst + len ≤ m.size) :
    (memFillGo m dst b len).size = m.size ∧
    MemEqOutside m (memFillGo m dst b len) dst (dst + len) ∧
    (∀ i, dst ≤ i → i < dst + len → ∀ hi : i < (memFillGo m dst b len).size,
      (memFillGo m dst b len)[i]'hi = b) := by
  induction len generalizing m dst with
  | zero =>
    exact ⟨rfl, memEqOutside_refl m dst dst, fun i h1 h2 _ => by omega⟩
  | succ len ih =>
    simp only [memFillGo]
    have hd : dst < m.size := by omega
    simp only [hd, ↓reduceDIte]
    have h' : (dst + 1) + len ≤ (m.set dst b hd).size := by simp; omega
    obtain ⟨hsz, hout, hin⟩ := ih (m.set dst b hd) (dst + 1) h'
    refine ⟨by simpa using hsz, ?_, ?_⟩
    · refine ⟨by simpa using hsz.symm, fun i hio hi hi2 => ?_⟩
      have h1 : m[i]'hi = (m.set dst b hd)[i]'(by simp; omega) := by
        simp [Array.getElem_set, show dst ≠ i by omega]
      have h2 := hout.eq_out i (by omega) (by simp; omega) hi2
      exact h1.trans h2
    · intro i hlo hhi hi
      by_cases heq : i = dst
      · subst heq
        have h2 := hout.eq_out i (by omega) (by simp; omega) hi
        have hset : (m.set i b hd)[i]'(by simp; omega) = b := by simp
        exact h2.symm.trans hset
      · exact hin i (by omega) (by omega) hi

theorem memFill_ok {m : Mem} {dst : Nat} {b : BitVec 8} {len : Nat} (h : dst + len ≤ m.size) :
    ∃ m', memFill m dst b len = .ok m' ∧ m'.size = m.size ∧
      MemEqOutside m m' dst (dst + len) ∧
      (∀ i, dst ≤ i → i < dst + len → memLoad8 m' i = .ok b) := by
  obtain ⟨hsz, hout, hin⟩ := memFillGo_props m dst b len h
  refine ⟨memFillGo m dst b len, by simp [memFill, h], hsz, hout, ?_⟩
  intro i hlo hhi
  have hi : i < (memFillGo m dst b len).size := by omega
  simp [memLoad8, hi, hin i hlo hhi hi]

theorem memLoad8_frame {m1 m2 lo hi addr}
    (hf : MemEqOutside m1 m2 lo hi) (hdisj : addr < lo ∨ hi ≤ addr) :
    memLoad8 m2 addr = memLoad8 m1 addr := by
  unfold memLoad8
  by_cases h : addr < m1.size
  · have h2 : addr < m2.size := hf.size_eq ▸ h
    simp only [h, h2, ↓reduceDIte]
    exact congrArg Except.ok (hf.eq_out addr hdisj h h2).symm
  · have h2 : ¬(addr < m2.size) := hf.size_eq ▸ h
    simp only [h2, ↓reduceDIte, hf.size_eq]

theorem memLoad8_frame2 {m1 m2 lo1 hi1 lo2 hi2 addr}
    (hf : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (h1 : addr < lo1 ∨ hi1 ≤ addr) (h2 : addr < lo2 ∨ hi2 ≤ addr) :
    memLoad8 m2 addr = memLoad8 m1 addr := by
  unfold memLoad8
  by_cases h : addr < m1.size
  · have h' : addr < m2.size := hf.size_eq ▸ h
    simp only [h, h', ↓reduceDIte]
    exact congrArg Except.ok (hf.eq_out addr h1 h2 h h').symm
  · have h' : ¬(addr < m2.size) := hf.size_eq ▸ h
    simp only [h', ↓reduceDIte, hf.size_eq]

theorem memLoad32LE_frame {m1 m2 lo hi addr}
    (hf : MemEqOutside m1 m2 lo hi) (hdisj : addr + 4 ≤ lo ∨ hi ≤ addr) :
    memLoad32LE m2 addr = memLoad32LE m1 addr := by
  unfold memLoad32LE
  by_cases h : addr + 4 ≤ m1.size
  · have h2 : addr + 4 ≤ m2.size := hf.size_eq ▸ h
    simp only [h, h2, ↓reduceDIte]
    have e0 := (hf.eq_out addr (by omega) (by omega) (by omega)).symm
    have e1 := (hf.eq_out (addr + 1) (by omega) (by omega) (by omega)).symm
    have e2 := (hf.eq_out (addr + 2) (by omega) (by omega) (by omega)).symm
    have e3 := (hf.eq_out (addr + 3) (by omega) (by omega) (by omega)).symm
    rw [e0, e1, e2, e3]
  · have h2 : ¬(addr + 4 ≤ m2.size) := hf.size_eq ▸ h
    simp only [h2, ↓reduceDIte, hf.size_eq]

theorem memLoad64LE_frame {m1 m2 lo hi addr}
    (hf : MemEqOutside m1 m2 lo hi) (hdisj : addr + 8 ≤ lo ∨ hi ≤ addr) :
    memLoad64LE m2 addr = memLoad64LE m1 addr := by
  unfold memLoad64LE
  by_cases h : addr + 8 ≤ m1.size
  · have h2 : addr + 8 ≤ m2.size := hf.size_eq ▸ h
    simp only [h, h2, ↓reduceDIte]
    have e0 := (hf.eq_out addr (by omega) (by omega) (by omega)).symm
    have e1 := (hf.eq_out (addr + 1) (by omega) (by omega) (by omega)).symm
    have e2 := (hf.eq_out (addr + 2) (by omega) (by omega) (by omega)).symm
    have e3 := (hf.eq_out (addr + 3) (by omega) (by omega) (by omega)).symm
    have e4 := (hf.eq_out (addr + 4) (by omega) (by omega) (by omega)).symm
    have e5 := (hf.eq_out (addr + 5) (by omega) (by omega) (by omega)).symm
    have e6 := (hf.eq_out (addr + 6) (by omega) (by omega) (by omega)).symm
    have e7 := (hf.eq_out (addr + 7) (by omega) (by omega) (by omega)).symm
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
  · have h2 : ¬(addr + 8 ≤ m2.size) := hf.size_eq ▸ h
    simp only [h2, ↓reduceDIte, hf.size_eq]

theorem readBytes_frame {m1 m2 lo hi src len}
    (hf : MemEqOutside m1 m2 lo hi) (hdisj : src + len ≤ lo ∨ hi ≤ src) :
    readBytes m2 src len = readBytes m1 src len := by
  simp only [readBytes, List.map_inj_left, List.mem_range]
  intro i hi
  by_cases h : src + i < m1.size
  · have h2 : src + i < m2.size := hf.size_eq ▸ h
    simp only [h, h2, ↓reduceDIte]
    exact (hf.eq_out (src + i) (by omega) h h2).symm
  · have h2 : ¬(src + i < m2.size) := hf.size_eq ▸ h
    simp only [h, h2, ↓reduceDIte]

theorem readBytes_frame2 {m1 m2 lo1 hi1 lo2 hi2 src len}
    (hf : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (h1 : src + len ≤ lo1 ∨ hi1 ≤ src) (h2 : src + len ≤ lo2 ∨ hi2 ≤ src) :
    readBytes m2 src len = readBytes m1 src len := by
  simp only [readBytes, List.map_inj_left, List.mem_range]
  intro i hi
  by_cases h : src + i < m1.size
  · have h' : src + i < m2.size := hf.size_eq ▸ h
    simp only [h, h', ↓reduceDIte]
    exact (hf.eq_out (src + i) (by omega) (by omega) h h').symm
  · have h' : ¬(src + i < m2.size) := hf.size_eq ▸ h
    simp only [h, h', ↓reduceDIte]

theorem readBytes_eq_of_memLoad8 {m : Mem} {src : Nat} {bs : Spec.Bytes}
    (h : ∀ i (hi : i < bs.length), memLoad8 m (src + i) = .ok (bs[i]'hi)) :
    readBytes m src bs.length = bs := by
  apply List.ext_getElem
  · simp [readBytes]
  · intro i h1 h2
    simp only [readBytes, List.getElem_map, List.getElem_range]
    have hl := h i h2
    simp only [memLoad8] at hl
    split at hl
    · rename_i hlt; simp [hlt]; exact Except.ok.inj hl
    · cases hl

theorem memLoad8_of_readBytes {m : Mem} {src : Nat} {bs : Spec.Bytes}
    (hbound : src + bs.length ≤ m.size)
    (hr : readBytes m src bs.length = bs)
    {i : Nat} (hi : i < bs.length) :
    memLoad8 m (src + i) = .ok (bs[i]'hi) := by
  have hlt : src + i < m.size := by omega
  simp only [memLoad8, hlt, ↓reduceDIte]
  have hget : (readBytes m src bs.length)[i]'(by simp [readBytes]; exact hi) = bs[i]'hi := by
    simp [hr]
  simpa [readBytes, hlt] using hget

theorem writeBytes_props (m : Mem) (dst : Nat) (bs : List (BitVec 8)) (h : dst + bs.length ≤ m.size) :
    (writeBytes m dst bs).size = m.size ∧
    MemEqOutside m (writeBytes m dst bs) dst (dst + bs.length) ∧
    (∀ i (hi : i < bs.length), memLoad8 (writeBytes m dst bs) (dst + i) = .ok (bs[i]'hi)) := by
  induction bs generalizing m dst with
  | nil =>
    exact ⟨rfl, memEqOutside_refl m dst dst, fun i hi => by simp at hi⟩
  | cons b rest ih =>
    simp only [writeBytes, List.length_cons] at h ⊢
    have hd : dst < m.size := by omega
    simp only [hd, ↓reduceDIte]
    have h' : (dst + 1) + rest.length ≤ (m.set dst b hd).size := by simp; omega
    obtain ⟨hsz, hout, hin⟩ := ih (m.set dst b hd) (dst + 1) h'
    refine ⟨by simpa using hsz, ?_, ?_⟩
    · refine ⟨by simpa using hsz.symm, fun i hio hi hi2 => ?_⟩
      have h1 : m[i]'hi = (m.set dst b hd)[i]'(by simp; omega) := by
        simp [Array.getElem_set, show dst ≠ i by omega]
      exact h1.trans (hout.eq_out i (by omega) (by simp; omega) hi2)
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        have hfr := memLoad8_frame (addr := dst) hout (Or.inl (by omega))
        rw [hfr]
        simp [memLoad8, hd]
      | succ i' =>
        have hi' : i' < rest.length := by omega
        have heq : dst + (i' + 1) = (dst + 1) + i' := by omega
        rw [heq]
        simpa using hin i' hi'

theorem memLoad32LE_of_bytes {m : Mem} {addr : Nat} {v : BitVec 32}
    (h0 : memLoad8 m addr = .ok (v.truncate 8))
    (h1 : memLoad8 m (addr + 1) = .ok ((v >>> 8).truncate 8))
    (h2 : memLoad8 m (addr + 2) = .ok ((v >>> 16).truncate 8))
    (h3 : memLoad8 m (addr + 3) = .ok ((v >>> 24).truncate 8)) :
    memLoad32LE m addr = .ok v := by
  have extract : ∀ a b, memLoad8 m a = .ok b → ∃ ha : a < m.size, m[a]'ha = b := by
    intro a b hb; simp only [memLoad8] at hb; split at hb
    · exact ⟨‹_›, Except.ok.inj hb⟩
    · cases hb
  obtain ⟨ha0, e0⟩ := extract _ _ h0
  obtain ⟨ha1, e1⟩ := extract _ _ h1
  obtain ⟨ha2, e2⟩ := extract _ _ h2
  obtain ⟨ha3, e3⟩ := extract _ _ h3
  have hsz : addr + 4 ≤ m.size := by omega
  simp only [memLoad32LE, hsz, ↓reduceDIte, e0, e1, e2, e3]
  congr 1
  exact pack_le32_eq v

theorem memLoad64LE_of_bytes {m : Mem} {addr : Nat} {v : BitVec 64}
    (h0 : memLoad8 m addr = .ok (v.truncate 8))
    (h1 : memLoad8 m (addr + 1) = .ok ((v >>> 8).truncate 8))
    (h2 : memLoad8 m (addr + 2) = .ok ((v >>> 16).truncate 8))
    (h3 : memLoad8 m (addr + 3) = .ok ((v >>> 24).truncate 8))
    (h4 : memLoad8 m (addr + 4) = .ok ((v >>> 32).truncate 8))
    (h5 : memLoad8 m (addr + 5) = .ok ((v >>> 40).truncate 8))
    (h6 : memLoad8 m (addr + 6) = .ok ((v >>> 48).truncate 8))
    (h7 : memLoad8 m (addr + 7) = .ok ((v >>> 56).truncate 8)) :
    memLoad64LE m addr = .ok v := by
  have extract : ∀ a b, memLoad8 m a = .ok b → ∃ ha : a < m.size, m[a]'ha = b := by
    intro a b hb; simp only [memLoad8] at hb; split at hb
    · exact ⟨‹_›, Except.ok.inj hb⟩
    · cases hb
  obtain ⟨ha0, e0⟩ := extract _ _ h0
  obtain ⟨ha1, e1⟩ := extract _ _ h1
  obtain ⟨ha2, e2⟩ := extract _ _ h2
  obtain ⟨ha3, e3⟩ := extract _ _ h3
  obtain ⟨ha4, e4⟩ := extract _ _ h4
  obtain ⟨ha5, e5⟩ := extract _ _ h5
  obtain ⟨ha6, e6⟩ := extract _ _ h6
  obtain ⟨ha7, e7⟩ := extract _ _ h7
  have hsz : addr + 8 ≤ m.size := by omega
  simp only [memLoad64LE, hsz, ↓reduceDIte, e0, e1, e2, e3, e4, e5, e6, e7]
  congr 1
  exact pack_le64_eq v

/-! ## 5. ConstantsOK and ScratchZero -/

def ConstantsOK (m : Mem) : Prop :=
  IO_BASE ≤ m.size ∧
  (∀ i < 8,  memLoad32LE m (ADDR_H256 + 4 * i) = .ok Spec.SHA256.H0[i]!) ∧
  (∀ i < 64, memLoad32LE m (ADDR_K256 + 4 * i) = .ok Spec.SHA256.K[i]!) ∧
  (∀ i < 8,  memLoad64LE m (ADDR_H512 + 8 * i) = .ok Spec.SHA512.H0[i]!) ∧
  (∀ i < 80, memLoad64LE m (ADDR_K512 + 8 * i) = .ok Spec.SHA512.K[i]!) ∧
  (∀ i < 24, memLoad64LE m (ADDR_KECCAK_RC + 8 * i) = .ok Spec.Keccak.rc[i]!) ∧
  (∀ i < 25, memLoad8 m (ADDR_KECCAK_ROT + i) = .ok (BitVec.ofNat 8 Spec.Keccak.rotations[i]!)) ∧
  (∀ i < 25, memLoad8 m (ADDR_KECCAK_PI_SRC + i) = .ok (BitVec.ofNat 8 ((i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5))))

def ScratchZero (m : Mem) : Prop :=
  ∀ i, SCRATCH_BASE ≤ i → i < SCRATCH_BASE + SCRATCH_LEN → memLoad8 m i = .ok 0#8

theorem ConstantsOK.preserve {m1 m2 lo hi}
    (hc : ConstantsOK m1) (hf : MemEqOutside m1 m2 lo hi) (hlo : SCRATCH_BASE ≤ lo) :
    ConstantsOK m2 := by
  rcases hc with ⟨hsz, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨by rw [← hf.size_eq]; exact hsz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [memLoad32LE_frame hf (Or.inl (by simp [ADDR_H256, SCRATCH_BASE] at *; omega))]; exact h1 i hi
  · intro i hi; rw [memLoad32LE_frame hf (Or.inl (by simp [ADDR_K256, SCRATCH_BASE] at *; omega))]; exact h2 i hi
  · intro i hi; rw [memLoad64LE_frame hf (Or.inl (by simp [ADDR_H512, SCRATCH_BASE] at *; omega))]; exact h3 i hi
  · intro i hi; rw [memLoad64LE_frame hf (Or.inl (by simp [ADDR_K512, SCRATCH_BASE] at *; omega))]; exact h4 i hi
  · intro i hi; rw [memLoad64LE_frame hf (Or.inl (by simp [ADDR_KECCAK_RC, SCRATCH_BASE] at *; omega))]; exact h5 i hi
  · intro i hi; rw [memLoad8_frame hf (Or.inl (by simp [ADDR_KECCAK_ROT, SCRATCH_BASE] at *; omega))]; exact h6 i hi
  · intro i hi; rw [memLoad8_frame hf (Or.inl (by simp [ADDR_KECCAK_PI_SRC, SCRATCH_BASE] at *; omega))]; exact h7 i hi

theorem ConstantsOK.preserve2 {m1 m2 lo1 hi1 lo2 hi2}
    (hc : ConstantsOK m1) (hf : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (hlo1 : SCRATCH_BASE ≤ lo1) (hlo2 : SCRATCH_BASE ≤ lo2) :
    ConstantsOK m2 := by
  have hsingle : MemEqOutside m1 m2 SCRATCH_BASE m1.size :=
    ⟨hf.size_eq, fun i hout hi1 hi2 => hf.eq_out i (by omega) (by omega) hi1 hi2⟩
  exact hc.preserve hsingle (Nat.le_refl _)

private theorem flatMap_encodeU32LE_len (ws : List (BitVec 32)) :
    (ws.flatMap encodeU32LE).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [encodeU32LE, ih]; omega

private theorem flatMap_encodeU64LE_len (ws : List (BitVec 64)) :
    (ws.flatMap encodeU64LE).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [encodeU64LE, ih]; omega

private theorem flatMap_encodeU32LE_get (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) (k : Nat) (hk : k < 4) :
    (ws.flatMap encodeU32LE)[4 * i + k]'(by rw [flatMap_encodeU32LE_len]; omega) =
      (encodeU32LE (ws[i]'hi))[k]'(by simp [encodeU32LE]; exact hk) := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [encodeU32LE]; exact hk)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (encodeU32LE w).length = 4 := rfl
      rw [List.getElem_append_right (by omega)]
      have hidx : 4 * (i' + 1) + k - (encodeU32LE w).length = 4 * i' + k := by omega
      simp only [hidx]
      exact ih i' (by simpa using hi)

private theorem flatMap_encodeU64LE_get (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) (k : Nat) (hk : k < 8) :
    (ws.flatMap encodeU64LE)[8 * i + k]'(by rw [flatMap_encodeU64LE_len]; omega) =
      (encodeU64LE (ws[i]'hi))[k]'(by simp [encodeU64LE]; exact hk) := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [encodeU64LE]; exact hk)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (encodeU64LE w).length = 8 := rfl
      rw [List.getElem_append_right (by omega)]
      have hidx : 8 * (i' + 1) + k - (encodeU64LE w).length = 8 * i' + k := by omega
      simp only [hidx]
      exact ih i' (by simpa using hi)

private theorem memLoad32LE_writeBytes_u32 (m : Mem) (base : Nat) (ws : List (BitVec 32))
    (h : base + 4 * ws.length ≤ m.size) (i : Nat) (hi : i < ws.length) :
    memLoad32LE (writeBytes m base (ws.flatMap encodeU32LE)) (base + 4 * i) = .ok ws[i]! := by
  have hb : base + (ws.flatMap encodeU32LE).length ≤ m.size := by rw [flatMap_encodeU32LE_len]; exact h
  obtain ⟨_, _, hin⟩ := writeBytes_props m base (ws.flatMap encodeU32LE) hb
  have hbang : ws[i]! = ws[i]'hi := by simp [getElem!_pos ws i hi]
  rw [hbang]
  apply memLoad32LE_of_bytes
  · have := hin (4 * i + 0) (by rw [flatMap_encodeU32LE_len]; omega)
    rw [flatMap_encodeU32LE_get ws i hi 0 (by omega)] at this; simpa [encodeU32LE] using this
  · have := hin (4 * i + 1) (by rw [flatMap_encodeU32LE_len]; omega)
    rw [flatMap_encodeU32LE_get ws i hi 1 (by omega)] at this; simpa [encodeU32LE, Nat.add_assoc] using this
  · have := hin (4 * i + 2) (by rw [flatMap_encodeU32LE_len]; omega)
    rw [flatMap_encodeU32LE_get ws i hi 2 (by omega)] at this; simpa [encodeU32LE, Nat.add_assoc] using this
  · have := hin (4 * i + 3) (by rw [flatMap_encodeU32LE_len]; omega)
    rw [flatMap_encodeU32LE_get ws i hi 3 (by omega)] at this; simpa [encodeU32LE, Nat.add_assoc] using this

private theorem memLoad64LE_writeBytes_u64 (m : Mem) (base : Nat) (ws : List (BitVec 64))
    (h : base + 8 * ws.length ≤ m.size) (i : Nat) (hi : i < ws.length) :
    memLoad64LE (writeBytes m base (ws.flatMap encodeU64LE)) (base + 8 * i) = .ok ws[i]! := by
  have hb : base + (ws.flatMap encodeU64LE).length ≤ m.size := by rw [flatMap_encodeU64LE_len]; exact h
  obtain ⟨_, _, hin⟩ := writeBytes_props m base (ws.flatMap encodeU64LE) hb
  have hbang : ws[i]! = ws[i]'hi := by simp [getElem!_pos ws i hi]
  rw [hbang]
  apply memLoad64LE_of_bytes
  · have := hin (8 * i + 0) (by rw [flatMap_encodeU64LE_len]; omega)
    rw [flatMap_encodeU64LE_get ws i hi 0 (by omega)] at this; simpa [encodeU64LE] using this
  · have := hin (8 * i + 1) (by rw [flatMap_encodeU64LE_len]; omega)
    rw [flatMap_encodeU64LE_get ws i hi 1 (by omega)] at this; simpa [encodeU64LE, Nat.add_assoc] using this
  · have := hin (8 * i + 2) (by rw [flatMap_encodeU64LE_len]; omega)
    rw [flatMap_encodeU64LE_get ws i hi 2 (by omega)] at this; simpa [encodeU64LE, Nat.add_assoc] using this
  · have := hin (8 * i + 3) (by rw [flatMap_encodeU64LE_len]; omega)
    rw [flatMap_encodeU64LE_get ws i hi 3 (by omega)] at this; simpa [encodeU64LE, Nat.add_assoc] using this
  · have := hin (8 * i + 4) (by rw [flatMap_encodeU64LE_len]; omega)
    rw [flatMap_encodeU64LE_get ws i hi 4 (by omega)] at this; simpa [encodeU64LE, Nat.add_assoc] using this
  · have := hin (8 * i + 5) (by rw [flatMap_encodeU64LE_len]; omega)
    rw [flatMap_encodeU64LE_get ws i hi 5 (by omega)] at this; simpa [encodeU64LE, Nat.add_assoc] using this
  · have := hin (8 * i + 6) (by rw [flatMap_encodeU64LE_len]; omega)
    rw [flatMap_encodeU64LE_get ws i hi 6 (by omega)] at this; simpa [encodeU64LE, Nat.add_assoc] using this
  · have := hin (8 * i + 7) (by rw [flatMap_encodeU64LE_len]; omega)
    rw [flatMap_encodeU64LE_get ws i hi 7 (by omega)] at this; simpa [encodeU64LE, Nat.add_assoc] using this

private theorem len_H256 : Spec.SHA256.H0.length = 8 := rfl
private theorem len_K256 : Spec.SHA256.K.length = 64 := rfl
private theorem len_H512 : Spec.SHA512.H0.length = 8 := rfl
private theorem len_K512 : Spec.SHA512.K.length = 80 := rfl
private theorem len_RC : Spec.Keccak.rc.toList.length = 24 := rfl
private theorem len_ROT : Spec.Keccak.rotations.toList.length = 25 := rfl
private theorem len_PI : keccakPiSrcList.length = 25 := rfl

private theorem foldl_data_7 (m0 : Mem) (s1 s2 s3 s4 s5 s6 s7 : DataSeg) :
    [s1, s2, s3, s4, s5, s6, s7].foldl (fun m s => writeBytes m s.offset s.bytes) m0 =
      writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes m0
        s1.offset s1.bytes) s2.offset s2.bytes) s3.offset s3.bytes) s4.offset s4.bytes)
        s5.offset s5.bytes) s6.offset s6.bytes) s7.offset s7.bytes := rfl

private theorem initMem_chain_props (m0 : Mem) (hsz0 : IO_BASE ≤ m0.size) :
    let m7 := dataSegments.foldl (fun m s => writeBytes m s.offset s.bytes) m0
    m7.size = m0.size ∧ ConstantsOK m7 := by
  dsimp only
  unfold dataSegments
  rw [foldl_data_7]
  dsimp only
  generalize hm1 : writeBytes m0 ADDR_H256 (Spec.SHA256.H0.flatMap encodeU32LE) = m1
  generalize hm2 : writeBytes m1 ADDR_K256 (Spec.SHA256.K.flatMap encodeU32LE) = m2
  generalize hm3 : writeBytes m2 ADDR_H512 (Spec.SHA512.H0.flatMap encodeU64LE) = m3
  generalize hm4 : writeBytes m3 ADDR_K512 (Spec.SHA512.K.flatMap encodeU64LE) = m4
  generalize hm5 : writeBytes m4 ADDR_KECCAK_RC (Spec.Keccak.rc.toList.flatMap encodeU64LE) = m5
  generalize hm6 : writeBytes m5 ADDR_KECCAK_ROT (Spec.Keccak.rotations.toList.map (BitVec.ofNat 8)) = m6
  generalize hm7 : writeBytes m6 ADDR_KECCAK_PI_SRC keccakPiSrcList = m7
  have l1 : (Spec.SHA256.H0.flatMap encodeU32LE).length = 32 := by rw [flatMap_encodeU32LE_len, len_H256]
  have l2 : (Spec.SHA256.K.flatMap encodeU32LE).length = 256 := by rw [flatMap_encodeU32LE_len, len_K256]
  have l3 : (Spec.SHA512.H0.flatMap encodeU64LE).length = 64 := by rw [flatMap_encodeU64LE_len, len_H512]
  have l4 : (Spec.SHA512.K.flatMap encodeU64LE).length = 640 := by rw [flatMap_encodeU64LE_len, len_K512]
  have l5 : (Spec.Keccak.rc.toList.flatMap encodeU64LE).length = 192 := by rw [flatMap_encodeU64LE_len, len_RC]
  have l6 : (Spec.Keccak.rotations.toList.map (BitVec.ofNat 8)).length = 25 := by rw [List.length_map, len_ROT]
  have l7 : keccakPiSrcList.length = 25 := len_PI
  have hIO : 1241 ≤ IO_BASE := by decide
  obtain ⟨sz1, f1, _⟩ := writeBytes_props m0 ADDR_H256 (Spec.SHA256.H0.flatMap encodeU32LE) (by rw [l1]; simp only [ADDR_H256]; omega)
  rw [hm1] at sz1 f1
  obtain ⟨sz2, f2, _⟩ := writeBytes_props m1 ADDR_K256 (Spec.SHA256.K.flatMap encodeU32LE) (by rw [l2, sz1]; simp only [ADDR_K256]; omega)
  rw [hm2] at sz2 f2
  obtain ⟨sz3, f3, _⟩ := writeBytes_props m2 ADDR_H512 (Spec.SHA512.H0.flatMap encodeU64LE) (by rw [l3, sz2, sz1]; simp only [ADDR_H512]; omega)
  rw [hm3] at sz3 f3
  obtain ⟨sz4, f4, _⟩ := writeBytes_props m3 ADDR_K512 (Spec.SHA512.K.flatMap encodeU64LE) (by rw [l4, sz3, sz2, sz1]; simp only [ADDR_K512]; omega)
  rw [hm4] at sz4 f4
  obtain ⟨sz5, f5, _⟩ := writeBytes_props m4 ADDR_KECCAK_RC (Spec.Keccak.rc.toList.flatMap encodeU64LE) (by rw [l5, sz4, sz3, sz2, sz1]; simp only [ADDR_KECCAK_RC]; omega)
  rw [hm5] at sz5 f5
  obtain ⟨sz6, f6, in6⟩ := writeBytes_props m5 ADDR_KECCAK_ROT (Spec.Keccak.rotations.toList.map (BitVec.ofNat 8)) (by rw [l6, sz5, sz4, sz3, sz2, sz1]; simp only [ADDR_KECCAK_ROT]; omega)
  rw [hm6] at sz6 f6 in6
  obtain ⟨sz7, f7, in7⟩ := writeBytes_props m6 ADDR_KECCAK_PI_SRC keccakPiSrcList (by rw [l7, sz6, sz5, sz4, sz3, sz2, sz1]; simp only [ADDR_KECCAK_PI_SRC]; omega)
  rw [hm7] at sz7 f7 in7
  have hsz7 : m7.size = m0.size := by omega
  refine ⟨hsz7, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [memLoad32LE_frame f7 (Or.inl (by simp only [ADDR_H256, ADDR_KECCAK_PI_SRC]; omega)),
        memLoad32LE_frame f6 (Or.inl (by simp only [ADDR_H256, ADDR_KECCAK_ROT]; omega)),
        memLoad32LE_frame f5 (Or.inl (by simp only [ADDR_H256, ADDR_KECCAK_RC]; omega)),
        memLoad32LE_frame f4 (Or.inl (by simp only [ADDR_H256, ADDR_K512]; omega)),
        memLoad32LE_frame f3 (Or.inl (by simp only [ADDR_H256, ADDR_H512]; omega)),
        memLoad32LE_frame f2 (Or.inl (by simp only [ADDR_H256, ADDR_K256]; omega))]
    rw [← hm1]
    exact memLoad32LE_writeBytes_u32 m0 ADDR_H256 Spec.SHA256.H0
      (by rw [len_H256]; simp only [ADDR_H256]; omega) i (by rw [len_H256]; exact hi)
  · intro i hi
    rw [memLoad32LE_frame f7 (Or.inl (by simp only [ADDR_K256, ADDR_KECCAK_PI_SRC]; omega)),
        memLoad32LE_frame f6 (Or.inl (by simp only [ADDR_K256, ADDR_KECCAK_ROT]; omega)),
        memLoad32LE_frame f5 (Or.inl (by simp only [ADDR_K256, ADDR_KECCAK_RC]; omega)),
        memLoad32LE_frame f4 (Or.inl (by simp only [ADDR_K256, ADDR_K512]; omega)),
        memLoad32LE_frame f3 (Or.inl (by simp only [ADDR_K256, ADDR_H512]; omega))]
    rw [← hm2]
    exact memLoad32LE_writeBytes_u32 m1 ADDR_K256 Spec.SHA256.K
      (by rw [len_K256, sz1]; simp only [ADDR_K256]; omega) i (by rw [len_K256]; exact hi)
  · intro i hi
    rw [memLoad64LE_frame f7 (Or.inl (by simp only [ADDR_H512, ADDR_KECCAK_PI_SRC]; omega)),
        memLoad64LE_frame f6 (Or.inl (by simp only [ADDR_H512, ADDR_KECCAK_ROT]; omega)),
        memLoad64LE_frame f5 (Or.inl (by simp only [ADDR_H512, ADDR_KECCAK_RC]; omega)),
        memLoad64LE_frame f4 (Or.inl (by simp only [ADDR_H512, ADDR_K512]; omega))]
    rw [← hm3]
    exact memLoad64LE_writeBytes_u64 m2 ADDR_H512 Spec.SHA512.H0
      (by rw [len_H512, sz2, sz1]; simp only [ADDR_H512]; omega) i (by rw [len_H512]; exact hi)
  · intro i hi
    rw [memLoad64LE_frame f7 (Or.inl (by simp only [ADDR_K512, ADDR_KECCAK_PI_SRC]; omega)),
        memLoad64LE_frame f6 (Or.inl (by simp only [ADDR_K512, ADDR_KECCAK_ROT]; omega)),
        memLoad64LE_frame f5 (Or.inl (by simp only [ADDR_K512, ADDR_KECCAK_RC]; omega))]
    rw [← hm4]
    exact memLoad64LE_writeBytes_u64 m3 ADDR_K512 Spec.SHA512.K
      (by rw [len_K512, sz3, sz2, sz1]; simp only [ADDR_K512]; omega) i (by rw [len_K512]; exact hi)
  · intro i hi
    rw [memLoad64LE_frame f7 (Or.inl (by simp only [ADDR_KECCAK_RC, ADDR_KECCAK_PI_SRC]; omega)),
        memLoad64LE_frame f6 (Or.inl (by simp only [ADDR_KECCAK_RC, ADDR_KECCAK_ROT]; omega))]
    rw [← hm5]
    have hrc := memLoad64LE_writeBytes_u64 m4 ADDR_KECCAK_RC Spec.Keccak.rc.toList
      (by rw [len_RC, sz4, sz3, sz2, sz1]; simp only [ADDR_KECCAK_RC]; omega) i (by rw [len_RC]; exact hi)
    have hrc_eq : Spec.Keccak.rc.toList[i]! = Spec.Keccak.rc[i]! := by
      have hi1 : i < Spec.Keccak.rc.toList.length := by rw [len_RC]; exact hi
      have hi2 : i < Spec.Keccak.rc.size := by simpa using hi1
      rw [getElem!_pos Spec.Keccak.rc.toList i hi1, getElem!_pos Spec.Keccak.rc i hi2]
      rfl
    rwa [hrc_eq] at hrc
  · intro i hi
    rw [memLoad8_frame f7 (Or.inl (by simp only [ADDR_KECCAK_ROT, ADDR_KECCAK_PI_SRC]; omega))]
    have hrot := in6 i (by rw [l6]; exact hi)
    have hi2 : i < Spec.Keccak.rotations.size := by
      have : i < Spec.Keccak.rotations.toList.length := by rw [len_ROT]; exact hi
      simpa using this
    have hget : (Spec.Keccak.rotations.toList.map (BitVec.ofNat 8))[i]'(by rw [l6]; exact hi) =
        BitVec.ofNat 8 Spec.Keccak.rotations[i]! := by
      rw [List.getElem_map, getElem!_pos Spec.Keccak.rotations i hi2]
      rfl
    rw [hget] at hrot
    exact hrot
  · intro i hi
    have hpi := in7 i (by rw [l7]; exact hi)
    have hget : keccakPiSrcList[i]'(by rw [l7]; exact hi) =
        BitVec.ofNat 8 ((i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)) := by
      simp [keccakPiSrcList]
    rw [hget] at hpi
    exact hpi

private theorem initMem_primitives_fold (pages : Nat) :
    initMem primitivesModule pages =
      dataSegments.foldl (fun m s => writeBytes m s.offset s.bytes)
        (Array.replicate (pages * 65536) (0#8)) := rfl

theorem initMem_size (pages : Nat) (hp : 1 ≤ pages) :
    (initMem primitivesModule pages).size = pages * 65536 := by
  rw [initMem_primitives_fold]
  have hsz0 : (Array.replicate (pages * 65536) (0#8)).size = pages * 65536 := by simp
  have hIO : IO_BASE ≤ (Array.replicate (pages * 65536) (0#8)).size := by
    rw [hsz0]; simp only [IO_BASE]; omega
  exact (initMem_chain_props (Array.replicate (pages * 65536) (0#8)) hIO).1.trans hsz0

theorem initMem_constantsOK (pages : Nat) (hp : 1 ≤ pages) :
    ConstantsOK (initMem primitivesModule pages) := by
  rw [initMem_primitives_fold]
  have hsz0 : (Array.replicate (pages * 65536) (0#8)).size = pages * 65536 := by simp
  have hIO : IO_BASE ≤ (Array.replicate (pages * 65536) (0#8)).size := by
    rw [hsz0]; simp only [IO_BASE]; omega
  exact (initMem_chain_props (Array.replicate (pages * 65536) (0#8)) hIO).2

theorem steps_zeroScratch (mod : Module) (stk : List Val) (locs : Array Val) (mem : Mem)
    (hsz : SCRATCH_BASE + SCRATCH_LEN ≤ mem.size) :
    ∃ mem', Steps mod { stack := stk, locals := locs, mem := mem } zeroScratch
      .normal { stack := stk, locals := locs, mem := mem' } [.fill SCRATCH_BASE SCRATCH_LEN] ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) ∧
      ScratchZero mem' := by
  obtain ⟨mem', hfill, hmsz, hfr, hzero⟩ := memFill_ok (m := mem) (dst := SCRATCH_BASE) (b := 0#8) (len := SCRATCH_LEN) hsz
  refine ⟨mem', ?_, hmsz, hfr, hzero⟩
  unfold zeroScratch
  have hsb : (BitVec.ofNat 32 SCRATCH_BASE).toNat = SCRATCH_BASE := by decide
  have hsl : (BitVec.ofNat 32 SCRATCH_LEN).toNat = SCRATCH_LEN := by decide
  have h0 : (BitVec.ofNat 32 0).truncate 8 = 0#8 := rfl
  apply step_u32
  apply step_u32
  apply step_u32
  have htr : [WasmLeak.fill SCRATCH_BASE SCRATCH_LEN] =
      [WasmLeak.fill (BitVec.ofNat 32 SCRATCH_BASE).toNat (BitVec.ofNat 32 SCRATCH_LEN).toNat] := by
    simp [hsb, hsl]
  rw [htr]
  exact step_memFill (by rw [hsb, hsl, h0]; exact hfill) (steps_nil _ _)

/-! ## 6. Big-Endian Load/Store Helpers and BitVec Identities -/

theorem bv32_xor_allOnes (x : BitVec 32) : x ^^^ 0xFFFFFFFF#32 = ~~~x := by
  rw [show (0xFFFFFFFF#32 : BitVec 32) = BitVec.allOnes 32 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hi,
    decide_true, Bool.true_and, Bool.xor_true]

theorem bv64_xor_allOnes (x : BitVec 64) : x ^^^ 0xFFFFFFFFFFFFFFFF#64 = ~~~x := by
  rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hi,
    decide_true, Bool.true_and, Bool.xor_true]

theorem pack_be32_eq_concat (b0 b1 b2 b3 : BitVec 8) :
    ((b0.zeroExtend 32 <<< 24) ||| (b1.zeroExtend 32 <<< 16) |||
     (b2.zeroExtend 32 <<< 8)  ||| b3.zeroExtend 32) =
    b0 ++ b1 ++ b2 ++ b3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, getLsbD_zext_shl _ _ j hj, getLsbD_zeroExtend',
    BitVec.getLsbD_append]
  have hcase : (j < 8) ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) := by omega
  rcases hcase with h | h | h | h
  · simp [h, hj, show ¬(8 ≤ j) by omega, show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega]
  · simp [h.1, show ¬(j < 8) by omega, show j - 8 < 8 by omega,
      show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega]
  · simp [h.1, show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega,
      show j - 16 < 8 by omega, show ¬(24 ≤ j) by omega, show j - 8 - 8 = j - 16 by omega,
      show 8 ≤ j by omega]
  · simp [h.1, show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega,
      show ¬(j - 16 < 8) by omega, show j - 24 < 8 by omega,
      show 8 ≤ j by omega, show 16 ≤ j by omega,
      show ¬(j - 8 - 8 < 8) by omega, show j - 8 - 8 - 8 = j - 24 by omega]

theorem pack_be64_eq_concat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((b0.zeroExtend 64 <<< 56) ||| (b1.zeroExtend 64 <<< 48) |||
     (b2.zeroExtend 64 <<< 40) ||| (b3.zeroExtend 64 <<< 32) |||
     (b4.zeroExtend 64 <<< 24) ||| (b5.zeroExtend 64 <<< 16) |||
     (b6.zeroExtend 64 <<< 8)  ||| b7.zeroExtend 64) =
    b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, getLsbD_zext_shl _ _ j hj, getLsbD_zeroExtend',
    BitVec.getLsbD_append]
  have hcase : (j < 8) ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) ∨
      (32 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 56) ∨ (56 ≤ j ∧ j < 64) := by omega
  rcases hcase with h | h | h | h | h | h | h | h
  · simp [h, hj, show ¬(8 ≤ j) by omega, show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega,
      show ¬(32 ≤ j) by omega, show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega]
  · simp [h.1, show ¬(j < 8) by omega, show j - 8 < 8 by omega,
      show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega, show ¬(32 ≤ j) by omega,
      show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega]
  · simp [h.1, show 8 ≤ j by omega, show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega,
      show j - 16 < 8 by omega, show ¬(24 ≤ j) by omega, show ¬(32 ≤ j) by omega,
      show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega,
      show j - 8 - 8 = j - 16 by omega]
  · simp [h.1, show 8 ≤ j by omega, show 16 ≤ j by omega, show ¬(j < 8) by omega,
      show ¬(j - 8 < 8) by omega, show ¬(j - 16 < 8) by omega, show j - 24 < 8 by omega,
      show ¬(32 ≤ j) by omega, show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega,
      show ¬(j - 8 - 8 < 8) by omega, show j - 8 - 8 - 8 = j - 24 by omega]
  · simp [h.1, show 8 ≤ j by omega, show 16 ≤ j by omega, show 24 ≤ j by omega,
      show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega, show ¬(j - 16 < 8) by omega,
      show ¬(j - 24 < 8) by omega, show j - 32 < 8 by omega, show ¬(40 ≤ j) by omega,
      show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega,
      show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
      show j - 8 - 8 - 8 - 8 = j - 32 by omega]
  · simp [h.1, show 8 ≤ j by omega, show 16 ≤ j by omega, show 24 ≤ j by omega, show 32 ≤ j by omega,
      show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega, show ¬(j - 16 < 8) by omega,
      show ¬(j - 24 < 8) by omega, show ¬(j - 32 < 8) by omega, show j - 40 < 8 by omega,
      show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega,
      show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
      show ¬(j - 8 - 8 - 8 - 8 < 8) by omega, show j - 8 - 8 - 8 - 8 - 8 = j - 40 by omega]
  · simp [h.1, show 8 ≤ j by omega, show 16 ≤ j by omega, show 24 ≤ j by omega, show 32 ≤ j by omega,
      show 40 ≤ j by omega, show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega,
      show ¬(j - 16 < 8) by omega, show ¬(j - 24 < 8) by omega, show ¬(j - 32 < 8) by omega,
      show ¬(j - 40 < 8) by omega, show j - 48 < 8 by omega, show ¬(56 ≤ j) by omega,
      show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
      show ¬(j - 8 - 8 - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show j - 8 - 8 - 8 - 8 - 8 - 8 = j - 48 by omega]
  · simp [h.1, show 8 ≤ j by omega, show 16 ≤ j by omega, show 24 ≤ j by omega, show 32 ≤ j by omega,
      show 40 ≤ j by omega, show 48 ≤ j by omega, show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega,
      show ¬(j - 16 < 8) by omega, show ¬(j - 24 < 8) by omega, show ¬(j - 32 < 8) by omega,
      show ¬(j - 40 < 8) by omega, show ¬(j - 48 < 8) by omega, show j - 56 < 8 by omega,
      show ¬(j - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 < 8) by omega,
      show ¬(j - 8 - 8 - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(j - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show j - 8 - 8 - 8 - 8 - 8 - 8 - 8 = j - 56 by omega]

theorem steps_loadBE32 {mod ptrLoc ptr stk locs mem b0 b1 b2 b3}
    (hptr32 : ptr < 2 ^ 32)
    (hloc : locs[ptrLoc]? = some (.i32 (BitVec.ofNat 32 ptr)))
    (hb0 : memLoad8 mem ptr = .ok b0)
    (hb1 : memLoad8 mem (ptr + 1) = .ok b1)
    (hb2 : memLoad8 mem (ptr + 2) = .ok b2)
    (hb3 : memLoad8 mem (ptr + 3) = .ok b3) :
    Steps mod { stack := stk, locals := locs, mem := mem } (loadBE32 ptrLoc)
      .normal { stack := .i32 (b0 ++ b1 ++ b2 ++ b3) :: stk, locals := locs, mem := mem }
      [.load ptr 1, .load (ptr + 1) 1, .load (ptr + 2) 1, .load (ptr + 3) 1] := by
  have hp : (BitVec.ofNat 32 ptr).toNat = ptr := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptr32]
  rw [← pack_be32_eq_concat]
  unfold loadBE32
  have hl0 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 0) = .ok b0 := by simpa [hp] using hb0
  have hl1 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 1) = .ok b1 := by simpa [hp] using hb1
  have hl2 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 2) = .ok b2 := by simpa [hp] using hb2
  have hl3 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 3) = .ok b3 := by simpa [hp] using hb3
  have htr : [WasmLeak.load ptr 1, .load (ptr + 1) 1, .load (ptr + 2) 1, .load (ptr + 3) 1] =
      [.load ((BitVec.ofNat 32 ptr).toNat + 0) 1, .load ((BitVec.ofNat 32 ptr).toNat + 1) 1,
       .load ((BitVec.ofNat 32 ptr).toNat + 2) 1, .load ((BitVec.ofNat 32 ptr).toNat + 3) 1] := by
    simp [hp]
  rw [htr]
  apply step_localGet hloc
  apply step_i32Load8U hl0
  apply step_u32
  apply step_i32Shl
  apply step_localGet hloc
  apply step_i32Load8U hl1
  apply step_u32
  apply step_i32Shl
  apply step_i32Or
  apply step_localGet hloc
  apply step_i32Load8U hl2
  apply step_u32
  apply step_i32Shl
  apply step_i32Or
  apply step_localGet hloc
  apply step_i32Load8U hl3
  apply step_i32Or
  exact steps_nil _ _

theorem steps_loadBE64 {mod ptrLoc ptr stk locs mem b0 b1 b2 b3 b4 b5 b6 b7}
    (hptr32 : ptr < 2 ^ 32)
    (hloc : locs[ptrLoc]? = some (.i32 (BitVec.ofNat 32 ptr)))
    (hb0 : memLoad8 mem ptr = .ok b0)
    (hb1 : memLoad8 mem (ptr + 1) = .ok b1)
    (hb2 : memLoad8 mem (ptr + 2) = .ok b2)
    (hb3 : memLoad8 mem (ptr + 3) = .ok b3)
    (hb4 : memLoad8 mem (ptr + 4) = .ok b4)
    (hb5 : memLoad8 mem (ptr + 5) = .ok b5)
    (hb6 : memLoad8 mem (ptr + 6) = .ok b6)
    (hb7 : memLoad8 mem (ptr + 7) = .ok b7) :
    Steps mod { stack := stk, locals := locs, mem := mem } (loadBE64 ptrLoc)
      .normal { stack := .i64 (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7) :: stk, locals := locs, mem := mem }
      [.load ptr 1, .load (ptr + 1) 1, .load (ptr + 2) 1, .load (ptr + 3) 1,
       .load (ptr + 4) 1, .load (ptr + 5) 1, .load (ptr + 6) 1, .load (ptr + 7) 1] := by
  have hp : (BitVec.ofNat 32 ptr).toNat = ptr := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptr32]
  have hzx : ∀ b : BitVec 8, (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by
    intro b; apply BitVec.eq_of_getLsbD_eq; intro j hj
    by_cases h8 : j < 8
    · simp
    · simp [getLsbD_ge' b j (by omega)]
  have hl0 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 0) = .ok b0 := by simpa [hp] using hb0
  have hl1 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 1) = .ok b1 := by simpa [hp] using hb1
  have hl2 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 2) = .ok b2 := by simpa [hp] using hb2
  have hl3 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 3) = .ok b3 := by simpa [hp] using hb3
  have hl4 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 4) = .ok b4 := by simpa [hp] using hb4
  have hl5 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 5) = .ok b5 := by simpa [hp] using hb5
  have hl6 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 6) = .ok b6 := by simpa [hp] using hb6
  have hl7 : memLoad8 mem ((BitVec.ofNat 32 ptr).toNat + 7) = .ok b7 := by simpa [hp] using hb7
  rw [← pack_be64_eq_concat]
  unfold loadBE64
  have htr : [WasmLeak.load ptr 1, .load (ptr + 1) 1, .load (ptr + 2) 1, .load (ptr + 3) 1,
      .load (ptr + 4) 1, .load (ptr + 5) 1, .load (ptr + 6) 1, .load (ptr + 7) 1] =
      [.load ((BitVec.ofNat 32 ptr).toNat + 0) 1, .load ((BitVec.ofNat 32 ptr).toNat + 1) 1,
       .load ((BitVec.ofNat 32 ptr).toNat + 2) 1, .load ((BitVec.ofNat 32 ptr).toNat + 3) 1,
       .load ((BitVec.ofNat 32 ptr).toNat + 4) 1, .load ((BitVec.ofNat 32 ptr).toNat + 5) 1,
       .load ((BitVec.ofNat 32 ptr).toNat + 6) 1, .load ((BitVec.ofNat 32 ptr).toNat + 7) 1] := by
    simp [hp]
  rw [htr]
  apply step_localGet hloc; apply step_i32Load8U hl0; apply step_i64ExtendI32U; rw [hzx]
  apply step_u64; apply step_i64Shl
  apply step_localGet hloc; apply step_i32Load8U hl1; apply step_i64ExtendI32U; rw [hzx]
  apply step_u64; apply step_i64Shl; apply step_i64Or
  apply step_localGet hloc; apply step_i32Load8U hl2; apply step_i64ExtendI32U; rw [hzx]
  apply step_u64; apply step_i64Shl; apply step_i64Or
  apply step_localGet hloc; apply step_i32Load8U hl3; apply step_i64ExtendI32U; rw [hzx]
  apply step_u64; apply step_i64Shl; apply step_i64Or
  apply step_localGet hloc; apply step_i32Load8U hl4; apply step_i64ExtendI32U; rw [hzx]
  apply step_u64; apply step_i64Shl; apply step_i64Or
  apply step_localGet hloc; apply step_i32Load8U hl5; apply step_i64ExtendI32U; rw [hzx]
  apply step_u64; apply step_i64Shl; apply step_i64Or
  apply step_localGet hloc; apply step_i32Load8U hl6; apply step_i64ExtendI32U; rw [hzx]
  apply step_u64; apply step_i64Shl; apply step_i64Or
  apply step_localGet hloc; apply step_i32Load8U hl7; apply step_i64ExtendI32U; rw [hzx]
  apply step_i64Or
  exact steps_nil _ _

theorem toByte4_eq (w : BitVec 32) :
    Spec.toByte w.toNat 4 =
      [(w >>> 24).truncate 8, (w >>> 16).truncate 8, (w >>> 8).truncate 8, w.truncate 8] := by
  simp only [Spec.toByte, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight])

theorem toByte8_eq (w : BitVec 64) :
    Spec.toByte w.toNat 8 =
      [(w >>> 56).truncate 8, (w >>> 48).truncate 8, (w >>> 40).truncate 8, (w >>> 32).truncate 8,
       (w >>> 24).truncate 8, (w >>> 16).truncate 8, (w >>> 8).truncate 8, w.truncate 8] := by
  simp only [Spec.toByte, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight])

theorem steps_storeBE32 {mod ptrLoc valLoc ptr stk locs mem w}
    (hptr32 : ptr < 2 ^ 32)
    (hbound : ptr + 4 ≤ mem.size)
    (hpl : locs[ptrLoc]? = some (.i32 (BitVec.ofNat 32 ptr)))
    (hvl : locs[valLoc]? = some (.i32 w)) :
    ∃ mem', Steps mod { stack := stk, locals := locs, mem := mem } (storeBE32 ptrLoc valLoc)
      .normal { stack := stk, locals := locs, mem := mem' }
      [.store ptr 1, .store (ptr + 1) 1, .store (ptr + 2) 1, .store (ptr + 3) 1] ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' ptr (ptr + 4) ∧
      readBytes mem' ptr 4 = Spec.toByte w.toNat 4 := by
  have hp : (BitVec.ofNat 32 ptr).toNat = ptr := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptr32]
  obtain ⟨m1, hs1, sz1, f1, l1⟩ := memStore8_ok (m := mem) (addr := ptr) (b := (w >>> 24).truncate 8) (by omega)
  obtain ⟨m2, hs2, sz2, f2, l2⟩ := memStore8_ok (m := m1) (addr := ptr + 1) (b := (w >>> 16).truncate 8) (by omega)
  obtain ⟨m3, hs3, sz3, f3, l3⟩ := memStore8_ok (m := m2) (addr := ptr + 2) (b := (w >>> 8).truncate 8) (by omega)
  obtain ⟨m4, hs4, sz4, f4, l4⟩ := memStore8_ok (m := m3) (addr := ptr + 3) (b := w.truncate 8) (by omega)
  have hf : MemEqOutside mem m4 ptr (ptr + 4) :=
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f1) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f2) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f3)
      (memEqOutside_mono (by omega) (by omega) f4)
  refine ⟨m4, ?_, by omega, hf, ?_⟩
  · unfold storeBE32
    have htr : [WasmLeak.store ptr 1, .store (ptr + 1) 1, .store (ptr + 2) 1, .store (ptr + 3) 1] =
        [.store ((BitVec.ofNat 32 ptr).toNat + 0) 1, .store ((BitVec.ofNat 32 ptr).toNat + 1) 1,
         .store ((BitVec.ofNat 32 ptr).toNat + 2) 1, .store ((BitVec.ofNat 32 ptr).toNat + 3) 1] := by
      simp [hp]
    rw [htr]
    apply step_localGet hpl; apply step_localGet hvl; apply step_u32; apply step_i32ShrU
    apply step_i32Store8 (by simpa [hp] using hs1)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u32; apply step_i32ShrU
    apply step_i32Store8 (by simpa [hp] using hs2)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u32; apply step_i32ShrU
    apply step_i32Store8 (by simpa [hp] using hs3)
    apply step_localGet hpl; apply step_localGet hvl
    apply step_i32Store8 (by simpa [hp] using hs4)
    exact steps_nil _ _
  · rw [toByte4_eq]
    have e0 : memLoad8 m4 (ptr + 0) = .ok ((w >>> 24).truncate 8) := by
      rw [Nat.add_zero, memLoad8_frame f4 (Or.inl (by omega)),
          memLoad8_frame f3 (Or.inl (by omega)), memLoad8_frame f2 (Or.inl (by omega))]; exact l1
    have e1 : memLoad8 m4 (ptr + 1) = .ok ((w >>> 16).truncate 8) := by
      rw [memLoad8_frame f4 (Or.inl (by omega)), memLoad8_frame f3 (Or.inl (by omega))]; exact l2
    have e2 : memLoad8 m4 (ptr + 2) = .ok ((w >>> 8).truncate 8) := by
      rw [memLoad8_frame f4 (Or.inl (by omega))]; exact l3
    have e3 : memLoad8 m4 (ptr + 3) = .ok (w.truncate 8) := l4
    have hrb := readBytes_eq_of_memLoad8 (m := m4) (src := ptr)
      (bs := [(w >>> 24).truncate 8, (w >>> 16).truncate 8, (w >>> 8).truncate 8, w.truncate 8])
      (by intro i hi; match i with | 0 => exact e0 | 1 => exact e1 | 2 => exact e2 | 3 => exact e3)
    simpa using hrb

theorem steps_storeBE64 {mod ptrLoc valLoc ptr stk locs mem w}
    (hptr32 : ptr < 2 ^ 32)
    (hbound : ptr + 8 ≤ mem.size)
    (hpl : locs[ptrLoc]? = some (.i32 (BitVec.ofNat 32 ptr)))
    (hvl : locs[valLoc]? = some (.i64 w)) :
    ∃ mem', Steps mod { stack := stk, locals := locs, mem := mem } (storeBE64 ptrLoc valLoc)
      .normal { stack := stk, locals := locs, mem := mem' }
      [.store ptr 1, .store (ptr + 1) 1, .store (ptr + 2) 1, .store (ptr + 3) 1,
       .store (ptr + 4) 1, .store (ptr + 5) 1, .store (ptr + 6) 1, .store (ptr + 7) 1] ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' ptr (ptr + 8) ∧
      readBytes mem' ptr 8 = Spec.toByte w.toNat 8 := by
  have hp : (BitVec.ofNat 32 ptr).toNat = ptr := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptr32]
  have htr : ∀ x : BitVec 64, (x.truncate 32).truncate 8 = x.truncate 8 := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp
  obtain ⟨m1, hs1, sz1, f1, l1⟩ := memStore8_ok (m := mem) (addr := ptr) (b := (w >>> 56).truncate 8) (by omega)
  obtain ⟨m2, hs2, sz2, f2, l2⟩ := memStore8_ok (m := m1) (addr := ptr + 1) (b := (w >>> 48).truncate 8) (by omega)
  obtain ⟨m3, hs3, sz3, f3, l3⟩ := memStore8_ok (m := m2) (addr := ptr + 2) (b := (w >>> 40).truncate 8) (by omega)
  obtain ⟨m4, hs4, sz4, f4, l4⟩ := memStore8_ok (m := m3) (addr := ptr + 3) (b := (w >>> 32).truncate 8) (by omega)
  obtain ⟨m5, hs5, sz5, f5, l5⟩ := memStore8_ok (m := m4) (addr := ptr + 4) (b := (w >>> 24).truncate 8) (by omega)
  obtain ⟨m6, hs6, sz6, f6, l6⟩ := memStore8_ok (m := m5) (addr := ptr + 5) (b := (w >>> 16).truncate 8) (by omega)
  obtain ⟨m7, hs7, sz7, f7, l7⟩ := memStore8_ok (m := m6) (addr := ptr + 6) (b := (w >>> 8).truncate 8) (by omega)
  obtain ⟨m8, hs8, sz8, f8, l8⟩ := memStore8_ok (m := m7) (addr := ptr + 7) (b := w.truncate 8) (by omega)
  have hf : MemEqOutside mem m8 ptr (ptr + 8) :=
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f1) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f2) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f3) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f4) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f5) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f6) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) f7)
      (memEqOutside_mono (by omega) (by omega) f8)
  refine ⟨m8, ?_, by omega, hf, ?_⟩
  · unfold storeBE64
    have htrL : [WasmLeak.store ptr 1, .store (ptr + 1) 1, .store (ptr + 2) 1, .store (ptr + 3) 1,
        .store (ptr + 4) 1, .store (ptr + 5) 1, .store (ptr + 6) 1, .store (ptr + 7) 1] =
        [.store ((BitVec.ofNat 32 ptr).toNat + 0) 1, .store ((BitVec.ofNat 32 ptr).toNat + 1) 1,
         .store ((BitVec.ofNat 32 ptr).toNat + 2) 1, .store ((BitVec.ofNat 32 ptr).toNat + 3) 1,
         .store ((BitVec.ofNat 32 ptr).toNat + 4) 1, .store ((BitVec.ofNat 32 ptr).toNat + 5) 1,
         .store ((BitVec.ofNat 32 ptr).toNat + 6) 1, .store ((BitVec.ofNat 32 ptr).toNat + 7) 1] := by
      simp [hp]
    rw [htrL]
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp] using hs1)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp] using hs2)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp] using hs3)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp] using hs4)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp] using hs5)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp] using hs6)
    apply step_localGet hpl; apply step_localGet hvl; apply step_u64; apply step_i64ShrU; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp] using hs7)
    apply step_localGet hpl; apply step_localGet hvl; apply step_i32WrapI64
    apply step_i32Store8 (by rw [htr]; simpa [hp] using hs8)
    exact steps_nil _ _
  · rw [toByte8_eq]
    have e0 : memLoad8 m8 (ptr + 0) = .ok ((w >>> 56).truncate 8) := by
      rw [Nat.add_zero, memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega)),
          memLoad8_frame f6 (Or.inl (by omega)), memLoad8_frame f5 (Or.inl (by omega)),
          memLoad8_frame f4 (Or.inl (by omega)), memLoad8_frame f3 (Or.inl (by omega)),
          memLoad8_frame f2 (Or.inl (by omega))]; exact l1
    have e1 : memLoad8 m8 (ptr + 1) = .ok ((w >>> 48).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega)),
          memLoad8_frame f6 (Or.inl (by omega)), memLoad8_frame f5 (Or.inl (by omega)),
          memLoad8_frame f4 (Or.inl (by omega)), memLoad8_frame f3 (Or.inl (by omega))]; exact l2
    have e2 : memLoad8 m8 (ptr + 2) = .ok ((w >>> 40).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega)),
          memLoad8_frame f6 (Or.inl (by omega)), memLoad8_frame f5 (Or.inl (by omega)),
          memLoad8_frame f4 (Or.inl (by omega))]; exact l3
    have e3 : memLoad8 m8 (ptr + 3) = .ok ((w >>> 32).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega)),
          memLoad8_frame f6 (Or.inl (by omega)), memLoad8_frame f5 (Or.inl (by omega))]; exact l4
    have e4 : memLoad8 m8 (ptr + 4) = .ok ((w >>> 24).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega)),
          memLoad8_frame f6 (Or.inl (by omega))]; exact l5
    have e5 : memLoad8 m8 (ptr + 5) = .ok ((w >>> 16).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega)), memLoad8_frame f7 (Or.inl (by omega))]; exact l6
    have e6 : memLoad8 m8 (ptr + 6) = .ok ((w >>> 8).truncate 8) := by
      rw [memLoad8_frame f8 (Or.inl (by omega))]; exact l7
    have e7 : memLoad8 m8 (ptr + 7) = .ok (w.truncate 8) := l8
    have hrb := readBytes_eq_of_memLoad8 (m := m8) (src := ptr)
      (bs := [(w >>> 56).truncate 8, (w >>> 48).truncate 8, (w >>> 40).truncate 8, (w >>> 32).truncate 8,
              (w >>> 24).truncate 8, (w >>> 16).truncate 8, (w >>> 8).truncate 8, w.truncate 8])
      (by intro i hi; match i with
          | 0 => exact e0 | 1 => exact e1 | 2 => exact e2 | 3 => exact e3
          | 4 => exact e4 | 5 => exact e5 | 6 => exact e6 | 7 => exact e7)
    simpa using hrb

/-! ## 10. Module Prefix Extension, `memory.copy`, and `i64.sub` Rules -/

private theorem eval_mod_extend_all {m1 m2 : Module}
    (hExt : ∀ (idx : Nat) fn, m1.funcs[idx]? = some fn → m2.funcs[idx]? = some fn) :
    ∀ fuel,
      (∀ i st r, evalInstr m1 fuel i st = .ok r → evalInstr m2 fuel i st = .ok r) ∧
      (∀ b st r, evalLoop m1 fuel b st = .ok r → evalLoop m2 fuel b st = .ok r) ∧
      (∀ is st r, evalInstrs m1 fuel is st = .ok r → evalInstrs m2 fuel is st = .ok r) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i st r h; simp [evalInstr] at h
    · intro b st r h; simp [evalLoop] at h
    · intro is st r h; simp [evalInstrs] at h
  | succ f ih =>
    obtain ⟨ihI, ihL, ihIs⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro i st r h
      cases i with
      | block body =>
        simp only [evalInstr, bind, Except.bind] at h ⊢
        cases h1 : evalInstrs m1 f body st with
        | error e => rw [h1] at h; cases h
        | ok res => rw [h1] at h; rw [ihIs body st res h1]; exact h
      | loop body =>
        simp only [evalInstr] at h ⊢
        exact ihL body st r h
      | ifElse tb eb =>
        simp only [evalInstr, bind, Except.bind] at h ⊢
        cases hp : popI32 st.stack with
        | error e => rw [hp] at h; cases h
        | ok cv =>
          rw [hp] at h; dsimp only at h ⊢
          cases h1 : evalInstrs m1 f (if (cv.1 != 0#32) = true then tb else eb) { st with stack := cv.2 } with
          | error e => rw [h1] at h; cases h
          | ok res => rw [h1] at h; rw [ihIs _ _ res h1]; exact h
      | call fIdx =>
        simp only [evalInstr, bind, Except.bind] at h ⊢
        cases hf : m1.funcs[fIdx]? with
        | none => rw [hf] at h; cases h
        | some fn =>
          rw [hf] at h
          rw [hExt fIdx fn hf]
          dsimp only at h ⊢
          cases hp : popN fn.params.length st.stack with
          | error e => rw [hp] at h; cases h
          | ok ar =>
            rw [hp] at h; dsimp only at h ⊢
            split at h
            · cases h
            · rename_i hchk
              simp only [hchk]
              cases h1 : evalInstrs m1 f fn.body { stack := [], locals := (ar.1 ++ fn.locals.map defaultVal).toArray, mem := st.mem } with
              | error e => rw [h1] at h; cases h
              | ok res => rw [h1] at h; rw [ihIs _ _ res h1]; exact h
      | _ => exact h
    · intro b st r h
      simp only [evalLoop, bind, Except.bind] at h ⊢
      cases h1 : evalInstrs m1 f b st with
      | error e => rw [h1] at h; cases h
      | ok res =>
        rw [h1] at h; rw [ihIs b st res h1]
        rcases res with ⟨out, st1, tr1⟩
        cases out with
        | branch d =>
          cases d with
          | zero =>
            dsimp only at h ⊢
            cases h2 : evalLoop m1 f b st1 with
            | error e => rw [h2] at h; cases h
            | ok res2 => rw [h2] at h; rw [ihL b st1 res2 h2]; exact h
          | succ d => exact h
        | _ => exact h
    · intro is st r h
      cases is with
      | nil => exact h
      | cons i is =>
        simp only [evalInstrs, bind, Except.bind] at h ⊢
        cases h1 : evalInstr m1 f i st with
        | error e => rw [h1] at h; cases h
        | ok res =>
          rw [h1] at h; rw [ihI i st res h1]
          rcases res with ⟨out, st1, tr1⟩
          cases out with
          | normal =>
            dsimp only at h ⊢
            cases h2 : evalInstrs m1 f is st1 with
            | error e => rw [h2] at h; cases h
            | ok res2 => rw [h2] at h; rw [ihIs is st1 res2 h2]; exact h
          | _ => exact h

theorem evalInstrs_mod_extend {m1 m2 : Module}
    (hExt : ∀ (idx : Nat) fn, m1.funcs[idx]? = some fn → m2.funcs[idx]? = some fn)
    {fuel is st r} (h : evalInstrs m1 fuel is st = .ok r) :
    evalInstrs m2 fuel is st = .ok r :=
  (eval_mod_extend_all hExt fuel).2.2 is st r h

theorem steps_mod_extend {m1 m2 : Module}
    (hExt : ∀ (idx : Nat) fn, m1.funcs[idx]? = some fn → m2.funcs[idx]? = some fn)
    {st is out st' tr} (h : Steps m1 st is out st' tr) :
    Steps m2 st is out st' tr := by
  obtain ⟨fuel, hf⟩ := h
  exact ⟨fuel, evalInstrs_mod_extend hExt hf⟩

theorem evalExport_mod_extend {m1 m2 : Module}
    (hExt : ∀ (idx : Nat) fn, m1.funcs[idx]? = some fn → m2.funcs[idx]? = some fn)
    (hExp : ∀ name idx, lookupExport m1 name = some idx → lookupExport m2 name = some idx)
    {fuel name args mem r} (h : evalExport m1 fuel name args mem = .ok r) :
    evalExport m2 fuel name args mem = .ok r := by
  unfold evalExport at h ⊢
  cases hlu : lookupExport m1 name with
  | none => rw [hlu] at h; cases h
  | some fIdx =>
    rw [hlu] at h; rw [hExp name fIdx hlu]
    dsimp only at h ⊢
    cases hfn : m1.funcs[fIdx]? with
    | none => rw [hfn] at h; cases h
    | some fn =>
      rw [hfn] at h; rw [hExt fIdx fn hfn]
      dsimp only at h ⊢
      split at h
      · cases h
      · rename_i hchk
        simp only [hchk, bind, Except.bind] at h ⊢
        cases hi : evalInstrs m1 fuel fn.body { stack := [], locals := (args ++ fn.locals.map defaultVal).toArray, mem := mem } with
        | error e => rw [hi] at h; cases h
        | ok res =>
          rw [hi] at h; rw [evalInstrs_mod_extend hExt hi]; exact h

theorem memCopy_ok {m : Mem} {dst src len : Nat}
    (hsrc : src + len ≤ m.size) (hdst : dst + len ≤ m.size) :
    ∃ m', memCopy m dst src len = .ok m' ∧
      m'.size = m.size ∧
      MemEqOutside m m' dst (dst + len) ∧
      readBytes m' dst len = readBytes m src len := by
  let bs := readBytes m src len
  have hlen : bs.length = len := by simp [bs, readBytes]
  have hwp := writeBytes_props m dst bs (by omega)
  refine ⟨writeBytes m dst bs, ?_, hwp.1, ?_, ?_⟩
  · simp [memCopy, hsrc, hdst, bs]
  · simpa [hlen] using hwp.2.1
  · have hrb := readBytes_eq_of_memLoad8 hwp.2.2
    simpa [hlen] using hrb

theorem step_memoryCopy {mod dst src len stk locs mem mem' rest out st' tr}
    (hc : memCopy mem dst.toNat src.toNat len.toNat = .ok mem')
    (h : Steps mod { stack := stk, locals := locs, mem := mem' } rest out st' tr) :
    Steps mod { stack := .i32 len :: .i32 src :: .i32 dst :: stk, locals := locs, mem := mem }
      (.memoryCopy :: rest) out st' (.copy dst.toNat src.toNat len.toNat :: tr) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f + 2, ?_⟩
  simp [evalInstrs, evalInstr, popI32, hc, bind, Except.bind, evalInstrs_mono (Nat.le_succ f) hf]

theorem step_i64Sub {mod a b stk locs mem rest out st' tr}
    (h : Steps mod { stack := .i64 (a - b) :: stk, locals := locs, mem := mem } rest out st' tr) :
    Steps mod { stack := .i64 b :: .i64 a :: stk, locals := locs, mem := mem } (.i64Sub :: rest) out st' tr := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f + 2, ?_⟩
  simp [evalInstrs, evalInstr, popI64, bind, Except.bind, evalInstrs_mono (Nat.le_succ f) hf]


/-! ## 7. Keccak Little-Endian Byte <-> 64-bit Lane Lemmas -/

theorem memLoad8_of_memLoad64LE {m : Mem} {base k : Nat} {lane : BitVec 64}
    (hk : k < 8) (hl : memLoad64LE m base = .ok lane) :
    memLoad8 m (base + k) = .ok ((lane >>> (8 * k)).truncate 8) := by
  simp only [memLoad64LE] at hl
  split at hl
  · rename_i hsz
    have hlt : base + k < m.size := by omega
    simp only [memLoad8, hlt, ↓reduceDIte]
    have hv := Except.ok.inj hl
    subst hv
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hjk : 8 * k + j < 64 := by omega
    simp only [getLsbD_truncate', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      getLsbD_zext_shl _ _ (8 * k + j) hjk, hj, decide_true, Bool.true_and]
    simp only [hjk, decide_true, Bool.true_and]
    match k with
    | 0 => simp [hj, show ¬(8 ≤ j) by omega, show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega,
                 show ¬(32 ≤ j) by omega, show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega]
    | 1 => simp [hj, show 8 ≤ 8 + j by omega, show 8 + j - 8 = j by omega,
                 show ¬(16 ≤ 8 + j) by omega, show ¬(24 ≤ 8 + j) by omega, show ¬(32 ≤ 8 + j) by omega,
                 show ¬(40 ≤ 8 + j) by omega, show ¬(48 ≤ 8 + j) by omega, show ¬(56 ≤ 8 + j) by omega]
    | 2 => simp [hj, getLsbD_ge' (m[base]'(by omega)) (16 + j) (by omega), show 16 ≤ 16 + j by omega, show 16 + j - 16 = j by omega,
                 show ¬(16 + j - 8 < 8) by omega, show ¬(24 ≤ 16 + j) by omega, show ¬(32 ≤ 16 + j) by omega,
                 show ¬(40 ≤ 16 + j) by omega, show ¬(48 ≤ 16 + j) by omega, show ¬(56 ≤ 16 + j) by omega]
    | 3 => simp [hj, getLsbD_ge' (m[base]'(by omega)) (24 + j) (by omega), show 24 ≤ 24 + j by omega, show 24 + j - 24 = j by omega,
                 show ¬(24 + j - 8 < 8) by omega, show ¬(24 + j - 16 < 8) by omega, show ¬(32 ≤ 24 + j) by omega,
                 show ¬(40 ≤ 24 + j) by omega, show ¬(48 ≤ 24 + j) by omega, show ¬(56 ≤ 24 + j) by omega]
    | 4 => simp [hj, getLsbD_ge' (m[base]'(by omega)) (32 + j) (by omega), show 32 ≤ 32 + j by omega, show 32 + j - 32 = j by omega,
                 show ¬(32 + j - 8 < 8) by omega, show ¬(32 + j - 16 < 8) by omega, show ¬(32 + j - 24 < 8) by omega,
                 show ¬(40 ≤ 32 + j) by omega, show ¬(48 ≤ 32 + j) by omega, show ¬(56 ≤ 32 + j) by omega]
    | 5 => simp [hj, getLsbD_ge' (m[base]'(by omega)) (40 + j) (by omega), show 40 ≤ 40 + j by omega, show 40 + j - 40 = j by omega,
                 show ¬(40 + j - 8 < 8) by omega, show ¬(40 + j - 16 < 8) by omega, show ¬(40 + j - 24 < 8) by omega,
                 show ¬(40 + j - 32 < 8) by omega, show ¬(48 ≤ 40 + j) by omega, show ¬(56 ≤ 40 + j) by omega]
    | 6 => simp [hj, getLsbD_ge' (m[base]'(by omega)) (48 + j) (by omega), show 48 ≤ 48 + j by omega, show 48 + j - 48 = j by omega,
                 show ¬(48 + j - 8 < 8) by omega, show ¬(48 + j - 16 < 8) by omega, show ¬(48 + j - 24 < 8) by omega,
                 show ¬(48 + j - 32 < 8) by omega, show ¬(48 + j - 40 < 8) by omega, show ¬(56 ≤ 48 + j) by omega]
    | 7 => simp [hj, getLsbD_ge' (m[base]'(by omega)) (56 + j) (by omega), show 56 ≤ 56 + j by omega, show 56 + j - 56 = j by omega,
                 show ¬(56 + j - 8 < 8) by omega, show ¬(56 + j - 16 < 8) by omega, show ¬(56 + j - 24 < 8) by omega,
                 show ¬(56 + j - 32 < 8) by omega, show ¬(56 + j - 40 < 8) by omega, show ¬(56 + j - 48 < 8) by omega]
  · cases hl

theorem memLoad64LE_xor_byte {m m' : Mem} {base k : Nat} {lane : BitVec 64} {oldB b : BitVec 8}
    (hk : k < 8)
    (hl : memLoad64LE m base = .ok lane)
    (hget : memLoad8 m (base + k) = .ok oldB)
    (hset : memStore8 m (base + k) (oldB ^^^ b) = .ok m') :
    memLoad64LE m' base = .ok (lane ^^^ (b.zeroExtend 64 <<< (8 * k))) := by
  have hbyte := memLoad8_of_memLoad64LE hk hl
  rw [hget] at hbyte
  have hold : oldB = (lane >>> (8 * k)).truncate 8 := Except.ok.inj hbyte
  have hlt : base + k < m.size := by
    simp only [memStore8] at hset; split at hset
    · assumption
    · cases hset
  obtain ⟨m1, hs1, _, f1, l1⟩ := memStore8_ok (m := m) (addr := base + k) (b := oldB ^^^ b) hlt
  rw [hset] at hs1; cases hs1
  have hb_all : ∀ j < 8, memLoad8 m' (base + j) =
      .ok ((((lane ^^^ (b.zeroExtend 64 <<< (8 * k))) >>> (8 * j)).truncate 8)) := by
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [l1, hold]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      have hjr : 8 * j + r < 64 := by omega
      simp [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        getLsbD_zext_shl _ _ (8 * j + r) hjr, hr,
        show 8 * j ≤ 8 * j + r by omega, show 8 * j + r - 8 * j = r by omega]
    · rw [memLoad8_frame (addr := base + j) f1 (by omega), memLoad8_of_memLoad64LE hj hl]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      have hjr : 8 * j + r < 64 := by omega
      simp only [getLsbD_truncate', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
        getLsbD_zext_shl _ _ (8 * j + r) hjr, hr, decide_true, Bool.true_and]
      by_cases hle : 8 * k ≤ 8 * j + r
      · have hgt : ¬(8 * j + r - 8 * k < 8) := by omega
        simp [hle, hgt]
      · simp [hle]
  apply memLoad64LE_of_bytes
  · simpa using hb_all 0 (by omega)
  · simpa using hb_all 1 (by omega)
  · simpa using hb_all 2 (by omega)
  · simpa using hb_all 3 (by omega)
  · simpa using hb_all 4 (by omega)
  · simpa using hb_all 5 (by omega)
  · simpa using hb_all 6 (by omega)
  · simpa using hb_all 7 (by omega)

end Wasm.Rules
