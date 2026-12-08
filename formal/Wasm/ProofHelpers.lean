import Wasm.Syntax
import Wasm.Eval
import Wasm.PrimitivesModule
import Wasm.Rules

/-!
# Shared Wasm Proof Helpers (`Wasm.ProofHelpers`)

Provides:
- `wasmForTrace` and `steps_wasmFor_explicit`: a closed-form constant-time loop rule
  whose trace `wasmForTrace n trIter` is syntactically independent of memory and secret values
  while allowing `Inv` to reference caller memory, framing predicates, and specs freely.
- Additional single-instruction step lemmas (`i32DivU`, `i32RemU`, `i32Ne`, `i32GtU`)
  and Nat-indexed load/store/fill wrappers.
- BitVec 32 Nat-arithmetic normalization and common address-computation combinators.
- `MemEqOutside` / `MemEqOutside2` widening and framing lemmas.
-/

namespace Wasm.ProofHelpers

open Wasm
open Wasm.PrimitivesModule
open Wasm.Rules

@[simp] theorem getElem?_set!_eq {α : Type} {a : Array α} {i : Nat} {v : α} (hi : i < a.size) :
    (a.set! i v)[i]? = some v := by
  rw [Array.set!_eq_setIfInBounds]; simp [hi]

theorem getElem?_set!_ne {α : Type} {a : Array α} {i j : Nat} {v : α} (hne : i ≠ j) :
    (a.set! i v)[j]? = a[j]? := by
  rw [Array.set!_eq_setIfInBounds]; exact Array.getElem?_setIfInBounds_ne hne

/-! ## 1. BitVec 32 arithmetic helpers -/

theorem bv32_toNat_lt {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bv32_add (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem bv32_sub {a b : Nat} (ha : a < 2 ^ 32) (hb : b ≤ a) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv32_toNat_lt ha, bv32_toNat_lt (by omega), bv32_toNat_lt (by omega)]
  have h1 : 2 ^ 32 - b + a = 2 ^ 32 + (a - b) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem bv32_mul (a b : Nat) :
    BitVec.ofNat 32 a * BitVec.ofNat 32 b = BitVec.ofNat 32 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]

theorem bv32_div {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a / BitVec.ofNat 32 b = BitVec.ofNat 32 (a / b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv32_toNat_lt ha, bv32_toNat_lt hb,
      bv32_toNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)]

theorem bv32_rem {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hb0 : 0 < b) :
    BitVec.ofNat 32 a % BitVec.ofNat 32 b = BitVec.ofNat 32 (a % b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv32_toNat_lt ha, bv32_toNat_lt hb,
      bv32_toNat_lt (Nat.lt_trans (Nat.mod_lt a hb0) hb)]

theorem bv32_ne_zero {n : Nat} (h0 : 0 < n) (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n == 0#32) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  rw [bv32_toNat_lt h] at this
  simp at this
  omega

/-! ## 2. Additional single-instruction step lemmas -/

theorem step_i32DivU {mod a b stk locs mem is out st' tr}
    (hb : (b == 0#32) = false)
    (h : Steps mod { stack := .i32 (a / b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32DivU :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind, hb]⟩ h

theorem step_i32RemU {mod a b stk locs mem is out st' tr}
    (hb : (b == 0#32) = false)
    (h : Steps mod { stack := .i32 (a % b) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32RemU :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind, hb]⟩ h

theorem step_i32Ne {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (if a != b then 1#32 else 0#32) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32Ne :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

theorem step_i32GtU {mod a b stk locs mem is out st' tr}
    (h : Steps mod { stack := .i32 (if a.toNat > b.toNat then 1#32 else 0#32) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 b :: .i32 a :: stk, locals := locs, mem := mem } (.i32GtU :: is) out st' tr :=
  steps_cons0 ⟨1, by simp [evalInstr, popI32, bind, Except.bind]⟩ h

/-! ## 3. Nat-address load / store / fill wrappers -/

theorem step_i32Load_off {mod a off stk locs mem v is out st' tr}
    (ha : a < 2 ^ 32)
    (hload : memLoad32LE mem (a + off) = .ok v)
    (h : Steps mod { stack := .i32 v :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 (BitVec.ofNat 32 a) :: stk, locals := locs, mem := mem }
      (.i32Load off :: is) out st' (.load (a + off) 4 :: tr) := by
  have hload' : memLoad32LE mem ((BitVec.ofNat 32 a).toNat + off) = .ok v := by
    rw [bv32_toNat_lt ha]; exact hload
  simpa [bv32_toNat_lt ha] using step_i32Load hload' h

theorem step_i32Load0 {mod a stk locs mem v is out st' tr}
    (ha : a < 2 ^ 32)
    (hload : memLoad32LE mem a = .ok v)
    (h : Steps mod { stack := .i32 v :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 (BitVec.ofNat 32 a) :: stk, locals := locs, mem := mem }
      (.i32Load 0 :: is) out st' (.load a 4 :: tr) := by
  simpa using step_i32Load_off ha (off := 0) (by simpa using hload) h

theorem step_i32Store_off {mod a v off stk locs mem mem1 is out st' tr}
    (ha : a < 2 ^ 32)
    (hstore : memStore32LE mem (a + off) v = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i32 v :: .i32 (BitVec.ofNat 32 a) :: stk, locals := locs, mem := mem }
      (.i32Store off :: is) out st' (.store (a + off) 4 :: tr) := by
  have hstore' : memStore32LE mem ((BitVec.ofNat 32 a).toNat + off) v = .ok mem1 := by
    rw [bv32_toNat_lt ha]; exact hstore
  simpa [bv32_toNat_lt ha] using step_i32Store hstore' h

theorem step_i32Store0 {mod a v stk locs mem mem1 is out st' tr}
    (ha : a < 2 ^ 32)
    (hstore : memStore32LE mem a v = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i32 v :: .i32 (BitVec.ofNat 32 a) :: stk, locals := locs, mem := mem }
      (.i32Store 0 :: is) out st' (.store a 4 :: tr) := by
  simpa using step_i32Store_off ha (off := 0) (by simpa using hstore) h

theorem step_i64Load_off {mod a off stk locs mem v is out st' tr}
    (ha : a < 2 ^ 32)
    (hload : memLoad64LE mem (a + off) = .ok v)
    (h : Steps mod { stack := .i64 v :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 (BitVec.ofNat 32 a) :: stk, locals := locs, mem := mem }
      (.i64Load off :: is) out st' (.load (a + off) 8 :: tr) := by
  have hload' : memLoad64LE mem ((BitVec.ofNat 32 a).toNat + off) = .ok v := by
    rw [bv32_toNat_lt ha]; exact hload
  simpa [bv32_toNat_lt ha] using step_i64Load hload' h

theorem step_i64Load0 {mod a stk locs mem v is out st' tr}
    (ha : a < 2 ^ 32)
    (hload : memLoad64LE mem a = .ok v)
    (h : Steps mod { stack := .i64 v :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 (BitVec.ofNat 32 a) :: stk, locals := locs, mem := mem }
      (.i64Load 0 :: is) out st' (.load a 8 :: tr) := by
  simpa using step_i64Load_off ha (off := 0) (by simpa using hload) h

theorem step_i64Store_off {mod a v off stk locs mem mem1 is out st' tr}
    (ha : a < 2 ^ 32)
    (hstore : memStore64LE mem (a + off) v = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i64 v :: .i32 (BitVec.ofNat 32 a) :: stk, locals := locs, mem := mem }
      (.i64Store off :: is) out st' (.store (a + off) 8 :: tr) := by
  have hstore' : memStore64LE mem ((BitVec.ofNat 32 a).toNat + off) v = .ok mem1 := by
    rw [bv32_toNat_lt ha]; exact hstore
  simpa [bv32_toNat_lt ha] using step_i64Store hstore' h

theorem step_i64Store0 {mod a v stk locs mem mem1 is out st' tr}
    (ha : a < 2 ^ 32)
    (hstore : memStore64LE mem a v = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i64 v :: .i32 (BitVec.ofNat 32 a) :: stk, locals := locs, mem := mem }
      (.i64Store 0 :: is) out st' (.store a 8 :: tr) := by
  simpa using step_i64Store_off ha (off := 0) (by simpa using hstore) h

theorem step_i32Load8U0 {mod a stk locs mem b is out st' tr}
    (ha : a < 2 ^ 32)
    (hload : memLoad8 mem a = .ok b)
    (h : Steps mod { stack := .i32 (b.zeroExtend 32) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := .i32 (BitVec.ofNat 32 a) :: stk, locals := locs, mem := mem }
      (.i32Load8U 0 :: is) out st' (.load a 1 :: tr) := by
  have hload' : memLoad8 mem ((BitVec.ofNat 32 a).toNat + 0) = .ok b := by
    rw [bv32_toNat_lt ha, Nat.add_zero]; exact hload
  simpa [bv32_toNat_lt ha] using step_i32Load8U hload' h

theorem step_i32Store80 {mod a v stk locs mem mem1 is out st' tr}
    (ha : a < 2 ^ 32)
    (hstore : memStore8 mem a (v.truncate 8) = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i32 v :: .i32 (BitVec.ofNat 32 a) :: stk, locals := locs, mem := mem }
      (.i32Store8 0 :: is) out st' (.store a 1 :: tr) := by
  have hstore' : memStore8 mem ((BitVec.ofNat 32 a).toNat + 0) (v.truncate 8) = .ok mem1 := by
    rw [bv32_toNat_lt ha, Nat.add_zero]; exact hstore
  simpa [bv32_toNat_lt ha] using step_i32Store8 hstore' h

theorem step_memFillNat {mod dst v len stk locs mem mem1 is out st' tr}
    (hdst : dst < 2 ^ 32) (hlen : len < 2 ^ 32)
    (hfill : memFill mem dst (BitVec.ofNat 8 v) len = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i32 (BitVec.ofNat 32 len) :: .i32 (BitVec.ofNat 32 v) :: .i32 (BitVec.ofNat 32 dst) :: stk,
                locals := locs, mem := mem }
      (.memoryFill :: is) out st' (.fill dst len :: tr) := by
  have htrunc : (BitVec.ofNat 32 v).truncate 8 = BitVec.ofNat 8 v := by
    apply BitVec.eq_of_toNat_eq; simp
  have hfill' : memFill mem (BitVec.ofNat 32 dst).toNat ((BitVec.ofNat 32 v).truncate 8)
      (BitVec.ofNat 32 len).toNat = .ok mem1 := by
    rw [bv32_toNat_lt hdst, bv32_toNat_lt hlen, htrunc]; exact hfill
  simpa [bv32_toNat_lt hdst, bv32_toNat_lt hlen] using step_memFill hfill' h

/-! ## 4. Explicit closed-form constant-time `wasmFor` loop rule -/

def wasmForTraceFrom (n : Nat) (trIter : Nat → List WasmLeak) : Nat → List WasmLeak
  | 0 => [.br true]
  | rem + 1 => [.br false] ++ trIter (n - (rem + 1)) ++ wasmForTraceFrom n trIter rem

def wasmForTrace (n : Nat) (trIter : Nat → List WasmLeak) : List WasmLeak :=
  wasmForTraceFrom n trIter n

private theorem evalLoop_wasmFor_explicit {mod idx bound body n nLocals stk}
    (hn : n < 2 ^ 32)
    (hidx : idx < nLocals)
    (trIter : Nat → List WasmLeak)
    (Inv : Nat → Array Val → Mem → Prop)
    (hbound : ∀ k ≤ n, ∀ locs mem, Inv k locs mem → locs.size = nLocals →
      Steps mod { stack := .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem } bound
        .normal { stack := .i32 (BitVec.ofNat 32 n) :: .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem } [])
    (hstep : ∀ k < n, ∀ locs mem,
      Inv k locs mem → locs.size = nLocals → locs[idx]? = some (.i32 (BitVec.ofNat 32 k)) →
      ∃ locs' mem',
        Steps mod { stack := stk, locals := locs, mem := mem } body .normal
          { stack := stk, locals := locs', mem := mem' } (trIter k) ∧
        locs'.size = nLocals ∧
        locs'[idx]? = some (.i32 (BitVec.ofNat 32 k)) ∧
        Inv (k + 1) (locs'.set! idx (.i32 (BitVec.ofNat 32 (k + 1)))) mem') :
    ∀ rem ≤ n, ∀ locs mem,
      Inv (n - rem) locs mem →
      locs.size = nLocals →
      locs[idx]? = some (.i32 (BitVec.ofNat 32 (n - rem))) →
      ∃ locs' mem',
        (∃ fuel, evalLoop mod fuel
          ([.localGet idx] ++ bound ++ [.i32GeU, .brIf 1] ++ body ++
           [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0])
          { stack := stk, locals := locs, mem := mem }
          = .ok (.branch 0, { stack := stk, locals := locs', mem := mem' }, wasmForTraceFrom n trIter rem)) ∧
        locs'.size = nLocals ∧
        locs'[idx]? = some (.i32 (BitVec.ofNat 32 n)) ∧
        Inv n locs' mem' := by
  intro rem
  induction rem with
  | zero =>
    intro _ locs mem hinv hsize hloc
    simp only [Nat.sub_zero] at hinv hloc
    have h1 : Steps mod { stack := stk, locals := locs, mem := mem } [.localGet idx]
        .normal { stack := .i32 (BitVec.ofNat 32 n) :: stk, locals := locs, mem := mem } [] :=
      step_localGet hloc (steps_nil _ _)
    have h2 := hbound n (Nat.le_refl n) locs mem hinv hsize
    have h3 : Steps mod { stack := .i32 (BitVec.ofNat 32 n) :: .i32 (BitVec.ofNat 32 n) :: stk, locals := locs, mem := mem }
        [.i32GeU, .brIf 1] (.branch 1) { stack := stk, locals := locs, mem := mem } [.br true] := by
      apply step_i32GeU
      simp only [ge_iff_le, Nat.le_refl, ↓reduceIte]
      exact step_brIf_true (by decide)
    have hprefix : Steps mod { stack := stk, locals := locs, mem := mem }
        ([.localGet idx] ++ bound ++ [.i32GeU, .brIf 1]) (.branch 1)
        { stack := stk, locals := locs, mem := mem } [.br true] := by
      simpa [List.append_assoc] using steps_append0 (steps_append0 h1 h2) h3
    have hall : Steps mod { stack := stk, locals := locs, mem := mem }
        ([.localGet idx] ++ bound ++ [.i32GeU, .brIf 1] ++ body ++
         [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0])
        (.branch 1) { stack := stk, locals := locs, mem := mem } [.br true] := by
      simpa [List.append_assoc] using steps_append_abort (by decide) hprefix
        (is2 := body ++ [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0])
    rcases hall with ⟨f, hf⟩
    refine ⟨locs, mem, ⟨f + 1, ?_⟩, hsize, hloc, hinv⟩
    unfold evalLoop wasmForTraceFrom
    simp only [bind, Except.bind]
    rw [hf]
  | succ rem ih =>
    intro hle locs mem hinv hsize hloc
    let k := n - (rem + 1)
    have hk_lt : k < n := by omega
    have hk1 : k + 1 = n - rem := by omega
    have h1 : Steps mod { stack := stk, locals := locs, mem := mem } [.localGet idx]
        .normal { stack := .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem } [] :=
      step_localGet hloc (steps_nil _ _)
    have h2 := hbound k (by omega) locs mem hinv hsize
    have hnotge : ¬ ((BitVec.ofNat 32 k).toNat ≥ (BitVec.ofNat 32 n).toNat) := by
      rw [bv32_toNat_lt (by omega), bv32_toNat_lt hn]; omega
    have h3 : Steps mod { stack := .i32 (BitVec.ofNat 32 n) :: .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem }
        [.i32GeU, .brIf 1] .normal { stack := stk, locals := locs, mem := mem } [.br false] := by
      apply step_i32GeU
      simp only [hnotge, ↓reduceIte]
      exact step_brIf_false (steps_nil _ _)
    obtain ⟨locs1, mem1, hbody, hsize1, hloc1, hinv1⟩ := hstep k hk_lt locs mem hinv hsize hloc
    have hidx1 : idx < locs1.size := by omega
    let locs2 := locs1.set! idx (.i32 (BitVec.ofNat 32 (k + 1)))
    have h4 : Steps mod { stack := stk, locals := locs1, mem := mem1 }
        [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0]
        (.branch 0) { stack := stk, locals := locs2, mem := mem1 } [] := by
      apply step_localGet hloc1
      apply step_u32
      apply step_i32Add
      rw [bv32_add]
      exact step_localSet hidx1 step_br
    have hiter : Steps mod { stack := stk, locals := locs, mem := mem }
        ([.localGet idx] ++ bound ++ [.i32GeU, .brIf 1] ++ body ++
         [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0])
        (.branch 0) { stack := stk, locals := locs2, mem := mem1 } ([.br false] ++ trIter k) := by
      have ha := steps_append (steps_append0 (steps_append0 h1 h2) h3) hbody
      have hb := steps_append_right0 ha h4
      simpa [List.append_assoc] using hb
    have hsize2 : locs2.size = nLocals := by simp [locs2, hsize1]
    have hloc2 : locs2[idx]? = some (.i32 (BitVec.ofNat 32 (n - rem))) := by
      rw [← hk1]; simp [locs2, hidx1]
    have hinv2 : Inv (n - rem) locs2 mem1 := by simpa [locs2, hk1] using hinv1
    obtain ⟨locs', mem', ⟨f2, hf2⟩, hsize', hloc', hinv'⟩ := ih (by omega) locs2 mem1 hinv2 hsize2 hloc2
    rcases hiter with ⟨f1, hf1⟩
    have hf1' := evalInstrs_mono (Nat.le_max_left f1 f2) hf1
    have hf2' := evalLoop_mono (Nat.le_max_right f1 f2) hf2
    refine ⟨locs', mem', ⟨max f1 f2 + 1, ?_⟩, hsize', hloc', hinv'⟩
    unfold evalLoop wasmForTraceFrom
    simp only [bind, Except.bind]
    rw [hf1']
    dsimp only
    rw [hf2']

theorem steps_wasmFor_explicit {mod idx bound body n nLocals stk}
    (hn : n < 2 ^ 32)
    (hidx : idx < nLocals)
    (trIter : Nat → List WasmLeak)
    (Inv : Nat → Array Val → Mem → Prop)
    (hbound : ∀ k ≤ n, ∀ locs mem, Inv k locs mem → locs.size = nLocals →
      Steps mod { stack := .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem } bound
        .normal { stack := .i32 (BitVec.ofNat 32 n) :: .i32 (BitVec.ofNat 32 k) :: stk, locals := locs, mem := mem } [])
    (hstep : ∀ k < n, ∀ locs mem,
      Inv k locs mem → locs.size = nLocals → locs[idx]? = some (.i32 (BitVec.ofNat 32 k)) →
      ∃ locs' mem',
        Steps mod { stack := stk, locals := locs, mem := mem } body .normal
          { stack := stk, locals := locs', mem := mem' } (trIter k) ∧
        locs'.size = nLocals ∧
        locs'[idx]? = some (.i32 (BitVec.ofNat 32 k)) ∧
        Inv (k + 1) (locs'.set! idx (.i32 (BitVec.ofNat 32 (k + 1)))) mem')
    {locs mem}
    (hsize : locs.size = nLocals)
    (hinv0 : Inv 0 (locs.set! idx (.i32 0#32)) mem) :
    ∃ locs' mem',
      Steps mod { stack := stk, locals := locs, mem := mem } (wasmFor idx bound body)
        .normal { stack := stk, locals := locs', mem := mem' } (wasmForTrace n trIter) ∧
      locs'.size = nLocals ∧
      locs'[idx]? = some (.i32 (BitVec.ofNat 32 n)) ∧
      Inv n locs' mem' := by
  have hidx' : idx < locs.size := by omega
  let locs0 := locs.set! idx (.i32 0#32)
  have hsize0 : locs0.size = nLocals := by simp [locs0, hsize]
  have hloc0 : locs0[idx]? = some (.i32 (BitVec.ofNat 32 0)) := by simp [locs0, hidx']
  have hloop := evalLoop_wasmFor_explicit hn hidx trIter Inv hbound hstep n (Nat.le_refl n)
    locs0 mem (by simpa [Nat.sub_self, locs0] using hinv0) hsize0 (by simpa [Nat.sub_self] using hloc0)
  obtain ⟨locs', mem', ⟨fl, hfl⟩, hsize', hloc', hinv'⟩ := hloop
  have hinit : Steps mod { stack := stk, locals := locs, mem := mem } [u32 0, .localSet idx]
      .normal { stack := stk, locals := locs0, mem := mem } [] :=
    step_u32 (step_localSet hidx' (steps_nil _ _))
  have hblk : Steps mod { stack := stk, locals := locs0, mem := mem }
      [.block [.loop ([.localGet idx] ++ bound ++ [.i32GeU, .brIf 1] ++ body ++
        [.localGet idx, u32 1, .i32Add, .localSet idx, .br 0])]]
      .normal { stack := stk, locals := locs', mem := mem' } (wasmForTrace n trIter) := by
    apply steps_single
    refine ⟨fl + 3, ?_⟩
    simp only [evalInstr, bind, Except.bind, evalInstrs]
    rw [hfl]
    simp [wasmForTrace]
  refine ⟨locs', mem', ?_, hsize', hloc', hinv'⟩
  simpa [wasmFor] using steps_append0 hinit hblk

/-! ## 5. Common address-computation combinators -/

theorem steps_addrAddConst {mod base idx k stk locs mem is out st' tr}
    (hidx : locs[idx]? = some (.i32 (BitVec.ofNat 32 k)))
    (h : Steps mod { stack := .i32 (BitVec.ofNat 32 (base + k)) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem }
      (u32 base :: .localGet idx :: .i32Add :: is) out st' tr := by
  apply step_u32; apply step_localGet hidx; apply step_i32Add
  rw [bv32_add]; exact h

theorem steps_addrAddLoc {mod pIdx pVal iIdx iVal stk locs mem is out st' tr}
    (hp : locs[pIdx]? = some (.i32 (BitVec.ofNat 32 pVal)))
    (hi : locs[iIdx]? = some (.i32 (BitVec.ofNat 32 iVal)))
    (h : Steps mod { stack := .i32 (BitVec.ofNat 32 (pVal + iVal)) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem }
      (.localGet pIdx :: .localGet iIdx :: .i32Add :: is) out st' tr := by
  apply step_localGet hp; apply step_localGet hi; apply step_i32Add
  rw [bv32_add]; exact h

theorem steps_addrMul {mod base idx k stride stk locs mem is out st' tr}
    (hidx : locs[idx]? = some (.i32 (BitVec.ofNat 32 k)))
    (h : Steps mod { stack := .i32 (BitVec.ofNat 32 (base + stride * k)) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem }
      (u32 base :: .localGet idx :: u32 stride :: .i32Mul :: .i32Add :: is) out st' tr := by
  apply step_u32; apply step_localGet hidx; apply step_u32; apply step_i32Mul
  rw [bv32_mul, Nat.mul_comm]; apply step_i32Add; rw [bv32_add]; exact h

theorem steps_addrMulLoc {mod pIdx pVal iIdx k stride stk locs mem is out st' tr}
    (hp : locs[pIdx]? = some (.i32 (BitVec.ofNat 32 pVal)))
    (hi : locs[iIdx]? = some (.i32 (BitVec.ofNat 32 k)))
    (h : Steps mod { stack := .i32 (BitVec.ofNat 32 (pVal + stride * k)) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem }
      (.localGet pIdx :: .localGet iIdx :: u32 stride :: .i32Mul :: .i32Add :: is) out st' tr := by
  apply step_localGet hp; apply step_localGet hi; apply step_u32; apply step_i32Mul
  rw [bv32_mul, Nat.mul_comm]; apply step_i32Add; rw [bv32_add]; exact h

theorem steps_addrOffMul {mod base idx k off stride stk locs mem is out st' tr}
    (hidx : locs[idx]? = some (.i32 (BitVec.ofNat 32 k)))
    (h : Steps mod { stack := .i32 (BitVec.ofNat 32 (base + stride * (k + off))) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem }
      (u32 base :: .localGet idx :: u32 off :: .i32Add :: u32 stride :: .i32Mul :: .i32Add :: is) out st' tr := by
  apply step_u32; apply step_localGet hidx; apply step_u32; apply step_i32Add
  rw [bv32_add]; apply step_u32; apply step_i32Mul; rw [bv32_mul, Nat.mul_comm]
  apply step_i32Add; rw [bv32_add]; exact h

theorem steps_addrSubMul {mod base idx k sub stride stk locs mem is out st' tr}
    (hk : k < 2 ^ 32) (hsub : sub ≤ k)
    (hidx : locs[idx]? = some (.i32 (BitVec.ofNat 32 k)))
    (h : Steps mod { stack := .i32 (BitVec.ofNat 32 (base + stride * (k - sub))) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem }
      (u32 base :: .localGet idx :: u32 sub :: .i32Sub :: u32 stride :: .i32Mul :: .i32Add :: is) out st' tr := by
  apply step_u32; apply step_localGet hidx; apply step_u32; apply step_i32Sub
  rw [bv32_sub hk hsub]; apply step_u32; apply step_i32Mul; rw [bv32_mul, Nat.mul_comm]
  apply step_i32Add; rw [bv32_add]; exact h

theorem steps_addrMod5Mul8 {mod base idx k off stk locs mem is out st' tr}
    (hk : k + off < 2 ^ 32)
    (hidx : locs[idx]? = some (.i32 (BitVec.ofNat 32 k)))
    (h : Steps mod { stack := .i32 (BitVec.ofNat 32 (base + 8 * ((k + off) % 5))) :: stk, locals := locs, mem := mem } is out st' tr) :
    Steps mod { stack := stk, locals := locs, mem := mem }
      (u32 base :: .localGet idx :: u32 off :: .i32Add :: u32 5 :: .i32RemU :: u32 8 :: .i32Mul :: .i32Add :: is) out st' tr := by
  apply step_u32; apply step_localGet hidx; apply step_u32; apply step_i32Add
  rw [bv32_add]
  apply step_u32; apply step_i32RemU (by decide)
  rw [bv32_rem hk (by omega) (by omega)]
  apply step_u32; apply step_i32Mul; rw [bv32_mul, Nat.mul_comm]
  apply step_i32Add; rw [bv32_add]; exact h

/-! ## 6. Framing helpers -/

theorem memEqOutside2_mono {m1 m2 lo1 hi1 lo2 hi2 lo1' hi1' lo2' hi2'}
    (h : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (h1l : lo1' ≤ lo1) (h1r : hi1 ≤ hi1') (h2l : lo2' ≤ lo2) (h2r : hi2 ≤ hi2') :
    MemEqOutside2 m1 m2 lo1' hi1' lo2' hi2' :=
  ⟨h.size_eq, fun i h1 h2 hi1' hi2' => h.eq_out i (by omega) (by omega) hi1' hi2'⟩

theorem memLoad32LE_frame2 {m1 m2 lo1 hi1 lo2 hi2 addr}
    (hf : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (hdisj1 : addr + 4 ≤ lo1 ∨ hi1 ≤ addr)
    (hdisj2 : addr + 4 ≤ lo2 ∨ hi2 ≤ addr) :
    memLoad32LE m2 addr = memLoad32LE m1 addr := by
  unfold memLoad32LE
  have hsz := hf.size_eq
  by_cases h : addr + 4 ≤ m1.size
  · have h' : addr + 4 ≤ m2.size := by omega
    simp only [h, h', ↓reduceDIte]
    have e0 := hf.eq_out addr (by omega) (by omega) (by omega) (by omega)
    have e1 := hf.eq_out (addr + 1) (by omega) (by omega) (by omega) (by omega)
    have e2 := hf.eq_out (addr + 2) (by omega) (by omega) (by omega) (by omega)
    have e3 := hf.eq_out (addr + 3) (by omega) (by omega) (by omega) (by omega)
    rw [e0, e1, e2, e3]
  · have h' : ¬ (addr + 4 ≤ m2.size) := by omega
    simp only [h', ↓reduceDIte, hsz]

theorem memLoad64LE_frame2 {m1 m2 lo1 hi1 lo2 hi2 addr}
    (hf : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (hdisj1 : addr + 8 ≤ lo1 ∨ hi1 ≤ addr)
    (hdisj2 : addr + 8 ≤ lo2 ∨ hi2 ≤ addr) :
    memLoad64LE m2 addr = memLoad64LE m1 addr := by
  unfold memLoad64LE
  have hsz := hf.size_eq
  by_cases h : addr + 8 ≤ m1.size
  · have h' : addr + 8 ≤ m2.size := by omega
    simp only [h, h', ↓reduceDIte]
    have e0 := hf.eq_out addr (by omega) (by omega) (by omega) (by omega)
    have e1 := hf.eq_out (addr + 1) (by omega) (by omega) (by omega) (by omega)
    have e2 := hf.eq_out (addr + 2) (by omega) (by omega) (by omega) (by omega)
    have e3 := hf.eq_out (addr + 3) (by omega) (by omega) (by omega) (by omega)
    have e4 := hf.eq_out (addr + 4) (by omega) (by omega) (by omega) (by omega)
    have e5 := hf.eq_out (addr + 5) (by omega) (by omega) (by omega) (by omega)
    have e6 := hf.eq_out (addr + 6) (by omega) (by omega) (by omega) (by omega)
    have e7 := hf.eq_out (addr + 7) (by omega) (by omega) (by omega) (by omega)
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
  · have h' : ¬ (addr + 8 ≤ m2.size) := by omega
    simp only [h', ↓reduceDIte, hsz]

theorem memEqOutside2_union_left {m1 m2 m3 lo1 hi1 lo2 hi2 lo3 hi3}
    (h12 : MemEqOutside m1 m2 lo1 hi1)
    (h23 : MemEqOutside2 m2 m3 lo2 hi2 lo3 hi3)
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    MemEqOutside2 m1 m3 lo2 hi2 lo3 hi3 :=
  memEqOutside2_trans (memEqOutside_to_2_left (memEqOutside_mono hlo hhi h12)) h23

theorem memEqOutside2_union_right {m1 m2 m3 lo1 hi1 lo2 hi2 lo3 hi3}
    (h12 : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (h23 : MemEqOutside m2 m3 lo3 hi3)
    (hlo : lo1 ≤ lo3) (hhi : hi3 ≤ hi1) :
    MemEqOutside2 m1 m3 lo1 hi1 lo2 hi2 :=
  memEqOutside2_trans h12 (memEqOutside_to_2_left (memEqOutside_mono hlo hhi h23))

theorem memEqOutside_to_scratch {m1 m2 lo hi}
    (h : MemEqOutside m1 m2 lo hi)
    (hlo : SCRATCH_BASE ≤ lo) (hhi : hi ≤ SCRATCH_BASE + SCRATCH_LEN) :
    MemEqOutside m1 m2 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) :=
  memEqOutside_mono hlo hhi h

theorem memEqOutside2_to_scratch {m1 m2 lo1 hi1 lo2 hi2}
    (h : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (hlo : SCRATCH_BASE ≤ lo1) (hhi : hi1 ≤ SCRATCH_BASE + SCRATCH_LEN) :
    MemEqOutside2 m1 m2 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) lo2 hi2 :=
  memEqOutside2_mono h hlo hhi (Nat.le_refl _) (Nat.le_refl _)

end Wasm.ProofHelpers
