import Wasm.CodecProof
import Wasm.SlhRules

/-!
# SLH-DSA Base Proofs: Codec Round-Trip, `HashFrame`, `base2b`, and `wots_digits`
-/

namespace Wasm.ProofSlhBase

open Wasm
open Wasm.Rules
open Wasm.ProofHelpers
open Wasm.PrimitivesModule
open Wasm.SlhDsaModule
open Wasm.SlhRules

/-! ## 1. Verified Binary Codec Round-Trip for `slhDsaModule` -/

theorem slhDsaModule_wf : Wasm.CodecProof.moduleWF slhDsaModule = true := by
  decide +kernel

theorem slhDsaModule_codec_roundtrip :
    Wasm.Decode.decodeModule (Wasm.Encode.encodeModule slhDsaModule) =
      .ok slhDsaModule.stripNames :=
  Wasm.CodecProof.decodeModule_encodeModule slhDsaModule slhDsaModule_wf

/-! ## 2. `HashFrame` & Unified `FN_SLH_HASH` Specification -/

/-- `FN_SLH_HASH` modifies only primitive scratch `[4096..16384)`, Keccak stream scratch
`[16736..16940)`, hash staging `[20480..24640)`, and `[outPtr..outPtr+n)`. -/
def HashFrame (m m' : Mem) (outPtr n : Nat) : Prop :=
  m.size = m'.size ∧
  ∀ k, (k < FULL_SCRATCH_BASE ∨
        (16384 ≤ k ∧ k < ADDR_STR_KECCAK_A) ∨
        (ADDR_STR_KECCAK_POS + 4 ≤ k ∧ k < ADDR_HASH_IN) ∨
        (ADDR_HASH_OUT + 64 ≤ k ∧ (k < outPtr ∨ outPtr + n ≤ k))) →
    ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2

theorem HashFrame.preserve_const {m m' : Mem} {outPtr n : Nat}
    (hc : SlhConstantsOK m) (hf : HashFrame m m' outPtr n) :
    SlhConstantsOK m' := by
  have hfr : MemEqOutside m m' FULL_SCRATCH_BASE m.size := by
    refine ⟨hf.1, fun k hk => ?_⟩
    rcases hk with hlt | hge
    · exact hf.2 k (Or.inl hlt)
    · intro h1; omega
  exact hc.preserve hfr (Nat.le_refl _)

theorem HashFrame.readBytes_eq {m m' : Mem} {outPtr n src len : Nat}
    (hf : HashFrame m m' outPtr n)
    (hdisj : (src + len ≤ FULL_SCRATCH_BASE) ∨
             (16384 ≤ src ∧ src + len ≤ ADDR_STR_KECCAK_A) ∨
             (ADDR_STR_KECCAK_POS + 4 ≤ src ∧ src + len ≤ ADDR_HASH_IN) ∨
             (ADDR_HASH_OUT + 64 ≤ src ∧ (src + len ≤ outPtr ∨ outPtr + n ≤ src))) :
    readBytes m' src len = readBytes m src len := by
  unfold readBytes
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  have hsz := hf.1
  by_cases hlt : src + i < m.size
  · have hlt' : src + i < m'.size := by omega
    simp only [hlt, hlt', ↓reduceDIte]
    exact (hf.2 (src + i) (by rcases hdisj with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> omega) hlt hlt').symm
  · have hlt' : ¬(src + i < m'.size) := by omega
    simp [hlt, hlt']

theorem HashFrame.memLoad32LE_eq {m m' : Mem} {outPtr n a : Nat}
    (hf : HashFrame m m' outPtr n)
    (hdisj : ADDR_HASH_OUT + 64 ≤ a ∧ (a + 4 ≤ outPtr ∨ outPtr + n ≤ a)) :
    memLoad32LE m' a = memLoad32LE m a := by
  have hsz := hf.1
  unfold memLoad32LE
  by_cases h : a + 4 ≤ m.size
  · have h' : a + 4 ≤ m'.size := by omega
    simp only [h, h', ↓reduceDIte]
    congr 1
    have e0 := hf.2 a (Or.inr (Or.inr (Or.inr ⟨by omega, by rcases hdisj.2 with h1 | h1 <;> omega⟩))) (by omega) (by omega)
    have e1 := hf.2 (a + 1) (Or.inr (Or.inr (Or.inr ⟨by omega, by rcases hdisj.2 with h1 | h1 <;> omega⟩))) (by omega) (by omega)
    have e2 := hf.2 (a + 2) (Or.inr (Or.inr (Or.inr ⟨by omega, by rcases hdisj.2 with h1 | h1 <;> omega⟩))) (by omega) (by omega)
    have e3 := hf.2 (a + 3) (Or.inr (Or.inr (Or.inr ⟨by omega, by rcases hdisj.2 with h1 | h1 <;> omega⟩))) (by omega) (by omega)
    rw [← e0, ← e1, ← e2, ← e3]
  · have h' : ¬(a + 4 ≤ m'.size) := by omega
    simp [h', hsz]

def slhHashSpec (p : Spec.Params) (isHT : Nat) (pkSeed : Spec.Bytes)
    (layer : Nat) (tree : Nat) (typ keypair word2 word3 : Nat) (msg : Spec.Bytes) : Spec.Bytes :=
  let adrs : Spec.Adrs := { layer, tree, typ, keypair, word2, word3 }
  if isHT = 0 then Spec.F p pkSeed adrs msg else Spec.T p pkSeed adrs msg

theorem slhHashSpec_len {p : Spec.Params} {isHT layer tree typ kp w2 w3 : Nat}
    {pkSeed msg : Spec.Bytes} (hp : p.Valid) :
    (slhHashSpec p isHT pkSeed layer tree typ kp w2 w3 msg).length = p.n := by
  unfold slhHashSpec
  have hn32 : p.n ≤ 32 := by
    have := hp.n_cases; rcases this with h | h | h <;> omega
  have h256 : ∀ bs, (Spec.sha256 bs).length = 32 := Wasm.ProofSha256.sha256_len
  have h512 : ∀ bs, (Spec.sha512 bs).length = 64 := Wasm.ProofSha512.sha512_len
  split
  · unfold Spec.F; cases p.family
    · simp [h256, hn32]
    · exact Spec.shake256_length _ _
  · unfold Spec.T; cases p.family
    · by_cases h16 : p.n = 16
      · simp [h16, h256]
      · simp [h16, h512]; omega
    · exact Spec.shake256_length _ _

/-- Verified contract for `FN_SLH_HASH`, discharged by `Wasm.ProofSlhHash`. -/
structure SlhHashContract where
  trace : Nat → Nat → Nat → Nat → Nat → Nat → List WasmLeak
  verified : ∀ (pid isHT pkSeedPtr layer : Nat) (tree : BitVec 64)
    (typ kp w2 w3 msgPtr msgLen outPtr : Nat)
    (mem : Mem) (pkSeed msg : Spec.Bytes),
    pid < 12 →
    (isHT = 0 ∨ isHT = 1) →
    SlhConstantsOK mem →
    ADDR_HASH_OUT + 64 ≤ pkSeedPtr → pkSeedPtr + (paramOfId pid).n ≤ mem.size → pkSeedPtr + (paramOfId pid).n < 2 ^ 32 →
    ADDR_HASH_OUT + 64 ≤ msgPtr → msgPtr + msgLen ≤ mem.size → msgPtr + msgLen < 2 ^ 32 →
    msgLen ≤ 3072 →
    ADDR_HASH_OUT + 64 ≤ outPtr → outPtr + (paramOfId pid).n ≤ mem.size → outPtr + (paramOfId pid).n < 2 ^ 32 →
    layer < 2 ^ 32 → typ < 2 ^ 32 → kp < 2 ^ 32 → w2 < 2 ^ 32 → w3 < 2 ^ 32 →
    pkSeed.length = (paramOfId pid).n → readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed →
    msg.length = msgLen → readBytes mem msgPtr msgLen = msg →
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 msgLen) ::
                   .i32 (BitVec.ofNat 32 msgPtr) :: .i32 (BitVec.ofNat 32 w3) ::
                   .i32 (BitVec.ofNat 32 w2) :: .i32 (BitVec.ofNat 32 kp) ::
                   .i32 (BitVec.ofNat 32 typ) :: .i64 tree ::
                   .i32 (BitVec.ofNat 32 layer) :: .i32 (BitVec.ofNat 32 pkSeedPtr) ::
                   .i32 (BitVec.ofNat 32 isHT) :: .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_SLH_HASH] .normal { stack := stk, locals := locs, mem := mem' }
        (trace pid isHT pkSeedPtr msgPtr msgLen outPtr)) ∧
      HashFrame mem mem' outPtr (paramOfId pid).n ∧
      readBytes mem' outPtr (paramOfId pid).n =
        slhHashSpec (paramOfId pid) isHT pkSeed layer tree.toNat typ kp w2 w3 msg

/-! ## 3. Proof of `FN_BASE2B` (`base2b`) -/

/-- Number of bytes consumed by one `base2bFill` call (depends ONLY on `b` and `bits`). -/
def base2bFillSteps (b bits : Nat) : Nat :=
  if bits < b then 1 + base2bFillSteps b (bits + 8) else 0
termination_by b - bits

def base2bFillTrace (xPtr b inp bits : Nat) : List WasmLeak :=
  if bits < b then
    [.br false, .load (xPtr + inp) 1] ++ base2bFillTrace xPtr b (inp + 1) (bits + 8)
  else [.br true]
termination_by b - bits

def base2bAfterFill (b inp bits : Nat) : Nat × Nat :=
  if bits < b then base2bAfterFill b (inp + 1) (bits + 8) else (inp, bits)
termination_by b - bits

theorem base2bFill_pub (x : Spec.Bytes) (b inp bits total : Nat) :
    (Spec.base2bFill x b inp bits total).1 = (base2bAfterFill b inp bits).1 ∧
    (Spec.base2bFill x b inp bits total).2.1 = (base2bAfterFill b inp bits).2 := by
  fun_induction Spec.base2bFill x b inp bits total with
  | case1 inp bits total h ih =>
    rw [base2bAfterFill]; simp only [h, ↓reduceIte]; exact ih
  | case2 inp bits total h =>
    rw [base2bAfterFill]; simp [h]

theorem base2bFill_bits_bound (x : Spec.Bytes) (b inp bits total : Nat) (_hb : 1 ≤ b) :
    b ≤ (Spec.base2bFill x b inp bits total).2.1 ∧
    (bits < b + 8 → (Spec.base2bFill x b inp bits total).2.1 < b + 8) := by
  fun_induction Spec.base2bFill x b inp bits total with
  | case1 inp bits total h ih =>
    refine ⟨ih.1, fun _ => ih.2 (by omega)⟩
  | case2 inp bits total h =>
    exact ⟨by dsimp only; omega, fun h2 => h2⟩

theorem base2bFill_bits_eq (b inp bits : Nat) :
    (base2bAfterFill b inp bits).2 = bits + ((base2bAfterFill b inp bits).1 - inp) * 8 ∧
    inp ≤ (base2bAfterFill b inp bits).1 := by
  fun_induction base2bAfterFill b inp bits with
  | case1 inp bits h ih => omega
  | case2 inp bits h => omega

/-- State `(inp, bits, total)` after `k` outer iterations starting from `s`. -/
def base2bStateFrom (x : Spec.Bytes) (b : Nat) : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, s => s
  | k + 1, s =>
    let r := Spec.base2bFill x b s.1 s.2.1 s.2.2
    base2bStateFrom x b k (r.1, r.2.1 - b, r.2.2)

def base2bState (x : Spec.Bytes) (b : Nat) (k : Nat) : Nat × Nat × Nat :=
  base2bStateFrom x b k (0, 0, 0)

theorem base2bState_succ (x : Spec.Bytes) (b k : Nat) :
    base2bState x b (k + 1) =
      let s := base2bState x b k
      let r := Spec.base2bFill x b s.1 s.2.1 s.2.2
      (r.1, r.2.1 - b, r.2.2) := by
  have h : ∀ n s, base2bStateFrom x b (n + 1) s =
      let t := base2bStateFrom x b n s
      let r := Spec.base2bFill x b t.1 t.2.1 t.2.2
      (r.1, r.2.1 - b, r.2.2) := by
    intro n; induction n with
    | zero => intro s; rfl
    | succ n ih => intro s; exact ih _
  exact h k (0, 0, 0)

/-- Public `(inp, bits)` after `k` outer iterations (depends ONLY on `b` and `k`). -/
def base2bPubState (b : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let (inp, bits) := base2bPubState b k
    let (inp', bits') := base2bAfterFill b inp bits
    (inp', bits' - b)

theorem base2bState_pub (x : Spec.Bytes) (b k : Nat) :
    (base2bState x b k).1 = (base2bPubState b k).1 ∧
    (base2bState x b k).2.1 = (base2bPubState b k).2 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [base2bState_succ]
    simp only [base2bPubState]
    rw [ih.1, ih.2]
    have hp := base2bFill_pub x b (base2bPubState b k).1 (base2bPubState b k).2 (base2bState x b k).2.2
    exact ⟨hp.1, by rw [hp.2]⟩

theorem base2bPubState_inv (b k : Nat) (hb : 1 ≤ b) :
    (base2bPubState b k).2 < 8 ∧
    (base2bPubState b k).1 * 8 = k * b + (base2bPubState b k).2 := by
  induction k with
  | zero => simp [base2bPubState]
  | succ k ih =>
    simp only [base2bPubState]
    have h1 := base2bFill_bits_bound [] b (base2bPubState b k).1 (base2bPubState b k).2 0 hb
    have hp := base2bFill_pub [] b (base2bPubState b k).1 (base2bPubState b k).2 0
    have h2 := base2bFill_bits_eq b (base2bPubState b k).1 (base2bPubState b k).2
    have hge : b ≤ (base2bAfterFill b (base2bPubState b k).1 (base2bPubState b k).2).2 := by rw [← hp.2]; exact h1.1
    have hlt : (base2bAfterFill b (base2bPubState b k).1 (base2bPubState b k).2).2 < b + 8 := by rw [← hp.2]; exact h1.2 (by omega)
    refine ⟨by omega, ?_⟩
    have hmul : (k + 1) * b = k * b + b := by rw [Nat.succ_mul]
    omega

theorem base2b_len (x : Spec.Bytes) (b outLen : Nat) : (Spec.base2b x b outLen).length = outLen := by
  unfold Spec.base2b
  have hgo : ∀ n inp bits total, (Spec.base2bGo x b n inp bits total).length = n := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih => intros; simp [Spec.base2bGo, ih]
  exact hgo outLen 0 0 0

private theorem base2bGo_getElem (x : Spec.Bytes) (b : Nat) :
    ∀ k outLen (s : Nat × Nat × Nat) (hk : k < outLen),
      (Spec.base2bGo x b outLen s.1 s.2.1 s.2.2)[k]'(by
        have hgo : ∀ n inp bits total, (Spec.base2bGo x b n inp bits total).length = n := by
          intro n; induction n with | zero => intros; rfl | succ n ih => intros; simp [Spec.base2bGo, ih]
        rw [hgo]; exact hk) =
      let st := base2bStateFrom x b k s
      let r := Spec.base2bFill x b st.1 st.2.1 st.2.2
      (r.2.2 >>> (r.2.1 - b)) % 2 ^ b := by
  intro k
  induction k with
  | zero =>
    intro outLen s hk
    cases outLen with
    | zero => omega
    | succ outLen => rfl
  | succ k ih =>
    intro outLen s hk
    cases outLen with
    | zero => omega
    | succ outLen =>
      simp only [Spec.base2bGo, List.getElem_cons_succ, base2bStateFrom]
      let r := Spec.base2bFill x b s.1 s.2.1 s.2.2
      exact ih outLen (r.1, r.2.1 - b, r.2.2) (by omega)

theorem base2b_getElem (x : Spec.Bytes) (b outLen k : Nat) (hk : k < outLen) :
    (Spec.base2b x b outLen)[k]'(by rw [base2b_len]; exact hk) =
      let (inp, bits, total) := base2bState x b k
      let (_, bits', total') := Spec.base2bFill x b inp bits total
      (total' >>> (bits' - b)) % 2 ^ b :=
  base2bGo_getElem x b k outLen (0, 0, 0) hk

private theorem steps_loop_cont {mod body st st1 st2 tr1 tr2}
    (h1 : Steps mod st body (.branch 0) st1 tr1)
    (h2 : Steps mod st1 [.loop body] (.branch 0) st2 tr2) :
    Steps mod st [.loop body] (.branch 0) st2 (tr1 ++ tr2) := by
  obtain ⟨f1, hf1⟩ := h1
  obtain ⟨f2, hf2⟩ := h2
  have hf2' : evalLoop mod f2 body st1 = .ok (.branch 0, st2, tr2) := by
    cases f2 with
    | zero => simp [evalInstrs] at hf2
    | succ f2 =>
      cases f2 with
      | zero => simp [evalInstrs, evalInstr, bind, Except.bind] at hf2
      | succ f2 =>
        simp only [evalInstrs, evalInstr, bind, Except.bind] at hf2
        cases hl : evalLoop mod f2 body st1 with
        | error e => rw [hl] at hf2; cases hf2
        | ok r =>
          rw [hl] at hf2; rcases r with ⟨out, st', tr'⟩
          cases out with
          | normal => simp at hf2
          | branch d =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hf2
            rcases hf2 with ⟨hd, rfl, rfl⟩
            cases hd
            exact evalLoop_mono (by omega) hl
          | returning => simp at hf2
  refine ⟨max f1 f2 + 3, ?_⟩
  have h1m := evalInstrs_mono (show f1 ≤ max f1 f2 by omega) hf1
  have h2m := evalLoop_mono (show f2 ≤ max f1 f2 by omega) hf2'
  simp [evalInstrs, evalInstr, evalLoop, h1m, h2m, bind, Except.bind]

private theorem steps_loop_exit {mod body st st1 tr1}
    (h1 : Steps mod st body (.branch 1) st1 tr1) :
    Steps mod st [.loop body] (.branch 0) st1 tr1 := by
  obtain ⟨f1, hf1⟩ := h1
  refine ⟨f1 + 3, ?_⟩
  simp [evalInstrs, evalInstr, evalLoop, hf1, bind, Except.bind]

private theorem steps_block_br0 {mod body st st1 tr1}
    (h1 : Steps mod st body (.branch 0) st1 tr1) :
    Steps mod st [.block body] .normal st1 tr1 := by
  obtain ⟨f1, hf1⟩ := h1
  refine ⟨f1 + 2, ?_⟩
  simp [evalInstrs, evalInstr, hf1, bind, Except.bind]

def base2bIterTrace (xPtr b outPtr k : Nat) : List WasmLeak :=
  let (inp, bits) := base2bPubState b k
  base2bFillTrace xPtr b inp bits ++ [.store (outPtr + 4 * k) 4]

def base2bTrace (xPtr b count outPtr : Nat) : List WasmLeak :=
  wasmForTrace count (fun k => base2bIterTrace xPtr b outPtr k)

private theorem steps_base2b_fill (xPtr b : Nat) (x : Spec.Bytes) (hb : 1 ≤ b) (hb16 : b ≤ 16)
    (mem : Mem) (hx : readBytes mem xPtr x.length = x)
    (hxb : xPtr + x.length ≤ mem.size) (hx32 : xPtr + x.length < 2 ^ 32) :
    ∀ (inp bits total : Nat) (tot32 : BitVec 32) (locs : Array Val),
      bits < b + 8 →
      (base2bAfterFill b inp bits).1 ≤ x.length →
      tot32.toNat % 2 ^ bits = total % 2 ^ bits →
      locs.size = 9 →
      locs[0]? = some (.i32 (BitVec.ofNat 32 xPtr)) →
      locs[1]? = some (.i32 (BitVec.ofNat 32 b)) →
      locs[4]? = some (.i32 (BitVec.ofNat 32 inp)) →
      locs[5]? = some (.i32 (BitVec.ofNat 32 bits)) →
      locs[6]? = some (.i32 tot32) →
      ∃ tot32',
        let res := Spec.base2bFill x b inp bits total
        Steps slhDsaModule { stack := [], locals := locs, mem := mem }
          [.block [.loop [
            .localGet 5, .localGet 1, .i32GeU, .brIf 1,
            .localGet 6, u32 8, .i32Shl,
            .localGet 0, .localGet 4, .i32Add, .i32Load8U 0, .i32Add, .localSet 6,
            .localGet 4, u32 1, .i32Add, .localSet 4,
            .localGet 5, u32 8, .i32Add, .localSet 5,
            .br 0
          ]]]
          .normal
          { stack := [], locals := ((locs.set! 6 (.i32 tot32')).set! 4 (.i32 (BitVec.ofNat 32 res.1))).set! 5 (.i32 (BitVec.ofNat 32 res.2.1)), mem := mem }
          (base2bFillTrace xPtr b inp bits) ∧
        tot32'.toNat % 2 ^ res.2.1 = res.2.2 % 2 ^ res.2.1 := by
  intro inp bits total tot32 locs hbits hlen hmod hsz l0 l1 l4 l5 l6
  -- Strong induction on (b - bits)
  have hmain : ∀ d inp bits total tot32 locs,
      b - bits = d →
      bits < b + 8 →
      (base2bAfterFill b inp bits).1 ≤ x.length →
      tot32.toNat % 2 ^ bits = total % 2 ^ bits →
      locs.size = 9 →
      locs[0]? = some (.i32 (BitVec.ofNat 32 xPtr)) →
      locs[1]? = some (.i32 (BitVec.ofNat 32 b)) →
      locs[4]? = some (.i32 (BitVec.ofNat 32 inp)) →
      locs[5]? = some (.i32 (BitVec.ofNat 32 bits)) →
      locs[6]? = some (.i32 tot32) →
      ∃ tot32',
        let res := Spec.base2bFill x b inp bits total
        Steps slhDsaModule { stack := [], locals := locs, mem := mem }
          [.loop [
            .localGet 5, .localGet 1, .i32GeU, .brIf 1,
            .localGet 6, u32 8, .i32Shl,
            .localGet 0, .localGet 4, .i32Add, .i32Load8U 0, .i32Add, .localSet 6,
            .localGet 4, u32 1, .i32Add, .localSet 4,
            .localGet 5, u32 8, .i32Add, .localSet 5,
            .br 0
          ]]
          (.branch 0)
          { stack := [], locals := ((locs.set! 6 (.i32 tot32')).set! 4 (.i32 (BitVec.ofNat 32 res.1))).set! 5 (.i32 (BitVec.ofNat 32 res.2.1)), mem := mem }
          (base2bFillTrace xPtr b inp bits) ∧
        tot32'.toNat % 2 ^ res.2.1 = res.2.2 % 2 ^ res.2.1 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro inp bits total tot32 locs hd hbits hlen hmod hsz l0 l1 l4 l5 l6
      by_cases hlt : bits < b
      · have hne : base2bAfterFill b inp bits = base2bAfterFill b (inp + 1) (bits + 8) := by
          rw [base2bAfterFill]; simp [hlt]
        have hinp_lt : inp < x.length := by
          have hge := (base2bFill_bits_eq b (inp + 1) (bits + 8)).2
          rw [hne] at hlen; omega
        have hload : memLoad8 mem (xPtr + inp) = .ok x[inp]! := by
          have h1 := memLoad8_of_readBytes (m := mem) (src := xPtr) (bs := x) hxb hx (i := inp) hinp_lt
          simpa [getElem!_pos, hinp_lt] using h1
        let nextTot32 : BitVec 32 := (tot32 <<< 8#32) + x[inp]!.zeroExtend 32
        let locs1 := ((locs.set! 6 (.i32 nextTot32)).set! 4 (.i32 (BitVec.ofNat 32 (inp + 1)))).set! 5 (.i32 (BitVec.ofNat 32 (bits + 8)))
        have hmod1 : nextTot32.toNat % 2 ^ (bits + 8) = ((total <<< 8) + x[inp]!.toNat) % 2 ^ (bits + 8) := by
          have hbits_le : bits + 8 ≤ 23 := by omega
          have hdvd : 2 ^ (bits + 8) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
          have hnt : nextTot32.toNat = ((tot32.toNat * 256) % 2 ^ 32 + x[inp]!.toNat) % 2 ^ 32 := by
            simp [nextTot32, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
          rw [hnt, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod]
          have hmul : (tot32.toNat * 2 ^ 8) % (2 ^ bits * 2 ^ 8) = (total * 2 ^ 8) % (2 ^ bits * 2 ^ 8) := by
            rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hmod]
          simp only [Nat.shiftLeft_eq]
          rw [Nat.pow_add, Nat.add_mod, show (256 : Nat) = 2 ^ 8 by decide, hmul, ← Nat.add_mod]
        have hlen1 : (base2bAfterFill b (inp + 1) (bits + 8)).1 ≤ x.length := by
          rw [← hne]; exact hlen
        have hsz1 : locs1.size = 9 := by simp [locs1, hsz]
        have l0_1 : locs1[0]? = some (.i32 (BitVec.ofNat 32 xPtr)) := by
          simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l0
        have l1_1 : locs1[1]? = some (.i32 (BitVec.ofNat 32 b)) := by
          simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l1
        have l4_1 : locs1[4]? = some (.i32 (BitVec.ofNat 32 (inp + 1))) := by
          simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_eq (by simp [hsz])]
        have l5_1 : locs1[5]? = some (.i32 (BitVec.ofNat 32 (bits + 8))) := by
          simp only [locs1]; rw [getElem?_set!_eq (by simp [hsz])]
        have l6_1 : locs1[6]? = some (.i32 nextTot32) := by
          simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_eq (by omega)]
        obtain ⟨tot32', hstep_rec, hmod_rec⟩ := ih (b - (bits + 8)) (by omega) (inp + 1) (bits + 8)
          ((total <<< 8) + x[inp]!.toNat) nextTot32 locs1 rfl (by omega) hlen1 hmod1 hsz1
          l0_1 l1_1 l4_1 l5_1 l6_1
        have hloc_eq : ((locs1.set! 6 (.i32 tot32')).set! 4 (.i32 (BitVec.ofNat 32 (Spec.base2bFill x b (inp + 1) (bits + 8) ((total <<< 8) + x[inp]!.toNat)).1))).set! 5 (.i32 (BitVec.ofNat 32 (Spec.base2bFill x b (inp + 1) (bits + 8) ((total <<< 8) + x[inp]!.toNat)).2.1)) =
            ((locs.set! 6 (.i32 tot32')).set! 4 (.i32 (BitVec.ofNat 32 (Spec.base2bFill x b inp bits total).1))).set! 5 (.i32 (BitVec.ofNat 32 (Spec.base2bFill x b inp bits total).2.1)) := by
          have hf : Spec.base2bFill x b inp bits total = Spec.base2bFill x b (inp + 1) (bits + 8) ((total <<< 8) + x[inp]!.toNat) := by
            rw [Spec.base2bFill]; simp [hlt]
          rw [hf]
          apply Array.ext_getElem?; intro j
          by_cases c5 : j = 5
          · subst c5; rw [getElem?_set!_eq (by simp [locs1, hsz]), getElem?_set!_eq (by simp [hsz])]
          · by_cases c4 : j = 4
            · subst c4; rw [getElem?_set!_ne (by omega), getElem?_set!_eq (by simp [locs1, hsz]),
                            getElem?_set!_ne (by omega), getElem?_set!_eq (by simp [hsz])]
            · by_cases c6 : j = 6
              · subst c6; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_eq (by simp [locs1, hsz]),
                              getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_eq (by simp [hsz])]
              · simp only [locs1]
                rw [getElem?_set!_ne (Ne.symm c5), getElem?_set!_ne (Ne.symm c4), getElem?_set!_ne (Ne.symm c6),
                    getElem?_set!_ne (Ne.symm c5), getElem?_set!_ne (Ne.symm c4), getElem?_set!_ne (Ne.symm c6),
                    getElem?_set!_ne (Ne.symm c5), getElem?_set!_ne (Ne.symm c4), getElem?_set!_ne (Ne.symm c6)]
        refine ⟨tot32', ?_, ?_⟩
        · have htr : base2bFillTrace xPtr b inp bits =
              [.br false, .load (xPtr + inp) 1] ++ base2bFillTrace xPtr b (inp + 1) (bits + 8) := by
            rw [base2bFillTrace]; simp [hlt]
          rw [htr, ← hloc_eq]
          apply steps_loop_cont
          · apply step_localGet l5; apply step_localGet l1; apply step_i32GeU
            have hge0 : (if (BitVec.ofNat 32 bits).toNat ≥ (BitVec.ofNat 32 b).toNat then 1#32 else 0#32) = 0#32 := by
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), show ¬(bits ≥ b) by omega]
            rw [hge0]
            apply step_brIf_false
            apply step_localGet l6; apply step_u32; apply step_i32Shl
            apply step_localGet l0; apply step_localGet l4; apply step_i32Add
            have haddr : (BitVec.ofNat 32 xPtr + BitVec.ofNat 32 inp).toNat + 0 = xPtr + inp := by
              simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xPtr < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : inp < 2 ^ 32), Nat.mod_eq_of_lt (by omega : xPtr + inp < 2 ^ 32)]
            rw [show (WasmLeak.load (xPtr + inp) 1) = WasmLeak.load ((BitVec.ofNat 32 xPtr + BitVec.ofNat 32 inp).toNat + 0) 1 by rw [haddr]]
            apply step_i32Load8U (by rw [haddr]; exact hload)
            apply step_i32Add
            apply step_localSet (by omega)
            apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact l4)
            apply step_u32; apply step_i32Add
            rw [show BitVec.ofNat 32 inp + BitVec.ofNat 32 1 = BitVec.ofNat 32 (inp + 1) by simp [BitVec.ofNat_add]]
            apply step_localSet (by simp [hsz])
            apply step_localGet (by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l5)
            apply step_u32; apply step_i32Add
            rw [show BitVec.ofNat 32 bits + BitVec.ofNat 32 8 = BitVec.ofNat 32 (bits + 8) by simp [BitVec.ofNat_add]]
            apply step_localSet (by simp [hsz])
            exact step_br
          · exact hstep_rec
        · have hf : Spec.base2bFill x b inp bits total = Spec.base2bFill x b (inp + 1) (bits + 8) ((total <<< 8) + x[inp]!.toNat) := by
            rw [Spec.base2bFill]; simp [hlt]
          simpa [hf] using hmod_rec
      · -- bits >= b: break out of block!
        have hf : Spec.base2bFill x b inp bits total = (inp, bits, total) := by
          rw [Spec.base2bFill]; simp [hlt]
        have htr : base2bFillTrace xPtr b inp bits = [.br true] := by
          rw [base2bFillTrace]; simp [hlt]
        have hloc_id : ((locs.set! 6 (.i32 tot32)).set! 4 (.i32 (BitVec.ofNat 32 inp))).set! 5 (.i32 (BitVec.ofNat 32 bits)) = locs := by
          apply Array.ext_getElem?; intro j
          by_cases c5 : j = 5
          · subst c5; rw [getElem?_set!_eq (by simp [hsz]), l5]
          · by_cases c4 : j = 4
            · subst c4; rw [getElem?_set!_ne (by omega), getElem?_set!_eq (by simp [hsz]), l4]
            · by_cases c6 : j = 6
              · subst c6; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_eq (by omega), l6]
              · rw [getElem?_set!_ne (Ne.symm c5), getElem?_set!_ne (Ne.symm c4), getElem?_set!_ne (Ne.symm c6)]
        refine ⟨tot32, ?_, by simpa [hf] using hmod⟩
        rw [hf, htr, hloc_id]
        apply steps_loop_exit
        apply step_localGet l5; apply step_localGet l1; apply step_i32GeU
        have hge1 : (if (BitVec.ofNat 32 bits).toNat ≥ (BitVec.ofNat 32 b).toNat then 1#32 else 0#32) = 1#32 := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), show bits ≥ b by omega]
        rw [hge1]
        exact step_brIf_true (by decide)
  obtain ⟨tot32', hloop, hmod'⟩ := hmain (b - bits) inp bits total tot32 locs rfl hbits hlen hmod hsz l0 l1 l4 l5 l6
  exact ⟨tot32', steps_block_br0 hloop, hmod'⟩

theorem fnBase2b_verified (xPtr b count outPtr : Nat) (mem : Mem) (x : Spec.Bytes)
    (hb1 : 1 ≤ b) (hb16 : b ≤ 16)
    (hcnt : count < 2 ^ 28)
    (hxlen : (count * b + 7) / 8 ≤ x.length)
    (hxbytes : readBytes mem xPtr x.length = x)
    (hxb : xPtr + x.length ≤ mem.size) (hx32 : xPtr + x.length < 2 ^ 32)
    (hob : outPtr + 4 * count ≤ mem.size) (ho32 : outPtr + 4 * count < 2 ^ 32)
    (hdisj : xPtr + x.length ≤ outPtr ∨ outPtr + 4 * count ≤ xPtr) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 count) ::
                   .i32 (BitVec.ofNat 32 b) :: .i32 (BitVec.ofNat 32 xPtr) :: stk,
          locals := locs, mem := mem }
        [.call FN_BASE2B] .normal { stack := stk, locals := locs, mem := mem' }
        (base2bTrace xPtr b count outPtr)) ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' outPtr (outPtr + 4 * count) ∧
      ∀ k, (hk : k < count) →
        memLoad32LE mem' (outPtr + 4 * k) =
          .ok (BitVec.ofNat 32 ((Spec.base2b x b count)[k]'(by rw [base2b_len]; exact hk))) := by
  have hfn : slhDsaModule.funcs[FN_BASE2B]? = some fnBase2b := rfl
  let initLocs : Array Val := ([Val.i32 (BitVec.ofNat 32 xPtr), Val.i32 (BitVec.ofNat 32 b),
    Val.i32 (BitVec.ofNat 32 count), Val.i32 (BitVec.ofNat 32 outPtr)] ++ fnBase2b.locals.map defaultVal).toArray
  have hsz0 : initLocs.size = 9 := rfl
  have hmask : (1#32 <<< ((BitVec.ofNat 32 b).toNat % 32)) - 1#32 = BitVec.ofNat 32 (2 ^ b - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hpow : 2 ^ b < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpow1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    simp [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b < 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
      Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt (by omega : 2 ^ b - 1 < 2 ^ 32)]
    omega
  -- Preamble: set inp=0, bits=0, total=0, mask=2^b - 1
  let locs1 := (((initLocs.set! 4 (.i32 0#32)).set! 5 (.i32 0#32)).set! 6 (.i32 0#32)).set! 7 (.i32 (BitVec.ofNat 32 (2 ^ b - 1)))
  have hpre : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem }
      [u32 0, .localSet 4, u32 0, .localSet 5, u32 0, .localSet 6,
       u32 1, .localGet 1, .i32Shl, u32 1, .i32Sub, .localSet 7]
      .normal { stack := [], locals := locs1, mem := mem } [] := by
    have h1_init : (((initLocs.set! 4 (.i32 0#32)).set! 5 (.i32 0#32)).set! 6 (.i32 0#32))[1]? = some (.i32 (BitVec.ofNat 32 b)) := by
      rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl
    apply step_u32; apply step_localSet (by omega)
    apply step_u32; apply step_localSet (by simp [hsz0])
    apply step_u32; apply step_localSet (by simp [hsz0])
    apply step_u32; apply step_localGet h1_init
    apply step_i32Shl; apply step_u32; apply step_i32Sub
    rw [show BitVec.ofNat 32 1 = 1#32 from rfl, hmask]
    exact step_localSet (by simp [hsz0]) (steps_nil _ _)
  let Inv : Nat → Array Val → Mem → Prop := fun k locs m =>
    locs[0]? = some (.i32 (BitVec.ofNat 32 xPtr)) ∧
    locs[1]? = some (.i32 (BitVec.ofNat 32 b)) ∧
    locs[2]? = some (.i32 (BitVec.ofNat 32 count)) ∧
    locs[3]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
    locs[4]? = some (.i32 (BitVec.ofNat 32 (base2bState x b k).1)) ∧
    locs[5]? = some (.i32 (BitVec.ofNat 32 (base2bState x b k).2.1)) ∧
    (∃ tot32 : BitVec 32, locs[6]? = some (.i32 tot32) ∧
      tot32.toNat % 2 ^ (base2bState x b k).2.1 = (base2bState x b k).2.2 % 2 ^ (base2bState x b k).2.1) ∧
    locs[7]? = some (.i32 (BitVec.ofNat 32 (2 ^ b - 1))) ∧
    MemEqOutside mem m outPtr (outPtr + 4 * count) ∧
    ∀ j, (hj : j < k) → (hjc : j < count) →
      memLoad32LE m (outPtr + 4 * j) = .ok (BitVec.ofNat 32 ((Spec.base2b x b count)[j]'(by rw [base2b_len]; exact hjc)))
  obtain ⟨locsEnd, memEnd, hloop, _, _, hinvEnd⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 8) (n := count) (nLocals := 9) (stk := [])
      (by omega) (by omega) (fun k => base2bIterTrace xPtr b outPtr k) Inv
      (fun k _ locs m hinv _ => by
        apply step_localGet hinv.2.2.1; exact steps_nil _ _)
      (fun k hk locs m hinv hsz l8 => by
        rcases hinv with ⟨l0, l1, l2, l3, l4, l5, ⟨tot32, l6, hmod⟩, l7, hfr, hprev⟩
        have hpub := base2bState_pub x b k
        have hpinv := base2bPubState_inv b k hb1
        have hpinv1 := base2bPubState_inv b (k + 1) hb1
        have hmx : readBytes m xPtr x.length = x := by
          rw [readBytes_frame hfr hdisj, hxbytes]
        have hmsz : m.size = mem.size := hfr.1.symm
        have hflen : (base2bAfterFill b (base2bState x b k).1 (base2bState x b k).2.1).1 ≤ x.length := by
          rw [hpub.1, hpub.2]
          have h1 : (base2bAfterFill b (base2bPubState b k).1 (base2bPubState b k).2).1 = (base2bPubState b (k + 1)).1 := rfl
          rw [h1]
          have hmul : (k + 1) * b ≤ count * b := Nat.mul_le_mul_right b hk
          omega
        obtain ⟨tot32', hfill, hmod'⟩ := steps_base2b_fill xPtr b x hb1 hb16 m hmx (by omega) hx32
          (base2bState x b k).1 (base2bState x b k).2.1 (base2bState x b k).2.2 tot32 locs
          (by omega) hflen hmod hsz l0 l1 l4 l5 l6
        let res := Spec.base2bFill x b (base2bState x b k).1 (base2bState x b k).2.1 (base2bState x b k).2.2
        have hbits_ge : b ≤ res.2.1 := (base2bFill_bits_bound x b _ _ _ hb1).1
        have hbits_lt : res.2.1 < b + 8 := (base2bFill_bits_bound x b _ _ _ hb1).2 (by omega)
        have hdigit : ((tot32' >>> ((BitVec.ofNat 32 (res.2.1 - b)).toNat % 32)) &&& BitVec.ofNat 32 (2 ^ b - 1)) =
            BitVec.ofNat 32 ((res.2.2 >>> (res.2.1 - b)) % 2 ^ b) := by
          apply BitVec.eq_of_toNat_eq
          have hsh : (BitVec.ofNat 32 (res.2.1 - b)).toNat % 32 = res.2.1 - b := by
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : res.2.1 - b < 2 ^ 32), Nat.mod_eq_of_lt (by omega : res.2.1 - b < 32)]
          have hsub_and : ∀ (v : BitVec 32), (v &&& BitVec.ofNat 32 (2 ^ b - 1)).toNat = v.toNat % 2 ^ b := by
            intro v
            have hpow : 2 ^ b ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
            have h1 := BitVec.toNat_and v (BitVec.ofNat 32 (2 ^ b - 1))
            rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ b - 1 < 2 ^ 32), Nat.and_two_pow_sub_one_eq_mod]
          rw [hsh, hsub_and, BitVec.toNat_ushiftRight]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos b)) (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp only [Nat.shiftRight_eq_div_pow]
          have hpow_eq : 2 ^ res.2.1 = 2 ^ b * 2 ^ (res.2.1 - b) := by rw [← Nat.pow_add, Nat.add_sub_of_le hbits_ge]
          have hdiv_mod : ∀ a, (a / 2 ^ (res.2.1 - b)) % 2 ^ b = (a % 2 ^ res.2.1) / 2 ^ (res.2.1 - b) := by
            intro a; rw [hpow_eq, Nat.mod_mul_left_div_self]
          rw [hdiv_mod tot32'.toNat, hdiv_mod res.2.2, hmod']
        have hdig_eq : (res.2.2 >>> (res.2.1 - b)) % 2 ^ b = (Spec.base2b x b count)[k]'(by rw [base2b_len]; exact hk) := by
          rw [base2b_getElem x b count k hk]
        obtain ⟨m', hst, hmsz', hfr1, hld1⟩ := memStore32LE_ok (m := m) (addr := outPtr + 4 * k) (v :=
          (BitVec.ofNat 32 ((Spec.base2b x b count)[k]'(by rw [base2b_len]; exact hk)))) (by omega)
        let locsF := ((locs.set! 6 (.i32 tot32')).set! 4 (.i32 (BitVec.ofNat 32 res.1))).set! 5 (.i32 (BitVec.ofNat 32 res.2.1))
        let locs2 := locsF.set! 5 (.i32 (BitVec.ofNat 32 (res.2.1 - b)))
        have hszF : locsF.size = 9 := by simp [locsF, hsz]
        have hsub32 : BitVec.ofNat 32 res.2.1 - BitVec.ofNat 32 b = BitVec.ofNat 32 (res.2.1 - b) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : res.2.1 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), Nat.mod_eq_of_lt (by omega : res.2.1 - b < 2 ^ 32)]
          omega
        have haddr : (BitVec.ofNat 32 outPtr + BitVec.ofNat 32 k * BitVec.ofNat 32 4).toNat + 0 = outPtr + 4 * k := by
          simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : outPtr < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : k * 4 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : outPtr + k * 4 < 2 ^ 32)]
          omega
        have htail : Steps slhDsaModule { stack := [], locals := locsF, mem := m }
            [.localGet 5, .localGet 1, .i32Sub, .localSet 5,
             .localGet 3, .localGet 8, u32 4, .i32Mul, .i32Add,
             .localGet 6, .localGet 5, .i32ShrU, .localGet 7, .i32And, .i32Store 0]
            .normal { stack := [], locals := locs2, mem := m' } [.store (outPtr + 4 * k) 4] := by
          apply step_localGet (by simp only [locsF]; rw [getElem?_set!_eq (by simp [hsz])])
          apply step_localGet (by simp only [locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l1)
          apply step_i32Sub; rw [hsub32]
          apply step_localSet (by omega)
          apply step_localGet (by simp only [locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l3)
          apply step_localGet (by simp only [locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l8)
          apply step_u32; apply step_i32Mul; apply step_i32Add
          apply step_localGet (by simp only [locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_eq (by omega)])
          apply step_localGet (by rw [getElem?_set!_eq (by omega)])
          apply step_i32ShrU
          apply step_localGet (by simp only [locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l7)
          apply step_i32And; rw [hdigit, hdig_eq]
          rw [show (WasmLeak.store (outPtr + 4 * k) 4) = WasmLeak.store ((BitVec.ofNat 32 outPtr + BitVec.ofNat 32 k * BitVec.ofNat 32 4).toNat + 0) 4 by rw [haddr]]
          exact step_i32Store (by rw [haddr]; exact hst) (steps_nil _ _)
        have hfull := steps_append hfill htail
        have htr : base2bFillTrace xPtr b (base2bState x b k).1 (base2bState x b k).2.1 ++ [.store (outPtr + 4 * k) 4] =
            base2bIterTrace xPtr b outPtr k := by
          simp [base2bIterTrace, hpub.1, hpub.2]
        rw [htr] at hfull
        refine ⟨locs2, m', hfull, by simp [locs2, hszF], by simp only [locs2, locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l8, ?_⟩
        have hfr' : MemEqOutside mem m' outPtr (outPtr + 4 * count) :=
          memEqOutside_trans hfr (memEqOutside_mono (by omega) (by omega) hfr1)
        have hmod_sub : tot32'.toNat % 2 ^ (res.2.1 - b) = res.2.2 % 2 ^ (res.2.1 - b) := by
          have hdvd : 2 ^ (res.2.1 - b) ∣ 2 ^ res.2.1 := Nat.pow_dvd_pow 2 (by omega)
          rw [← Nat.mod_mod_of_dvd tot32'.toNat hdvd, hmod', Nat.mod_mod_of_dvd _ hdvd]
        refine ⟨by simp only [locs2, locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l0,
                by simp only [locs2, locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l1,
                by simp only [locs2, locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l2,
                by simp only [locs2, locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l3,
                by simp only [locs2, locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_eq (by simp [hsz]), base2bState_succ],
                by simp only [locs2]; rw [getElem?_set!_ne (by omega), getElem?_set!_eq (by omega), base2bState_succ],
                ⟨tot32', by simp only [locs2, locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_eq (by omega)], by rw [base2bState_succ]; exact hmod_sub⟩,
                by simp only [locs2, locsF]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l7, hfr', ?_⟩
        intro j hj hjc
        by_cases hjk : j = k
        · subst hjk; exact hld1
        · rw [memLoad32LE_frame hfr1 (by omega)]
          exact hprev j (by omega) hjc)
      (locs := locs1) (mem := mem) (by simp [locs1, hsz0])
      ⟨by simp [locs1, initLocs],
       by simp [locs1, initLocs],
       by simp [locs1, initLocs],
       by simp [locs1, initLocs],
       by simp [locs1, hsz0]; rfl,
       by simp [locs1, hsz0]; rfl,
       ⟨0#32, by simp [locs1, hsz0], by simp [base2bState, base2bStateFrom]⟩,
       by simp [locs1, hsz0],
       memEqOutside_refl mem _ _, fun j hj => by omega⟩
  have hbody := steps_append0 hpre hloop
  refine ⟨memEnd, fun stk locs => ?_, hinvEnd.2.2.2.2.2.2.2.2.1.1.symm, hinvEnd.2.2.2.2.2.2.2.2.1, fun k hk => hinvEnd.2.2.2.2.2.2.2.2.2 k hk hk⟩
  exact steps_call_void (mod := slhDsaModule) (fIdx := FN_BASE2B) (fn := fnBase2b)
    (args := [.i32 (BitVec.ofNat 32 xPtr), .i32 (BitVec.ofNat 32 b), .i32 (BitVec.ofNat 32 count), .i32 (BitVec.ofNat 32 outPtr)])
    hfn (by rfl) (by rfl) (by rfl) (Or.inl rfl) hbody

/-! ## 4. Proof of `FN_WOTS_DIGITS` (`wots_digits`) -/

def wotsDigitsTrace (pid msgPtr outPtr : Nat) : List WasmLeak :=
  let p := paramOfId pid
  [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_LEN1) 4] ++
  base2bTrace msgPtr 4 p.len1 outPtr ++
  wasmForTrace p.len1 (fun i => [.load (outPtr + 4 * i) 4]) ++
  [.store ADDR_WOTS_CHAIN 1, .store (ADDR_WOTS_CHAIN + 1) 1] ++
  base2bTrace ADDR_WOTS_CHAIN 4 3 (outPtr + 4 * p.len1)

private theorem paramOfId_wots_consts {pid : Nat} (hpid : pid < 12) :
    (paramOfId pid).lgw = 4 ∧ (paramOfId pid).w = 16 ∧ (paramOfId pid).len2 = 3 ∧
    (paramOfId pid).len1 = 2 * (paramOfId pid).n ∧ (paramOfId pid).len = (paramOfId pid).len1 + 3 ∧
    (paramOfId pid).n ≤ 32 := by
  have hv := paramOfId_valid hpid
  have hn32 : (paramOfId pid).n ≤ 32 := by rcases hv.n_cases with h | h | h <;> omega
  have hlen2 : (paramOfId pid).len2 = 3 := by
    match pid with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
    | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
    | n + 12 => omega
  have hlgw : (paramOfId pid).lgw = 4 := hv.lgw_eq
  have hw : (paramOfId pid).w = 16 := by simp [Spec.Params.w, hlgw]
  have hlen1 : (paramOfId pid).len1 = 2 * (paramOfId pid).n := by
    simp [Spec.Params.len1, hlgw]; omega
  have hlen : (paramOfId pid).len = (paramOfId pid).len1 + 3 := by
    simp [Spec.Params.len, hlen2]
  exact ⟨hlgw, hw, hlen2, hlen1, hlen, hn32⟩

theorem wotsDigits_len {pid : Nat} (hpid : pid < 12) (msg : Spec.Bytes) :
    (Spec.wotsDigits (paramOfId pid) msg).length = (paramOfId pid).len := by
  have hc := paramOfId_wots_consts hpid
  unfold Spec.wotsDigits
  rw [List.length_append, base2b_len, base2b_len, hc.2.2.1, hc.2.2.2.2.1]

theorem fnWotsDigits_verified (pid msgPtr outPtr : Nat) (mem : Mem) (msg : Spec.Bytes)
    (hpid : pid < 12)
    (hconst : SlhConstantsOK mem)
    (hmlen : msg.length = (paramOfId pid).n)
    (hmbytes : readBytes mem msgPtr (paramOfId pid).n = msg)
    (hmb : msgPtr + (paramOfId pid).n ≤ mem.size) (hm32 : msgPtr + (paramOfId pid).n < 2 ^ 32)
    (hob : outPtr + 4 * (paramOfId pid).len ≤ mem.size) (ho32 : outPtr + 4 * (paramOfId pid).len < 2 ^ 32)
    (hmdisj : msgPtr + (paramOfId pid).n ≤ outPtr ∨ outPtr + 4 * (paramOfId pid).len ≤ msgPtr)
    (hodisj : outPtr + 4 * (paramOfId pid).len ≤ ADDR_WOTS_CHAIN ∨ ADDR_WOTS_CHAIN + 2 ≤ outPtr) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 msgPtr) ::
                   .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_WOTS_DIGITS] .normal { stack := stk, locals := locs, mem := mem' }
        (wotsDigitsTrace pid msgPtr outPtr)) ∧
      mem'.size = mem.size ∧
      MemEqOutside2 mem mem' ADDR_WOTS_CHAIN (ADDR_WOTS_CHAIN + 2) outPtr (outPtr + 4 * (paramOfId pid).len) ∧
      ∀ k, (hk : k < (paramOfId pid).len) →
        memLoad32LE mem' (outPtr + 4 * k) =
          .ok (BitVec.ofNat 32 ((Spec.wotsDigits (paramOfId pid) msg)[k]'(by rw [wotsDigits_len hpid]; exact hk))) := by
  have hfn : slhDsaModule.funcs[FN_WOTS_DIGITS]? = some fnWotsDigits := rfl
  have hwc := paramOfId_wots_consts hpid
  let p := paramOfId pid
  have hplen1 : p.len1 = 2 * p.n := hwc.2.2.2.1
  have hplen : p.len = p.len1 + 3 := hwc.2.2.2.2.1
  have hpn32 : p.n ≤ 32 := hwc.2.2.2.2.2
  have hmlen' : msg.length = p.n := hmlen
  have hmb' : msgPtr + p.n ≤ mem.size := hmb
  have hm32' : msgPtr + p.n < 2 ^ 32 := hm32
  have hob' : outPtr + 4 * p.len ≤ mem.size := hob
  have ho32' : outPtr + 4 * p.len < 2 ^ 32 := ho32
  have hmdisj' : msgPtr + p.n ≤ outPtr ∨ outPtr + 4 * p.len ≤ msgPtr := hmdisj
  have hodisj' : outPtr + 4 * p.len ≤ ADDR_WOTS_CHAIN ∨ ADDR_WOTS_CHAIN + 2 ≤ outPtr := hodisj
  have hpRow := hconst.2.2 pid hpid
  have hlen1Load : memLoad32LE mem (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_LEN1) = .ok (BitVec.ofNat 32 p.len1) :=
    hpRow.2.2.2.2.2.2.2.2.1
  let initLocs : Array Val := ([Val.i32 (BitVec.ofNat 32 pid), Val.i32 (BitVec.ofNat 32 msgPtr),
    Val.i32 (BitVec.ofNat 32 outPtr)] ++ fnWotsDigits.locals.map defaultVal).toArray
  have hsz0 : initLocs.size = 7 := rfl
  let locs1 := (initLocs.set! 3 (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))).set! 4 (.i32 (BitVec.ofNat 32 p.len1))
  have hsz1 : locs1.size = 7 := by simp [locs1, hsz0]
  have hpre1 : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem }
      (setParamBase 0 3 ++ loadParam32 3 P_OFF_LEN1 ++ [.localSet 4])
      .normal { stack := [], locals := locs1, mem := mem }
      [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_LEN1) 4] := by
    have hs1 := steps_setParamBase (mod := slhDsaModule) (paramIdLoc := 0) (pBaseLoc := 3) (pid := pid) (stk := []) (locs := initLocs) (mem := mem) rfl (by omega)
    have hbase32 : (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)).toNat + P_OFF_LEN1 =
        ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_LEN1 := by
      simp [ADDR_PARAMS, PARAM_STRIDE, P_OFF_LEN1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1280 + pid * 80 < 2 ^ 32)]
    have hs2 : Steps slhDsaModule { stack := [], locals := initLocs.set! 3 (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE))), mem := mem }
        (loadParam32 3 P_OFF_LEN1 ++ [.localSet 4]) .normal { stack := [], locals := locs1, mem := mem }
        [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_LEN1) 4] := by
      unfold loadParam32; simp only [List.cons_append, List.nil_append]
      apply step_localGet (by rw [getElem?_set!_eq (by omega)])
      rw [show (WasmLeak.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_LEN1) 4) = WasmLeak.load ((BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)).toNat + P_OFF_LEN1) 4 by rw [hbase32]]
      apply step_i32Load (by rw [hbase32]; exact hlen1Load)
      exact step_localSet (by simp [hsz0]) (steps_nil _ _)
    simpa [List.append_assoc] using steps_append0 hs1 hs2
  -- Call 1: base2b(msgPtr, 4, len1, outPtr)
  obtain ⟨m1, hcb1, hszm1, hfr1, hdigs1⟩ := fnBase2b_verified msgPtr 4 p.len1 outPtr mem msg
    (by decide) (by decide) (by omega) (by omega) (by rw [hmlen']; exact hmbytes) (by omega) (by omega)
    (by omega) (by omega) (hmdisj'.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  let locs2 := locs1.set! 6 (.i32 0#32)
  have hpre2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
      [.localGet 1, u32 4, .localGet 4, .localGet 2, .call FN_BASE2B, u32 0, .localSet 6]
      .normal { stack := [], locals := locs2, mem := m1 } (base2bTrace msgPtr 4 p.len1 outPtr) := by
    have l1_1 : locs1[1]? = some (.i32 (BitVec.ofNat 32 msgPtr)) := by
      simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl
    have l4_1 : locs1[4]? = some (.i32 (BitVec.ofNat 32 p.len1)) := by
      simp only [locs1]; rw [getElem?_set!_eq (by simp [hsz0])]
    have l2_1 : locs1[2]? = some (.i32 (BitVec.ofNat 32 outPtr)) := by
      simp only [locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl
    apply step_localGet l1_1; apply step_u32; apply step_localGet l4_1; apply step_localGet l2_1
    have hc := hcb1 [] locs1
    have hrest : Steps slhDsaModule { stack := [], locals := locs1, mem := m1 } [u32 0, .localSet 6]
        .normal { stack := [], locals := locs2, mem := m1 } [] := by
      apply step_u32; exact step_localSet (by omega) (steps_nil _ _)
    simpa using steps_append hc hrest
  -- Loop: csum = foldl (fun c x => c + (15 - x)) 0 digits
  let digs := Spec.base2b msg 4 p.len1
  have hdigs_len : digs.length = p.len1 := base2b_len msg 4 p.len1
  have hdigs_lt : ∀ j (hj : j < p.len1), digs[j]'(by omega) < 16 := by
    intro j hj; simp only [digs, base2b_getElem msg 4 p.len1 j hj]; exact Nat.mod_lt _ (by decide)
  let csumAt (k : Nat) : Nat := (digs.take k).foldl (fun c x => c + (15 - x)) 0
  have hcsum_step : ∀ k (hk : k < p.len1), csumAt (k + 1) = csumAt k + (15 - digs[k]'(by omega)) := by
    intro k hk
    have htk : digs.take (k + 1) = digs.take k ++ [digs[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
    dsimp only [csumAt]; rw [htk, List.foldl_append]; rfl
  have hcsum_le : ∀ k, k ≤ p.len1 → csumAt k ≤ 15 * k := by
    intro k; induction k with
    | zero => intro _; simp [csumAt]
    | succ k ih =>
      intro hk
      rw [hcsum_step k (by omega)]
      have hih := ih (by omega); omega
  let Inv : Nat → Array Val → Mem → Prop := fun k locs m =>
    locs[2]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
    locs[4]? = some (.i32 (BitVec.ofNat 32 p.len1)) ∧
    locs[6]? = some (.i32 (BitVec.ofNat 32 (csumAt k))) ∧
    m = m1
  obtain ⟨locs3, m2, hloop, hsz3, _, hinv3⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 5) (n := p.len1) (nLocals := 7) (stk := [])
      (by omega) (by omega) (fun i => [.load (outPtr + 4 * i) 4]) Inv
      (fun k _ locs m hinv _ => by apply step_localGet hinv.2.1; exact steps_nil _ _)
      (fun k hk locs m hinv hsz l5 => by
        rcases hinv with ⟨l2, l4, l6, hm_eq⟩
        rw [hm_eq]
        have hld := hdigs1 k hk
        have haddr : (BitVec.ofNat 32 outPtr + BitVec.ofNat 32 k * BitVec.ofNat 32 4).toNat + 0 = outPtr + 4 * k := by
          simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : outPtr < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : k * 4 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : outPtr + k * 4 < 2 ^ 32)]
          omega
        have hdk : digs[k]'(by omega) < 16 := hdigs_lt k hk
        have hsub : BitVec.ofNat 32 15 - BitVec.ofNat 32 (digs[k]'(by omega)) = BitVec.ofNat 32 (15 - digs[k]'(by omega)) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : digs[k]'(by omega) < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : 15 - digs[k]'(by omega) < 2 ^ 32)]
          omega
        have hcs := hcsum_step k hk
        refine ⟨locs.set! 6 (.i32 (BitVec.ofNat 32 (csumAt (k + 1)))), m1, ?_, by simp [hsz], by rw [getElem?_set!_ne (by omega)]; exact l5, ?_⟩
        · apply step_localGet l6; apply step_u32; apply step_localGet l2; apply step_localGet l5
          apply step_u32; apply step_i32Mul; apply step_i32Add
          rw [show (WasmLeak.load (outPtr + 4 * k) 4) = WasmLeak.load ((BitVec.ofNat 32 outPtr + BitVec.ofNat 32 k * BitVec.ofNat 32 4).toNat + 0) 4 by rw [haddr]]
          apply step_i32Load (by rw [haddr]; exact hld)
          apply step_i32Sub; rw [hsub]; apply step_i32Add
          rw [show BitVec.ofNat 32 (csumAt k) + BitVec.ofNat 32 (15 - digs[k]'(by omega)) = BitVec.ofNat 32 (csumAt (k + 1)) by rw [hcs, BitVec.ofNat_add]]
          exact step_localSet (by omega) (steps_nil _ _)
        · exact ⟨by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l2,
                 by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact l4,
                 by rw [getElem?_set!_ne (by omega), getElem?_set!_eq (by omega)], rfl⟩)
      (locs := locs2) (mem := m1) (by simp [locs2, hsz1])
      ⟨by simp only [locs2, locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; rfl,
       by simp only [locs2, locs1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_eq (by simp [hsz0])],
       by simp only [locs2]; rw [getElem?_set!_ne (by omega), getElem?_set!_eq (by omega)]; rfl, rfl⟩
  rcases hinv3 with ⟨l2_3, l4_3, l6_3, hm2_eq⟩
  rw [hm2_eq] at hloop
  -- Tail: csum = csum <<< 4; store 2 bytes BE into ADDR_WOTS_CHAIN; base2b(ADDR_WOTS_CHAIN, 4, 3, outPtr + 4 * len1)
  let csumVal := csumAt p.len1
  have hcsum_eq : csumVal = digs.foldl (fun c x => c + (15 - x)) 0 := by
    simp [csumVal, csumAt, show digs.take p.len1 = digs by rw [← hdigs_len]; exact List.take_length]
  have hcsum_bound : csumVal ≤ 960 := by have := hcsum_le p.len1 (Nat.le_refl _); omega
  have hshl4 : BitVec.ofNat 32 csumVal <<< ((BitVec.ofNat 32 4).toNat % 32) = BitVec.ofNat 32 (csumVal <<< 4) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : csumVal < 2 ^ 32), Nat.mod_eq_of_lt (by omega : csumVal * 16 < 2 ^ 32)]
  have hm1sz : ADDR_WOTS_CHAIN + 2 ≤ m1.size := by
    have := hconst.2.1; simp [ADDR_WOTS_CHAIN, IO_END] at this ⊢; omega
  let bHi : BitVec 8 := (BitVec.ofNat 32 (csumVal <<< 4) >>> ((BitVec.ofNat 32 8).toNat % 32)).truncate 8
  let bLo : BitVec 8 := (BitVec.ofNat 32 (csumVal <<< 4)).truncate 8
  obtain ⟨m2a, hs2a, hsz2a, hfr2a, hl2a⟩ := memStore8_ok (m := m1) (addr := ADDR_WOTS_CHAIN) (b := bHi) (by omega)
  obtain ⟨m2b, hs2b, hsz2b, hfr2b, hl2b⟩ := memStore8_ok (m := m2a) (addr := ADDR_WOTS_CHAIN + 1) (b := bLo) (by omega)
  have hfr2 : MemEqOutside m1 m2b ADDR_WOTS_CHAIN (ADDR_WOTS_CHAIN + 2) :=
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) hfr2a) (memEqOutside_mono (by omega) (by omega) hfr2b)
  have htoByte2 : readBytes m2b ADDR_WOTS_CHAIN 2 = Spec.toByte (csumVal <<< 4) 2 := by
    have e0 : memLoad8 m2b (ADDR_WOTS_CHAIN + 0) = .ok bHi := by
      rw [Nat.add_zero, memLoad8_frame hfr2b (Or.inl (by omega))]; exact hl2a
    have hrb := readBytes_eq_of_memLoad8 (m := m2b) (src := ADDR_WOTS_CHAIN) (bs := [bHi, bLo])
      (fun i hi => by match i with | 0 => exact e0 | 1 => exact hl2b)
    rw [show [bHi, bLo].length = 2 from rfl] at hrb
    rw [hrb]
    simp only [Spec.toByte, List.range, List.range.loop, List.map]
    have hc1 : bHi = BitVec.ofNat 8 ((csumVal <<< 4) >>> 8) := by
      apply BitVec.eq_of_toNat_eq
      simp [bHi, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : csumVal * 16 < 2 ^ 32)]
    have hc2 : bLo = BitVec.ofNat 8 (csumVal <<< 4) := by
      apply BitVec.eq_of_toNat_eq
      simp [bLo, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp [hc1, hc2]
  have htbLen : (Spec.toByte (csumVal <<< 4) 2).length = 2 := by simp [Spec.toByte]
  obtain ⟨m3, hcb2, hsz3m, hfr3, hdigs2⟩ := fnBase2b_verified ADDR_WOTS_CHAIN 4 3 (outPtr + 4 * p.len1) m2b
    (Spec.toByte (csumVal <<< 4) 2) (by decide) (by decide) (by decide) (by rw [htbLen]; decide)
    (by rw [htbLen]; exact htoByte2) (by rw [htbLen]; omega) (by rw [htbLen]; simp [ADDR_WOTS_CHAIN])
    (by omega) (by omega) (by rw [htbLen]; exact hodisj'.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
  let locs4 := locs3.set! 6 (.i32 (BitVec.ofNat 32 (csumVal <<< 4)))
  have htail : Steps slhDsaModule { stack := [], locals := locs3, mem := m1 }
      [.localGet 6, u32 4, .i32Shl, .localSet 6,
       u32 ADDR_WOTS_CHAIN, .localGet 6, u32 8, .i32ShrU, .i32Store8 0,
       u32 (ADDR_WOTS_CHAIN + 1), .localGet 6, .i32Store8 0,
       u32 ADDR_WOTS_CHAIN, u32 4, u32 3, .localGet 2, .localGet 4, u32 4, .i32Mul, .i32Add, .call FN_BASE2B]
      .normal { stack := [], locals := locs4, mem := m3 }
      ([.store ADDR_WOTS_CHAIN 1, .store (ADDR_WOTS_CHAIN + 1) 1] ++ base2bTrace ADDR_WOTS_CHAIN 4 3 (outPtr + 4 * p.len1)) := by
    apply step_localGet l6_3; apply step_u32; apply step_i32Shl; rw [hshl4]
    apply step_localSet (by omega)
    apply step_u32; apply step_localGet (by rw [getElem?_set!_eq (by omega)])
    apply step_u32; apply step_i32ShrU
    have ha1 : (BitVec.ofNat 32 ADDR_WOTS_CHAIN).toNat + 0 = ADDR_WOTS_CHAIN := by simp [ADDR_WOTS_CHAIN]
    have ha2 : (BitVec.ofNat 32 (ADDR_WOTS_CHAIN + 1)).toNat + 0 = ADDR_WOTS_CHAIN + 1 := by simp [ADDR_WOTS_CHAIN]
    rw [show (WasmLeak.store ADDR_WOTS_CHAIN 1) = .store ((BitVec.ofNat 32 ADDR_WOTS_CHAIN).toNat + 0) 1 by rw [ha1]]
    apply step_i32Store8 (by rw [ha1]; exact hs2a)
    apply step_u32; apply step_localGet (by rw [getElem?_set!_eq (by omega)])
    rw [show (WasmLeak.store (ADDR_WOTS_CHAIN + 1) 1) = .store ((BitVec.ofNat 32 (ADDR_WOTS_CHAIN + 1)).toNat + 0) 1 by rw [ha2]]
    apply step_i32Store8 (by rw [ha2]; exact hs2b)
    apply step_u32; apply step_u32; apply step_u32
    apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact l2_3)
    apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact l4_3)
    apply step_u32; apply step_i32Mul; apply step_i32Add
    have hout : BitVec.ofNat 32 outPtr + BitVec.ofNat 32 p.len1 * BitVec.ofNat 32 4 = BitVec.ofNat 32 (outPtr + 4 * p.len1) := by
      rw [BitVec.mul_comm, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    rw [hout]
    exact hcb2 [] locs4
  have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem } fnWotsDigits.body
      .normal { stack := [], locals := locs4, mem := m3 } (wotsDigitsTrace pid msgPtr outPtr) := by
    have h12 := steps_append hpre1 hpre2
    have h123 := steps_append h12 hloop
    have h1234 := steps_append h123 htail
    simpa [fnWotsDigits, wotsDigitsTrace, p, List.append_assoc] using h1234
  have hfrAll : MemEqOutside2 mem m3 ADDR_WOTS_CHAIN (ADDR_WOTS_CHAIN + 2) outPtr (outPtr + 4 * p.len) := by
    refine ⟨by omega, fun k hk1 hk2 h1 h2 => ?_⟩
    have e1 : mem[k]'h1 = m1[k]'(by omega) := hfr1.2 k (hk2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h1 (by omega)
    have e2 : m1[k]'(by omega) = m2b[k]'(by omega) := hfr2.2 k hk1 (by omega) (by omega)
    have e3 : m2b[k]'(by omega) = m3[k]'h2 := hfr3.2 k (hk2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) (by omega) h2
    rw [e1, e2, e3]
  refine ⟨m3, fun stk locs => steps_call_void (mod := slhDsaModule) (fIdx := FN_WOTS_DIGITS) (fn := fnWotsDigits)
    (args := [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 outPtr)])
    hfn (by rfl) (by rfl) (by rfl) (Or.inl rfl) hbody, by omega, hfrAll, ?_⟩
  intro k hk
  have hwd : Spec.wotsDigits (paramOfId pid) msg = digs ++ Spec.base2b (Spec.toByte (csumVal <<< 4) 2) 4 3 := by
    change Spec.wotsDigits p msg = _
    unfold Spec.wotsDigits
    have h1 : p.lgw = 4 := hwc.1
    have h2 : p.w = 16 := hwc.2.1
    have h3 : p.len2 = 3 := hwc.2.2.1
    rw [h1, h2, h3]; simp only [digs, hcsum_eq]
  by_cases hk1 : k < p.len1
  · have hld := hdigs1 k hk1
    rw [memLoad32LE_frame hfr3 (Or.inl (by omega)), memLoad32LE_frame hfr2 (hodisj'.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
    rw [hld]; congr 2
    simp only [hwd]
    rw [List.getElem_append_left (by omega)]
  · have hk2 : k - p.len1 < 3 := by omega
    have hld := hdigs2 (k - p.len1) hk2
    rw [show outPtr + 4 * p.len1 + 4 * (k - p.len1) = outPtr + 4 * k by omega] at hld
    rw [hld]; congr 2
    simp only [hwd]
    rw [List.getElem_append_right (by omega)]; simp [hdigs_len]

end Wasm.ProofSlhBase
