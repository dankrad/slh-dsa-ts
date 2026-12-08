import Wasm.ProofSlhBase
import Wasm.ProofStreamSha256
import Wasm.ProofStreamSha512
import Wasm.ProofStreamShake

/-!
# Verified SLH-DSA Hash Primitive & Streaming PRFmsg / Hmsg (Wasm.ProofSlhHash)

Proves:
- Part A: Concrete instantiation slhHashContract : SlhHashContract for FN_SLH_HASH
  (fnSlhHash), covering all 12 FIPS 205 parameter sets (SHAKE256, SHA2-256, SHA2-512),
  with public secret-independent WasmLeak trace and exact HashFrame.
- Part B: Abstract streaming session invariants PrfmsgStreamState and HmsgStreamState,
  complete verification of the 5 streaming exports (slh_prfmsg_init, slh_stream_update,
  slh_prfmsg_final, slh_hmsg_init, slh_hmsg_final) as both Steps and RunsExport
  theorems, plus multi-chunk fold corollaries slh_stream_updates_prfmsg and
  slh_stream_updates_hmsg.
-/

namespace Wasm.ProofSlhHash

open Wasm Wasm.Rules Wasm.ProofHelpers Wasm.PrimitivesModule
open Wasm.SlhDsaModule Wasm.SlhRules Wasm.ProofSlhBase
open Wasm.ProofStreamSha256 Wasm.ProofStreamSha512 Wasm.ProofStreamShake

/-! ## 1. Memory-Prefix Transfer (steps_mem_shrink) -/

private def LeakInBounds (n : Nat) : WasmLeak → Prop
  | .br _ => True
  | .load addr w => addr + w ≤ n
  | .store addr w => addr + w ≤ n
  | .fill dst len => dst + len ≤ n
  | .copy dst src len => src + len ≤ n ∧ dst + len ≤ n

private theorem leakInBounds_mono {n1 n2 : Nat} (hle : n1 ≤ n2) {e : WasmLeak}
    (h : LeakInBounds n1 e) : LeakInBounds n2 e := by
  cases e <;> simp only [LeakInBounds] at h ⊢ <;> omega

private structure MemPrefix (mBig mSmall : Mem) : Prop where
  size_le : mSmall.size ≤ mBig.size
  eq : ∀ i (hi : i < mSmall.size), mSmall[i]'hi = mBig[i]'(Nat.lt_of_lt_of_le hi size_le)

private theorem memLoad8_prefix {mBig mSmall : Mem} {addr : Nat} {b : BitVec 8}
    (hp : MemPrefix mBig mSmall) (hb : addr + 1 ≤ mSmall.size)
    (h : memLoad8 mBig addr = .ok b) : memLoad8 mSmall addr = .ok b := by
  unfold memLoad8 at h ⊢
  have hltS : addr < mSmall.size := by omega
  have hltB : addr < mBig.size := Nat.lt_of_lt_of_le hltS hp.size_le
  simp only [hltB, ↓reduceDIte] at h
  simp only [hltS, ↓reduceDIte]
  rw [hp.eq addr hltS]; exact h

private theorem memStore8_prefix {mBig mBig' mSmall : Mem} {addr : Nat} {b : BitVec 8}
    (hp : MemPrefix mBig mSmall) (hb : addr + 1 ≤ mSmall.size)
    (h : memStore8 mBig addr b = .ok mBig') :
    ∃ mSmall', memStore8 mSmall addr b = .ok mSmall' ∧
      mSmall'.size = mSmall.size ∧ MemPrefix mBig' mSmall' := by
  unfold memStore8 at h ⊢
  have hltS : addr < mSmall.size := by omega
  have hltB : addr < mBig.size := Nat.lt_of_lt_of_le hltS hp.size_le
  simp only [hltB, ↓reduceDIte] at h
  injection h with hEq; subst hEq
  simp only [hltS, ↓reduceDIte]
  refine ⟨mSmall.set addr b hltS, rfl, by simp, ?_⟩
  refine ⟨by simp [hp.size_le], fun i hi => ?_⟩
  have hiS : i < mSmall.size := by simpa using hi
  by_cases hia : addr = i
  · subst hia; simp
  · simp [Array.getElem_set, hia, hp.eq i hiS]

private theorem memLoad32LE_prefix {mBig mSmall : Mem} {addr : Nat} {w : BitVec 32}
    (hp : MemPrefix mBig mSmall) (hb : addr + 4 ≤ mSmall.size)
    (h : memLoad32LE mBig addr = .ok w) : memLoad32LE mSmall addr = .ok w := by
  unfold memLoad32LE at h ⊢
  have hleB : addr + 4 ≤ mBig.size := Nat.le_trans hb hp.size_le
  simp only [hleB, ↓reduceDIte] at h
  simp only [hb, ↓reduceDIte]
  rw [hp.eq addr (by omega), hp.eq (addr + 1) (by omega),
      hp.eq (addr + 2) (by omega), hp.eq (addr + 3) (by omega)]
  exact h

private theorem memPrefix_set {mBig mSmall : Mem} (addr : Nat) (b : BitVec 8)
    (hp : MemPrefix mBig mSmall) (hb : addr < mSmall.size) (hbB : addr < mBig.size) :
    MemPrefix (mBig.set addr b hbB) (mSmall.set addr b hb) := by
  refine ⟨by simp [hp.size_le], fun i hi => ?_⟩
  have hiS : i < mSmall.size := by simpa using hi
  by_cases hia : addr = i
  · subst hia; simp
  · simp [Array.getElem_set, hia, hp.eq i hiS]

private theorem memStore32LE_prefix {mBig mBig' mSmall : Mem} {addr : Nat} {w : BitVec 32}
    (hp : MemPrefix mBig mSmall) (hb : addr + 4 ≤ mSmall.size)
    (h : memStore32LE mBig addr w = .ok mBig') :
    ∃ mSmall', memStore32LE mSmall addr w = .ok mSmall' ∧
      mSmall'.size = mSmall.size ∧ MemPrefix mBig' mSmall' := by
  unfold memStore32LE at h ⊢
  have hleB : addr + 4 ≤ mBig.size := Nat.le_trans hb hp.size_le
  simp only [hleB, ↓reduceDIte] at h
  injection h with hEq; subst hEq
  simp only [hb, ↓reduceDIte]
  refine ⟨_, rfl, by simp, ?_⟩
  have p0 := memPrefix_set addr (w.truncate 8) hp (by omega) (by omega)
  have p1 := memPrefix_set (addr + 1) ((w >>> 8).truncate 8) p0 (by simp; omega) (by simp; omega)
  have p2 := memPrefix_set (addr + 2) ((w >>> 16).truncate 8) p1 (by simp; omega) (by simp; omega)
  exact memPrefix_set (addr + 3) ((w >>> 24).truncate 8) p2 (by simp; omega) (by simp; omega)

private theorem memLoad64LE_prefix {mBig mSmall : Mem} {addr : Nat} {w : BitVec 64}
    (hp : MemPrefix mBig mSmall) (hb : addr + 8 ≤ mSmall.size)
    (h : memLoad64LE mBig addr = .ok w) : memLoad64LE mSmall addr = .ok w := by
  unfold memLoad64LE at h ⊢
  have hleB : addr + 8 ≤ mBig.size := Nat.le_trans hb hp.size_le
  simp only [hleB, ↓reduceDIte] at h
  simp only [hb, ↓reduceDIte]
  rw [hp.eq addr (by omega), hp.eq (addr + 1) (by omega), hp.eq (addr + 2) (by omega),
      hp.eq (addr + 3) (by omega), hp.eq (addr + 4) (by omega), hp.eq (addr + 5) (by omega),
      hp.eq (addr + 6) (by omega), hp.eq (addr + 7) (by omega)]
  exact h

private theorem memStore64LE_prefix {mBig mBig' mSmall : Mem} {addr : Nat} {w : BitVec 64}
    (hp : MemPrefix mBig mSmall) (hb : addr + 8 ≤ mSmall.size)
    (h : memStore64LE mBig addr w = .ok mBig') :
    ∃ mSmall', memStore64LE mSmall addr w = .ok mSmall' ∧
      mSmall'.size = mSmall.size ∧ MemPrefix mBig' mSmall' := by
  unfold memStore64LE at h ⊢
  have hleB : addr + 8 ≤ mBig.size := Nat.le_trans hb hp.size_le
  simp only [hleB, ↓reduceDIte] at h
  injection h with hEq; subst hEq
  simp only [hb, ↓reduceDIte]
  refine ⟨_, rfl, by simp, ?_⟩
  have p0 := memPrefix_set addr (w.truncate 8) hp (by omega) (by omega)
  have p1 := memPrefix_set (addr + 1) ((w >>> 8).truncate 8) p0 (by simp; omega) (by simp; omega)
  have p2 := memPrefix_set (addr + 2) ((w >>> 16).truncate 8) p1 (by simp; omega) (by simp; omega)
  have p3 := memPrefix_set (addr + 3) ((w >>> 24).truncate 8) p2 (by simp; omega) (by simp; omega)
  have p4 := memPrefix_set (addr + 4) ((w >>> 32).truncate 8) p3 (by simp; omega) (by simp; omega)
  have p5 := memPrefix_set (addr + 5) ((w >>> 40).truncate 8) p4 (by simp; omega) (by simp; omega)
  have p6 := memPrefix_set (addr + 6) ((w >>> 48).truncate 8) p5 (by simp; omega) (by simp; omega)
  exact memPrefix_set (addr + 7) ((w >>> 56).truncate 8) p6 (by simp; omega) (by simp; omega)

private theorem memFill_prefix {mBig mBig' mSmall : Mem} {dst : Nat} {val : BitVec 8} {len : Nat}
    (hp : MemPrefix mBig mSmall) (hb : dst + len ≤ mSmall.size)
    (h : memFill mBig dst val len = .ok mBig') :
    ∃ mSmall', memFill mSmall dst val len = .ok mSmall' ∧
      mSmall'.size = mSmall.size ∧ MemPrefix mBig' mSmall' := by
  obtain ⟨mS', hS, szS, frS, rdS⟩ := memFill_ok (m := mSmall) (dst := dst) (b := val) (len := len) hb
  obtain ⟨mB', hB, szB, frB, rdB⟩ := memFill_ok (m := mBig) (dst := dst) (b := val) (len := len) (Nat.le_trans hb hp.size_le)
  rw [hB] at h; injection h with hEq; subst hEq
  have hszLe : mS'.size ≤ mB'.size := by have := hp.size_le; omega
  refine ⟨mS', hS, szS, hszLe, fun i hi => ?_⟩
  have hiS : i < mSmall.size := by omega
  by_cases hin : dst ≤ i ∧ i < dst + len
  · have h1 := rdS i hin.1 hin.2
    have h2 := rdB i hin.1 hin.2
    simp only [memLoad8, hi, show i < mB'.size by omega, ↓reduceDIte] at h1 h2
    injection h1 with e1; injection h2 with e2; rw [e1, e2]
  · have hout : i < dst ∨ dst + len ≤ i := by omega
    rw [← frS.2 i hout hiS, ← frB.2 i hout (Nat.lt_of_lt_of_le hiS hp.size_le)]
    exact hp.eq i hiS

private theorem readBytes_getElem_eq {m : Mem} {src len i : Nat}
    (hi : i < len) (hmem : src + i < m.size) :
    (readBytes m src len)[i]'(by simp [readBytes, hi]) = m[src + i]'hmem := by
  simp [readBytes, hmem]

private theorem memPrefix_readBytes {mBig mSmall : Mem} {src len : Nat}
    (hp : MemPrefix mBig mSmall) (hb : src + len ≤ mSmall.size) :
    readBytes mSmall src len = readBytes mBig src len := by
  unfold readBytes
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hltS : src + i < mSmall.size := by omega
  have hltB : src + i < mBig.size := Nat.lt_of_lt_of_le hltS hp.size_le
  simp only [hltS, hltB, ↓reduceDIte]
  exact hp.eq (src + i) hltS

private theorem memCopy_prefix {mBig mBig' mSmall : Mem} {dst src len : Nat}
    (hp : MemPrefix mBig mSmall) (hsrc : src + len ≤ mSmall.size) (hdst : dst + len ≤ mSmall.size)
    (h : memCopy mBig dst src len = .ok mBig') :
    ∃ mSmall', memCopy mSmall dst src len = .ok mSmall' ∧
      mSmall'.size = mSmall.size ∧ MemPrefix mBig' mSmall' := by
  obtain ⟨mS', hS, szS, frS, rdS⟩ := memCopy_ok (m := mSmall) (dst := dst) (src := src) (len := len) hsrc hdst
  obtain ⟨mB', hB, szB, frB, rdB⟩ := memCopy_ok (m := mBig) (dst := dst) (src := src) (len := len)
    (Nat.le_trans hsrc hp.size_le) (Nat.le_trans hdst hp.size_le)
  rw [hB] at h; injection h with hEq; subst hEq
  have hszLe : mS'.size ≤ mB'.size := by have := hp.size_le; omega
  refine ⟨mS', hS, szS, hszLe, fun i hi => ?_⟩
  have hiS : i < mSmall.size := by omega
  by_cases hin : dst ≤ i ∧ i < dst + len
  · have hEqRb : readBytes mS' dst len = readBytes mB' dst len := by
      rw [rdS, rdB, memPrefix_readBytes hp hsrc]
    have h1 := readBytes_getElem_eq (m := mS') (src := dst) (len := len) (i := i - dst) (by omega) (by omega)
    have h2 := readBytes_getElem_eq (m := mB') (src := dst) (len := len) (i := i - dst) (by omega) (by omega)
    have hidx : (readBytes mS' dst len)[i - dst]'(by simp [readBytes]; omega) =
                (readBytes mB' dst len)[i - dst]'(by simp [readBytes]; omega) := by
      congr 1
    rw [h1, h2] at hidx
    simpa [show dst + (i - dst) = i by omega] using hidx
  · have hout : i < dst ∨ dst + len ≤ i := by omega
    rw [← frS.2 i hout hiS, ← frB.2 i hout (Nat.lt_of_lt_of_le hiS hp.size_le)]
    exact hp.eq i hiS

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem eval_mem_shrink (mod : Module) (fuel : Nat) :
    (∀ i st mS out st' tr,
      evalInstr mod fuel i st = .ok (out, st', tr) →
      MemPrefix st.mem mS →
      (∀ e ∈ tr, LeakInBounds mS.size e) →
      ∃ mS', evalInstr mod fuel i { st with mem := mS } = .ok (out, { st' with mem := mS' }, tr) ∧
        mS'.size = mS.size ∧ MemPrefix st'.mem mS') ∧
    (∀ body st mS out st' tr,
      evalLoop mod fuel body st = .ok (out, st', tr) →
      MemPrefix st.mem mS →
      (∀ e ∈ tr, LeakInBounds mS.size e) →
      ∃ mS', evalLoop mod fuel body { st with mem := mS } = .ok (out, { st' with mem := mS' }, tr) ∧
        mS'.size = mS.size ∧ MemPrefix st'.mem mS') ∧
    (∀ is st mS out st' tr,
      evalInstrs mod fuel is st = .ok (out, st', tr) →
      MemPrefix st.mem mS →
      (∀ e ∈ tr, LeakInBounds mS.size e) →
      ∃ mS', evalInstrs mod fuel is { st with mem := mS } = .ok (out, { st' with mem := mS' }, tr) ∧
        mS'.size = mS.size ∧ MemPrefix st'.mem mS') := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i st mS out st' tr h; cases h
    · intro body st mS out st' tr h; cases h
    · intro is st mS out st' tr h; cases h
  | succ f ih =>
    rcases ih with ⟨ihI, ihL, ihIs⟩
    have hI : ∀ i st mS out st' tr,
        evalInstr mod (f + 1) i st = .ok (out, st', tr) →
        MemPrefix st.mem mS →
        (∀ e ∈ tr, LeakInBounds mS.size e) →
        ∃ mS', evalInstr mod (f + 1) i { st with mem := mS } = .ok (out, { st' with mem := mS' }, tr) ∧
          mS'.size = mS.size ∧ MemPrefix st'.mem mS' := by
      intro i st mS out st' tr h hp htr
      cases i with
      | i32Const v =>
        simp only [evalInstr] at h ⊢; injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
      | i64Const v =>
        simp only [evalInstr] at h ⊢; injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
      | drop =>
        simp only [evalInstr] at h ⊢
        cases hs : st.stack with
        | nil => rw [hs] at h; cases h
        | cons _ _ => rw [hs] at h; injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
      | localGet idx =>
        simp only [evalInstr] at h ⊢
        by_cases hlt : idx < st.locals.size
        · simp only [hlt, ↓reduceDIte] at h ⊢; injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
        · simp only [hlt, ↓reduceDIte] at h; cases h
      | localSet idx =>
        simp only [evalInstr] at h ⊢
        cases hs : st.stack with
        | nil => rw [hs] at h; cases h
        | cons v rest =>
          rw [hs] at h
          by_cases hlt : idx < st.locals.size
          · simp only [hlt] at h ⊢; injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
          · simp only [hlt] at h; cases h
      | localTee idx =>
        simp only [evalInstr] at h ⊢
        cases hs : st.stack with
        | nil => rw [hs] at h; cases h
        | cons v rest =>
          rw [hs] at h
          by_cases hlt : idx < st.locals.size
          · simp only [hlt] at h ⊢; injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
          · simp only [hlt] at h; cases h
      | br d =>
        simp only [evalInstr] at h ⊢; injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
      | ret =>
        simp only [evalInstr] at h ⊢; injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
      | brIf d =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨c, rest⟩, hpop, h⟩ := except_bind_ok h
        rw [hpop]; simp only [bind, Except.bind]
        by_cases hc : (c != 0#32) = true
        · simp only [hc, ↓reduceIte] at h ⊢; injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
        · simp only [hc] at h ⊢; injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
      | i32Eqz | i64ExtendI32U | i32WrapI64 =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨a, rest⟩, hpop, h⟩ := except_bind_ok h
        rw [hpop]; simp only [bind, Except.bind]
        injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
      | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor | i32Shl | i32ShrU | i32Rotr
      | i32Eq | i32Ne | i32LtU | i32LeU | i32GtU | i32GeU
      | i64Add | i64Sub | i64And | i64Or | i64Xor | i64Shl | i64ShrU | i64Rotl | i64Rotr =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨b, s1⟩, hpop1, h⟩ := except_bind_ok h
        obtain ⟨⟨a, rest⟩, hpop2, h⟩ := except_bind_ok h
        rw [hpop1]; simp only [bind, Except.bind]; rw [hpop2]
        injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
      | i32DivU | i32RemU =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨b, s1⟩, hpop1, h⟩ := except_bind_ok h
        obtain ⟨⟨a, rest⟩, hpop2, h⟩ := except_bind_ok h
        rw [hpop1]; simp only [bind, Except.bind]; rw [hpop2]
        by_cases hz : (b == 0#32) = true
        · simp [hz] at h
        · simp only [hz] at h ⊢; injection h with hEq; cases hEq; exact ⟨mS, rfl, rfl, hp⟩
      | i32Load off =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨base, rest⟩, hpop, h⟩ := except_bind_ok h
        obtain ⟨w, hld, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq
        have hb : base.toNat + off + 4 ≤ mS.size := htr (.load (base.toNat + off) 4) (by simp)
        rw [hpop]; simp only [bind, Except.bind]
        rw [memLoad32LE_prefix hp hb hld]; exact ⟨mS, rfl, rfl, hp⟩
      | i32Load8U off =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨base, rest⟩, hpop, h⟩ := except_bind_ok h
        obtain ⟨b, hld, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq
        have hb : base.toNat + off + 1 ≤ mS.size := htr (.load (base.toNat + off) 1) (by simp)
        rw [hpop]; simp only [bind, Except.bind]
        rw [memLoad8_prefix hp hb hld]; exact ⟨mS, rfl, rfl, hp⟩
      | i64Load off =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨base, rest⟩, hpop, h⟩ := except_bind_ok h
        obtain ⟨w, hld, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq
        have hb : base.toNat + off + 8 ≤ mS.size := htr (.load (base.toNat + off) 8) (by simp)
        rw [hpop]; simp only [bind, Except.bind]
        rw [memLoad64LE_prefix hp hb hld]; exact ⟨mS, rfl, rfl, hp⟩
      | i32Store off =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨v, s1⟩, hpop1, h⟩ := except_bind_ok h
        obtain ⟨⟨base, rest⟩, hpop2, h⟩ := except_bind_ok h
        obtain ⟨mem', hst, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq
        have hb : base.toNat + off + 4 ≤ mS.size := htr (.store (base.toNat + off) 4) (by simp)
        obtain ⟨mS', hstS, szS, hp'⟩ := memStore32LE_prefix hp hb hst
        rw [hpop1]; simp only [bind, Except.bind]; rw [hpop2]; dsimp only
        rw [hstS]; exact ⟨mS', rfl, szS, hp'⟩
      | i32Store8 off =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨v, s1⟩, hpop1, h⟩ := except_bind_ok h
        obtain ⟨⟨base, rest⟩, hpop2, h⟩ := except_bind_ok h
        obtain ⟨mem', hst, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq
        have hb : base.toNat + off + 1 ≤ mS.size := htr (.store (base.toNat + off) 1) (by simp)
        obtain ⟨mS', hstS, szS, hp'⟩ := memStore8_prefix hp hb hst
        rw [hpop1]; simp only [bind, Except.bind]; rw [hpop2]; dsimp only
        rw [hstS]; exact ⟨mS', rfl, szS, hp'⟩
      | i64Store off =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨v, s1⟩, hpop1, h⟩ := except_bind_ok h
        obtain ⟨⟨base, rest⟩, hpop2, h⟩ := except_bind_ok h
        obtain ⟨mem', hst, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq
        have hb : base.toNat + off + 8 ≤ mS.size := htr (.store (base.toNat + off) 8) (by simp)
        obtain ⟨mS', hstS, szS, hp'⟩ := memStore64LE_prefix hp hb hst
        rw [hpop1]; simp only [bind, Except.bind]; rw [hpop2]; dsimp only
        rw [hstS]; exact ⟨mS', rfl, szS, hp'⟩
      | memoryFill =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨len, s1⟩, hpop1, h⟩ := except_bind_ok h
        obtain ⟨⟨val, s2⟩, hpop2, h⟩ := except_bind_ok h
        obtain ⟨⟨dst, rest⟩, hpop3, h⟩ := except_bind_ok h
        obtain ⟨mem', hst, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq
        have hb : dst.toNat + len.toNat ≤ mS.size := htr (.fill dst.toNat len.toNat) (by simp)
        obtain ⟨mS', hstS, szS, hp'⟩ := memFill_prefix hp hb hst
        rw [hpop1]; simp only [bind, Except.bind]; rw [hpop2]; dsimp only; rw [hpop3]; dsimp only
        rw [hstS]; exact ⟨mS', rfl, szS, hp'⟩
      | memoryCopy =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨len, s1⟩, hpop1, h⟩ := except_bind_ok h
        obtain ⟨⟨src, s2⟩, hpop2, h⟩ := except_bind_ok h
        obtain ⟨⟨dst, rest⟩, hpop3, h⟩ := except_bind_ok h
        obtain ⟨mem', hst, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq
        have hb : src.toNat + len.toNat ≤ mS.size ∧ dst.toNat + len.toNat ≤ mS.size :=
          htr (.copy dst.toNat src.toNat len.toNat) (by simp)
        obtain ⟨mS', hstS, szS, hp'⟩ := memCopy_prefix hp hb.1 hb.2 hst
        rw [hpop1]; simp only [bind, Except.bind]; rw [hpop2]; dsimp only; rw [hpop3]; dsimp only
        rw [hstS]; exact ⟨mS', rfl, szS, hp'⟩
      | block body =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨o1, s1, t1⟩, he, h⟩ := except_bind_ok h
        have htr1 : ∀ e ∈ t1, LeakInBounds mS.size e := by
          cases o1 with
          | normal | returning => injection h with hEq; cases hEq; exact htr
          | branch d => cases d <;> (injection h with hEq; cases hEq; exact htr)
        obtain ⟨mS', hS, szS, hp'⟩ := ihIs body st mS o1 s1 t1 he hp htr1
        rw [hS]; simp only [bind, Except.bind]
        cases o1 with
        | normal | returning => injection h with hEq; cases hEq; exact ⟨mS', rfl, szS, hp'⟩
        | branch d => cases d <;> (injection h with hEq; cases hEq; exact ⟨mS', rfl, szS, hp'⟩)
      | loop body =>
        simp only [evalInstr] at h ⊢
        exact ihL body st mS out st' tr h hp htr
      | ifElse tb eb =>
        simp only [evalInstr] at h ⊢
        obtain ⟨⟨cv, rest⟩, hpop, h⟩ := except_bind_ok h
        obtain ⟨⟨o1, s1, t1⟩, he, h⟩ := except_bind_ok h
        have htr1 : ∀ e ∈ t1, LeakInBounds mS.size e := by
          cases o1 with
          | normal | returning =>
            injection h with hEq; cases hEq; intro e hm; exact htr e (List.mem_cons_of_mem _ hm)
          | branch d =>
            cases d <;> (injection h with hEq; cases hEq; intro e hm; exact htr e (List.mem_cons_of_mem _ hm))
        obtain ⟨mS', hS, szS, hp'⟩ := ihIs _ { st with stack := rest } mS o1 s1 t1 he hp htr1
        rw [hpop]; simp only [bind, Except.bind]
        have hS' : evalInstrs mod f (if (cv != 0#32) = true then tb else eb) { stack := rest, locals := st.locals, mem := mS } =
            .ok (o1, { s1 with mem := mS' }, t1) := hS
        rw [hS']
        cases o1 with
        | normal | returning => injection h with hEq; cases hEq; exact ⟨mS', rfl, szS, hp'⟩
        | branch d => cases d <;> (injection h with hEq; cases hEq; exact ⟨mS', rfl, szS, hp'⟩)
      | call fnIdx =>
        simp only [evalInstr] at h ⊢
        cases hfn : mod.funcs[fnIdx]? with
        | none => rw [hfn] at h; cases h
        | some fn =>
          rw [hfn] at h; dsimp only at h ⊢
          obtain ⟨⟨args, rest⟩, hpop, h⟩ := except_bind_ok h
          rw [hpop]; simp only [bind, Except.bind]
          by_cases hty : (!checkArgTypes args fn.params) = true
          · simp [hty] at h
          · simp only [hty] at h ⊢
            let cLocs := (args ++ fn.locals.map defaultVal).toArray
            obtain ⟨⟨o1, s1, t1⟩, he, h⟩ := except_bind_ok h
            have htr1 : ∀ e ∈ t1, LeakInBounds mS.size e := by
              cases o1 with
              | branch _ => cases h
              | normal | returning =>
                obtain ⟨⟨rvals, _⟩, hpr, h⟩ := except_bind_ok h
                by_cases hrt : (!checkArgTypes rvals fn.results) = true
                · simp [hrt] at h
                · simp only [hrt] at h; injection h with hEq; cases hEq; exact htr
            obtain ⟨mS', hS, szS, hp'⟩ := ihIs fn.body { stack := [], locals := cLocs, mem := st.mem } mS o1 s1 t1 he hp htr1
            rw [hS]; dsimp only
            cases o1 with
            | branch _ => cases h
            | normal | returning =>
              obtain ⟨⟨rvals, rrest⟩, hpr, h⟩ := except_bind_ok h
              dsimp only; rw [hpr]; dsimp only
              by_cases hrt : (!checkArgTypes rvals fn.results) = true
              · simp [hrt] at h
              · simp only [hrt] at h ⊢
                injection h with hEq; cases hEq; exact ⟨mS', by simp, szS, hp'⟩
    have hL : ∀ body st mS out st' tr,
        evalLoop mod (f + 1) body st = .ok (out, st', tr) →
        MemPrefix st.mem mS →
        (∀ e ∈ tr, LeakInBounds mS.size e) →
        ∃ mS', evalLoop mod (f + 1) body { st with mem := mS } = .ok (out, { st' with mem := mS' }, tr) ∧
          mS'.size = mS.size ∧ MemPrefix st'.mem mS' := by
      intro body st mS out st' tr h hp htr
      simp only [evalLoop] at h ⊢
      obtain ⟨⟨o1, s1, t1⟩, he, h⟩ := except_bind_ok h
      cases o1 with
      | normal =>
        injection h with hEq; cases hEq
        obtain ⟨mS', hS, szS, hp'⟩ := ihIs body st mS .normal s1 t1 he hp htr
        rw [hS]; exact ⟨mS', rfl, szS, hp'⟩
      | returning =>
        injection h with hEq; cases hEq
        obtain ⟨mS', hS, szS, hp'⟩ := ihIs body st mS .returning s1 t1 he hp htr
        rw [hS]; exact ⟨mS', rfl, szS, hp'⟩
      | branch d =>
        cases d with
        | zero =>
          obtain ⟨⟨o2, s2, t2⟩, he2, h⟩ := except_bind_ok h
          injection h with hEq; cases hEq
          have htr1 : ∀ e ∈ t1, LeakInBounds mS.size e := fun e hm => htr e (List.mem_append_left t2 hm)
          obtain ⟨mS1, hS1, sz1, hp1⟩ := ihIs body st mS (.branch 0) s1 t1 he hp htr1
          have htr2 : ∀ e ∈ t2, LeakInBounds mS1.size e := fun e hm => by
            rw [sz1]; exact htr e (List.mem_append_right t1 hm)
          obtain ⟨mS2, hS2, sz2, hp2⟩ := ihL body s1 mS1 o2 s2 t2 he2 hp1 htr2
          rw [hS1]; simp only [bind, Except.bind]; rw [hS2]
          exact ⟨mS2, rfl, by omega, hp2⟩
        | succ d' =>
          injection h with hEq; cases hEq
          obtain ⟨mS', hS, szS, hp'⟩ := ihIs body st mS (.branch (d' + 1)) s1 t1 he hp htr
          rw [hS]; exact ⟨mS', rfl, szS, hp'⟩
    have hIs : ∀ is st mS out st' tr,
        evalInstrs mod (f + 1) is st = .ok (out, st', tr) →
        MemPrefix st.mem mS →
        (∀ e ∈ tr, LeakInBounds mS.size e) →
        ∃ mS', evalInstrs mod (f + 1) is { st with mem := mS } = .ok (out, { st' with mem := mS' }, tr) ∧
          mS'.size = mS.size ∧ MemPrefix st'.mem mS' := by
      intro is st mS out st' tr h hp htr
      cases is with
      | nil =>
        simp only [evalInstrs] at h ⊢
        injection h with hEq; cases hEq
        exact ⟨mS, rfl, rfl, hp⟩
      | cons i rest =>
        simp only [evalInstrs] at h ⊢
        obtain ⟨⟨o1, s1, t1⟩, he1, h⟩ := except_bind_ok h
        cases o1 with
        | normal =>
          obtain ⟨⟨o2, s2, t2⟩, he2, h⟩ := except_bind_ok h
          injection h with hEq; cases hEq
          have htr1 : ∀ e ∈ t1, LeakInBounds mS.size e := fun e hm => htr e (List.mem_append_left t2 hm)
          obtain ⟨mS1, hS1, sz1, hp1⟩ := ihI i st mS .normal s1 t1 he1 hp htr1
          have htr2 : ∀ e ∈ t2, LeakInBounds mS1.size e := fun e hm => by
            rw [sz1]; exact htr e (List.mem_append_right t1 hm)
          obtain ⟨mS2, hS2, sz2, hp2⟩ := ihIs rest s1 mS1 o2 s2 t2 he2 hp1 htr2
          rw [hS1]; simp only [bind, Except.bind]; rw [hS2]
          exact ⟨mS2, rfl, by omega, hp2⟩
        | branch d =>
          injection h with hEq; cases hEq
          obtain ⟨mS', hS, szS, hp'⟩ := ihI i st mS (.branch d) s1 t1 he1 hp htr
          rw [hS]; exact ⟨mS', rfl, szS, hp'⟩
        | returning =>
          injection h with hEq; cases hEq
          obtain ⟨mS', hS, szS, hp'⟩ := ihI i st mS .returning s1 t1 he1 hp htr
          rw [hS]; exact ⟨mS', rfl, szS, hp'⟩
    exact ⟨hI, hL, hIs⟩

private theorem steps_mem_shrink {mod st is out st' tr} {mS : Mem}
    (h : Steps mod st is out st' tr)
    (hp : MemPrefix st.mem mS)
    (htr : ∀ e ∈ tr, LeakInBounds mS.size e) :
    ∃ mS', Steps mod { st with mem := mS } is out { st' with mem := mS' } tr ∧
      mS'.size = mS.size ∧ MemPrefix st'.mem mS' := by
  rcases h with ⟨fuel, he⟩
  obtain ⟨mS', heS, szS, hp'⟩ := (eval_mem_shrink mod fuel).2.2 is st mS out st' tr he hp htr
  exact ⟨mS', ⟨fuel, heS⟩, szS, hp'⟩

private def LeakDisjoint (k : Nat) : WasmLeak → Prop
  | .br _ => True
  | .load _ _ => True
  | .store addr w => k < addr ∨ addr + w ≤ k
  | .fill dst len => k < dst ∨ dst + len ≤ k
  | .copy dst _ len => k < dst ∨ dst + len ≤ k

private theorem memStore8_frame_pt {m m' : Mem} {addr k : Nat} {b : BitVec 8}
    (h : memStore8 m addr b = .ok m') (hd : k < addr ∨ addr + 1 ≤ k) :
    m'.size = m.size ∧ ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2 := by
  unfold memStore8 at h
  split at h
  · injection h with hEq; subst hEq
    refine ⟨by simp, fun h1 h2 => ?_⟩
    simp [Array.getElem_set, show addr ≠ k by omega]
  · cases h

private theorem memStore32LE_frame_pt {m m' : Mem} {addr k : Nat} {w : BitVec 32}
    (h : memStore32LE m addr w = .ok m') (hd : k < addr ∨ addr + 4 ≤ k) :
    m'.size = m.size ∧ ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2 := by
  unfold memStore32LE at h
  split at h
  · injection h with hEq; subst hEq
    refine ⟨by simp, fun h1 h2 => ?_⟩
    simp [Array.getElem_set, show addr ≠ k by omega, show addr + 1 ≠ k by omega,
          show addr + 2 ≠ k by omega, show addr + 3 ≠ k by omega]
  · cases h

private theorem memStore64LE_frame_pt {m m' : Mem} {addr k : Nat} {w : BitVec 64}
    (h : memStore64LE m addr w = .ok m') (hd : k < addr ∨ addr + 8 ≤ k) :
    m'.size = m.size ∧ ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2 := by
  unfold memStore64LE at h
  split at h
  · injection h with hEq; subst hEq
    refine ⟨by simp, fun h1 h2 => ?_⟩
    simp [Array.getElem_set, show addr ≠ k by omega, show addr + 1 ≠ k by omega,
          show addr + 2 ≠ k by omega, show addr + 3 ≠ k by omega,
          show addr + 4 ≠ k by omega, show addr + 5 ≠ k by omega,
          show addr + 6 ≠ k by omega, show addr + 7 ≠ k by omega]
  · cases h

private theorem memFill_frame_pt {m m' : Mem} {dst len k : Nat} {val : BitVec 8}
    (h : memFill m dst val len = .ok m') (hd : k < dst ∨ dst + len ≤ k) :
    m'.size = m.size ∧ ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2 := by
  by_cases hb : dst + len ≤ m.size
  · obtain ⟨m1, h1, sz1, fr1, _⟩ := memFill_ok (m := m) (dst := dst) (b := val) (len := len) hb
    rw [h1] at h; injection h with hEq; subst hEq
    exact ⟨sz1, fun h1 h2 => fr1.2 k hd h1 h2⟩
  · unfold memFill at h; simp [hb] at h

private theorem memCopy_frame_pt {m m' : Mem} {dst src len k : Nat}
    (h : memCopy m dst src len = .ok m') (hd : k < dst ∨ dst + len ≤ k) :
    m'.size = m.size ∧ ∀ (h1 : k < m.size) (h2 : k < m'.size), m[k]'h1 = m'[k]'h2 := by
  by_cases hb : src + len ≤ m.size ∧ dst + len ≤ m.size
  · obtain ⟨m1, h1, sz1, fr1, _⟩ := memCopy_ok (m := m) (dst := dst) (src := src) (len := len) hb.1 hb.2
    rw [h1] at h; injection h with hEq; subst hEq
    exact ⟨sz1, fun h1 h2 => fr1.2 k hd h1 h2⟩
  · unfold memCopy at h
    have : ¬(src + len ≤ m.size) ∨ ¬(dst + len ≤ m.size) := by omega
    rcases this with h1 | h2
    · simp [h1] at h
    · simp [h2] at h

private theorem eval_mem_frame_pt (mod : Module) (fuel : Nat) (k : Nat) :
    (∀ i st out st' tr,
      evalInstr mod fuel i st = .ok (out, st', tr) →
      (∀ e ∈ tr, LeakDisjoint k e) →
      st'.mem.size = st.mem.size ∧ ∀ (h1 : k < st.mem.size) (h2 : k < st'.mem.size), st.mem[k]'h1 = st'.mem[k]'h2) ∧
    (∀ body st out st' tr,
      evalLoop mod fuel body st = .ok (out, st', tr) →
      (∀ e ∈ tr, LeakDisjoint k e) →
      st'.mem.size = st.mem.size ∧ ∀ (h1 : k < st.mem.size) (h2 : k < st'.mem.size), st.mem[k]'h1 = st'.mem[k]'h2) ∧
    (∀ is st out st' tr,
      evalInstrs mod fuel is st = .ok (out, st', tr) →
      (∀ e ∈ tr, LeakDisjoint k e) →
      st'.mem.size = st.mem.size ∧ ∀ (h1 : k < st.mem.size) (h2 : k < st'.mem.size), st.mem[k]'h1 = st'.mem[k]'h2) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h
  | succ f ih =>
    rcases ih with ⟨ihI, ihL, ihIs⟩
    have hI : ∀ i st out st' tr,
        evalInstr mod (f + 1) i st = .ok (out, st', tr) →
        (∀ e ∈ tr, LeakDisjoint k e) →
        st'.mem.size = st.mem.size ∧ ∀ (h1 : k < st.mem.size) (h2 : k < st'.mem.size), st.mem[k]'h1 = st'.mem[k]'h2 := by
      intro i st out st' tr h htr
      cases i with
      | i32Const _ | i64Const _ | br _ | ret =>
        simp only [evalInstr] at h; injection h with hEq; cases hEq; exact ⟨rfl, fun _ _ => rfl⟩
      | drop =>
        simp only [evalInstr] at h
        cases hs : st.stack with
        | nil => rw [hs] at h; cases h
        | cons _ _ => rw [hs] at h; injection h with hEq; cases hEq; exact ⟨rfl, fun _ _ => rfl⟩
      | localGet idx =>
        simp only [evalInstr] at h
        by_cases hlt : idx < st.locals.size
        · simp only [hlt, ↓reduceDIte] at h; injection h with hEq; cases hEq; exact ⟨rfl, fun _ _ => rfl⟩
        · simp only [hlt, ↓reduceDIte] at h; cases h
      | localSet idx | localTee idx =>
        simp only [evalInstr] at h
        cases hs : st.stack with
        | nil => rw [hs] at h; cases h
        | cons _ _ =>
          rw [hs] at h
          by_cases hlt : idx < st.locals.size
          · simp only [hlt] at h; injection h with hEq; cases hEq; exact ⟨rfl, fun _ _ => rfl⟩
          · simp only [hlt] at h; cases h
      | brIf _ =>
        simp only [evalInstr] at h
        obtain ⟨⟨c, rest⟩, _, h⟩ := except_bind_ok h
        by_cases hc : (c != 0#32) = true
        · simp only [hc, ↓reduceIte] at h; injection h with hEq; cases hEq; exact ⟨rfl, fun _ _ => rfl⟩
        · simp only [hc] at h; injection h with hEq; cases hEq; exact ⟨rfl, fun _ _ => rfl⟩
      | i32Eqz | i64ExtendI32U | i32WrapI64 =>
        simp only [evalInstr] at h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq; exact ⟨rfl, fun _ _ => rfl⟩
      | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor | i32Shl | i32ShrU | i32Rotr
      | i32Eq | i32Ne | i32LtU | i32LeU | i32GtU | i32GeU
      | i64Add | i64Sub | i64And | i64Or | i64Xor | i64Shl | i64ShrU | i64Rotl | i64Rotr =>
        simp only [evalInstr] at h
        obtain ⟨_, _, h⟩ := except_bind_ok h; obtain ⟨_, _, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq; exact ⟨rfl, fun _ _ => rfl⟩
      | i32DivU | i32RemU =>
        simp only [evalInstr] at h
        obtain ⟨⟨b, _⟩, _, h⟩ := except_bind_ok h; obtain ⟨_, _, h⟩ := except_bind_ok h
        by_cases hz : (b == 0#32) = true
        · simp [hz] at h
        · simp only [hz] at h; injection h with hEq; cases hEq; exact ⟨rfl, fun _ _ => rfl⟩
      | i32Load _ | i32Load8U _ | i64Load _ =>
        simp only [evalInstr] at h
        obtain ⟨_, _, h⟩ := except_bind_ok h; obtain ⟨_, _, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq; exact ⟨rfl, fun _ _ => rfl⟩
      | i32Store off =>
        simp only [evalInstr] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok h; obtain ⟨⟨base, _⟩, _, h⟩ := except_bind_ok h
        obtain ⟨_, hst, h⟩ := except_bind_ok h; injection h with hEq; cases hEq
        exact memStore32LE_frame_pt hst (htr (.store (base.toNat + off) 4) (by simp))
      | i32Store8 off =>
        simp only [evalInstr] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok h; obtain ⟨⟨base, _⟩, _, h⟩ := except_bind_ok h
        obtain ⟨_, hst, h⟩ := except_bind_ok h; injection h with hEq; cases hEq
        exact memStore8_frame_pt hst (htr (.store (base.toNat + off) 1) (by simp))
      | i64Store off =>
        simp only [evalInstr] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok h; obtain ⟨⟨base, _⟩, _, h⟩ := except_bind_ok h
        obtain ⟨_, hst, h⟩ := except_bind_ok h; injection h with hEq; cases hEq
        exact memStore64LE_frame_pt hst (htr (.store (base.toNat + off) 8) (by simp))
      | memoryFill =>
        simp only [evalInstr] at h
        obtain ⟨⟨len, _⟩, _, h⟩ := except_bind_ok h; obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok h
        obtain ⟨⟨dst, _⟩, _, h⟩ := except_bind_ok h; obtain ⟨_, hst, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq
        exact memFill_frame_pt hst (htr (.fill dst.toNat len.toNat) (by simp))
      | memoryCopy =>
        simp only [evalInstr] at h
        obtain ⟨⟨len, _⟩, _, h⟩ := except_bind_ok h; obtain ⟨⟨src, _⟩, _, h⟩ := except_bind_ok h
        obtain ⟨⟨dst, _⟩, _, h⟩ := except_bind_ok h; obtain ⟨_, hst, h⟩ := except_bind_ok h
        injection h with hEq; cases hEq
        exact memCopy_frame_pt hst (htr (.copy dst.toNat src.toNat len.toNat) (by simp))
      | block body =>
        simp only [evalInstr] at h
        obtain ⟨⟨o1, s1, t1⟩, he, h⟩ := except_bind_ok h
        cases o1 with
        | normal | returning => injection h with hEq; cases hEq; exact ihIs body st _ s1 t1 he htr
        | branch d => cases d <;> (injection h with hEq; cases hEq; exact ihIs body st _ s1 t1 he htr)
      | loop body => exact ihL body st out st' tr h htr
      | ifElse tb eb =>
        simp only [evalInstr] at h
        obtain ⟨⟨cv, rest⟩, _, h⟩ := except_bind_ok h
        obtain ⟨⟨o1, s1, t1⟩, he, h⟩ := except_bind_ok h
        have htr1 : ∀ e ∈ t1, LeakDisjoint k e := by
          cases o1 with
          | normal | returning => injection h with hEq; cases hEq; intro e hm; exact htr e (List.mem_cons_of_mem _ hm)
          | branch d => cases d <;> (injection h with hEq; cases hEq; intro e hm; exact htr e (List.mem_cons_of_mem _ hm))
        have hr := ihIs _ { st with stack := rest } o1 s1 t1 he htr1
        cases o1 with
        | normal | returning => injection h with hEq; cases hEq; exact hr
        | branch d => cases d <;> (injection h with hEq; cases hEq; exact hr)
      | call fnIdx =>
        simp only [evalInstr] at h
        cases hfn : mod.funcs[fnIdx]? with
        | none => rw [hfn] at h; cases h
        | some fn =>
          rw [hfn] at h; dsimp only at h
          obtain ⟨⟨args, rest⟩, _, h⟩ := except_bind_ok h
          by_cases hty : (!checkArgTypes args fn.params) = true
          · simp [hty] at h
          · simp only [hty] at h
            obtain ⟨⟨o1, s1, t1⟩, he, h⟩ := except_bind_ok h
            cases o1 with
            | branch _ => cases h
            | normal | returning =>
              obtain ⟨⟨rvals, _⟩, _, h⟩ := except_bind_ok h
              by_cases hrt : (!checkArgTypes rvals fn.results) = true
              · simp [hrt] at h
              · simp only [hrt] at h; injection h with hEq; cases hEq
                exact ihIs fn.body { stack := [], locals := (args ++ fn.locals.map defaultVal).toArray, mem := st.mem } _ s1 tr he htr
    have hL : ∀ body st out st' tr,
        evalLoop mod (f + 1) body st = .ok (out, st', tr) →
        (∀ e ∈ tr, LeakDisjoint k e) →
        st'.mem.size = st.mem.size ∧ ∀ (h1 : k < st.mem.size) (h2 : k < st'.mem.size), st.mem[k]'h1 = st'.mem[k]'h2 := by
      intro body st out st' tr h htr
      simp only [evalLoop] at h
      obtain ⟨⟨o1, s1, t1⟩, he, h⟩ := except_bind_ok h
      cases o1 with
      | normal | returning => injection h with hEq; cases hEq; exact ihIs body st _ s1 t1 he htr
      | branch d =>
        cases d with
        | zero =>
          obtain ⟨⟨o2, s2, t2⟩, he2, h⟩ := except_bind_ok h; injection h with hEq; cases hEq
          have r1 := ihIs body st (.branch 0) s1 t1 he (fun e hm => htr e (List.mem_append_left t2 hm))
          have r2 := ihL body s1 o2 s2 t2 he2 (fun e hm => htr e (List.mem_append_right t1 hm))
          have hsz1 := r1.1; have hsz2 := r2.1
          exact ⟨by dsimp only; omega, fun h1 h2 => (r1.2 h1 (by omega)).trans (r2.2 (by omega) (by simpa using h2))⟩
        | succ d' => injection h with hEq; cases hEq; exact ihIs body st (.branch (d' + 1)) s1 t1 he htr
    have hIs : ∀ is st out st' tr,
        evalInstrs mod (f + 1) is st = .ok (out, st', tr) →
        (∀ e ∈ tr, LeakDisjoint k e) →
        st'.mem.size = st.mem.size ∧ ∀ (h1 : k < st.mem.size) (h2 : k < st'.mem.size), st.mem[k]'h1 = st'.mem[k]'h2 := by
      intro is st out st' tr h htr
      cases is with
      | nil => simp only [evalInstrs] at h; injection h with hEq; cases hEq; exact ⟨rfl, fun _ _ => rfl⟩
      | cons i rest =>
        simp only [evalInstrs] at h
        obtain ⟨⟨o1, s1, t1⟩, he1, h⟩ := except_bind_ok h
        cases o1 with
        | normal =>
          obtain ⟨⟨o2, s2, t2⟩, he2, h⟩ := except_bind_ok h; injection h with hEq; cases hEq
          have r1 := ihI i st .normal s1 t1 he1 (fun e hm => htr e (List.mem_append_left t2 hm))
          have r2 := ihIs rest s1 o2 s2 t2 he2 (fun e hm => htr e (List.mem_append_right t1 hm))
          have hsz1 := r1.1; have hsz2 := r2.1
          exact ⟨by dsimp only; omega, fun h1 h2 => (r1.2 h1 (by omega)).trans (r2.2 (by omega) (by simpa using h2))⟩
        | branch d => injection h with hEq; cases hEq; exact ihI i st (.branch d) s1 t1 he1 htr
        | returning => injection h with hEq; cases hEq; exact ihI i st .returning s1 t1 he1 htr
    exact ⟨hI, hL, hIs⟩

private theorem steps_mem_frame_pt {mod st is out st' tr} {k : Nat}
    (h : Steps mod st is out st' tr) (htr : ∀ e ∈ tr, LeakDisjoint k e) :
    st'.mem.size = st.mem.size ∧ ∀ (h1 : k < st.mem.size) (h2 : k < st'.mem.size), st.mem[k]'h1 = st'.mem[k]'h2 := by
  rcases h with ⟨fuel, he⟩
  exact (eval_mem_frame_pt mod fuel k).2.2 is st out st' tr he htr

private def padMem262144 (m : Mem) : Mem :=
  m ++ Array.replicate (262144 - m.size) 0#8

private theorem padMem262144_size (m : Mem) : 262144 ≤ (padMem262144 m).size := by
  unfold padMem262144; simp; omega

private theorem padMem262144_prefix (m : Mem) : MemPrefix (padMem262144 m) m := by
  refine ⟨by unfold padMem262144; simp, fun i hi => ?_⟩
  unfold padMem262144
  exact (Array.getElem_append_left hi).symm

private theorem memPrefix_memEqOutside2 {mBig mBig' mSmall mSmall' : Mem}
    {lo1 hi1 lo2 hi2 : Nat}
    (hp0 : MemPrefix mBig mSmall) (hp1 : MemPrefix mBig' mSmall')
    (hsz : mSmall'.size = mSmall.size)
    (hfr : MemEqOutside2 mBig mBig' lo1 hi1 lo2 hi2) :
    MemEqOutside2 mSmall mSmall' lo1 hi1 lo2 hi2 := by
  refine ⟨hsz.symm, fun k hk1 hk2 hlt1 hlt2 => ?_⟩
  have hltB1 : k < mBig.size := Nat.lt_of_lt_of_le hlt1 hp0.size_le
  have hltB2 : k < mBig'.size := Nat.lt_of_lt_of_le hlt2 hp1.size_le
  rw [hp0.eq k hlt1, hp1.eq k hlt2]
  exact hfr.2 k hk1 hk2 hltB1 hltB2

private theorem padMem262144_slhConstantsOK {m : Mem} (hc : SlhConstantsOK m) :
    SlhConstantsOK (padMem262144 m) := by
  have hp := padMem262144_prefix m
  have hio : IO_END ≤ m.size := hc.2.1
  have h32 : ∀ a v, a + 4 ≤ IO_END → memLoad32LE m a = .ok v → memLoad32LE (padMem262144 m) a = .ok v := by
    intro a v ha hm
    unfold memLoad32LE at hm ⊢
    have h1 : a + 4 ≤ m.size := by omega
    have h2 : a + 4 ≤ (padMem262144 m).size := Nat.le_trans h1 hp.size_le
    simp only [h1, ↓reduceDIte] at hm
    simp only [h2, ↓reduceDIte]
    rw [← hp.eq a (by omega), ← hp.eq (a + 1) (by omega),
        ← hp.eq (a + 2) (by omega), ← hp.eq (a + 3) (by omega)]
    exact hm
  have h64 : ∀ a v, a + 8 ≤ IO_END → memLoad64LE m a = .ok v → memLoad64LE (padMem262144 m) a = .ok v := by
    intro a v ha hm
    unfold memLoad64LE at hm ⊢
    have h1 : a + 8 ≤ m.size := by omega
    have h2 : a + 8 ≤ (padMem262144 m).size := Nat.le_trans h1 hp.size_le
    simp only [h1, ↓reduceDIte] at hm
    simp only [h2, ↓reduceDIte]
    rw [← hp.eq a (by omega), ← hp.eq (a + 1) (by omega), ← hp.eq (a + 2) (by omega),
        ← hp.eq (a + 3) (by omega), ← hp.eq (a + 4) (by omega), ← hp.eq (a + 5) (by omega),
        ← hp.eq (a + 6) (by omega), ← hp.eq (a + 7) (by omega)]
    exact hm
  have h8 : ∀ a v, a + 1 ≤ IO_END → memLoad8 m a = .ok v → memLoad8 (padMem262144 m) a = .ok v := by
    intro a v ha hm
    unfold memLoad8 at hm ⊢
    have h1 : a < m.size := by omega
    have h2 : a < (padMem262144 m).size := Nat.lt_of_lt_of_le h1 hp.size_le
    simp only [h1, ↓reduceDIte] at hm
    simp only [h2, ↓reduceDIte]
    rw [← hp.eq a h1]; exact hm
  have hc0 : ConstantsOK (padMem262144 m) := by
    rcases hc.1 with ⟨hsz0, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨Nat.le_trans hsz0 hp.size_le,
      fun i hi => h32 _ _ (by simp [ADDR_H256, IO_END]; omega) (h1 i hi),
      fun i hi => h32 _ _ (by simp [ADDR_K256, IO_END]; omega) (h2 i hi),
      fun i hi => h64 _ _ (by simp [ADDR_H512, IO_END]; omega) (h3 i hi),
      fun i hi => h64 _ _ (by simp [ADDR_K512, IO_END]; omega) (h4 i hi),
      fun i hi => h64 _ _ (by simp [ADDR_KECCAK_RC, IO_END]; omega) (h5 i hi),
      fun i hi => h8 _ _ (by simp [ADDR_KECCAK_ROT, IO_END]; omega) (h6 i hi),
      fun i hi => h8 _ _ (by simp [ADDR_KECCAK_PI_SRC, IO_END]; omega) (h7 i hi)⟩
  refine ⟨hc0, Nat.le_trans hio hp.size_le, fun pid hpid => ?_⟩
  have hr := hc.2.2 pid hpid
  have hbase : ADDR_PARAMS + pid * PARAM_STRIDE + 80 ≤ IO_END := by
    simp [ADDR_PARAMS, PARAM_STRIDE, IO_END]; omega
  unfold ParamRowAt at hr ⊢; dsimp only at hr ⊢
  exact ⟨
    h32 _ _ (by simp [P_OFF_FAMILY]; omega) hr.1,
    h32 _ _ (by simp [P_OFF_N]; omega) hr.2.1,
    h32 _ _ (by simp [P_OFF_H]; omega) hr.2.2.1,
    h32 _ _ (by simp [P_OFF_D]; omega) hr.2.2.2.1,
    h32 _ _ (by simp [P_OFF_HP]; omega) hr.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_A]; omega) hr.2.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_K]; omega) hr.2.2.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_M]; omega) hr.2.2.2.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_LEN1]; omega) hr.2.2.2.2.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_LEN]; omega) hr.2.2.2.2.2.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_MD_BYTES]; omega) hr.2.2.2.2.2.2.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_TREE_BYTES]; omega) hr.2.2.2.2.2.2.2.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_LEAF_BYTES]; omega) hr.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_SIG_BYTES]; omega) hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h64 _ _ (by simp [P_OFF_TREE_MASK]; omega) hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_FORS_SIG_BYTES]; omega) hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_XMSS_SIG_BYTES]; omega) hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h32 _ _ (by simp [P_OFF_LEAF_MASK]; omega) hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem wasmForTraceFrom_inBounds {n rem bound : Nat} {f : Nat → List WasmLeak}
    (hrem : rem ≤ n) (hf : ∀ k < n, ∀ e ∈ f k, LeakInBounds bound e) :
    ∀ e ∈ wasmForTraceFrom n f rem, LeakInBounds bound e := by
  induction rem with
  | zero =>
    intro e he; simp only [wasmForTraceFrom, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [he]; trivial
  | succ r ih =>
    intro e he
    simp only [wasmForTraceFrom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | h1) | h2
    · trivial
    · exact hf (n - (r + 1)) (by omega) e h1
    · exact ih (by omega) e h2

private theorem wasmForTrace_inBounds {n bound : Nat} {f : Nat → List WasmLeak}
    (hf : ∀ k < n, ∀ e ∈ f k, LeakInBounds bound e) :
    ∀ e ∈ wasmForTrace n f, LeakInBounds bound e :=
  wasmForTraceFrom_inBounds (Nat.le_refl n) hf

private theorem wasmForTraceFrom_all {n rem : Nat} {f : Nat → List WasmLeak} {P : WasmLeak → Prop}
    (hrem : rem ≤ n) (hbr : ∀ b, P (.br b)) (hf : ∀ k < n, ∀ e ∈ f k, P e) :
    ∀ e ∈ wasmForTraceFrom n f rem, P e := by
  induction rem with
  | zero =>
    intro e he; simp only [wasmForTraceFrom, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [he]; exact hbr true
  | succ r ih =>
    intro e he
    simp only [wasmForTraceFrom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | h1) | h2
    · exact hbr false
    · exact hf (n - (r + 1)) (by omega) e h1
    · exact ih (by omega) e h2

private def KeccakWriteOK : WasmLeak → Prop
  | .store addr w => FULL_SCRATCH_BASE ≤ addr ∧ addr + w ≤ 16384
  | .fill _ _ => False
  | .copy _ _ _ => False
  | _ => True

private theorem keccakPermuteTrace_writeRange :
    ∀ e ∈ ProofShake256.keccakPermuteTrace, KeccakWriteOK e := by
  unfold ProofShake256.keccakPermuteTrace
  refine wasmForTraceFrom_all (P := KeccakWriteOK) (Nat.le_refl _) (fun _ => trivial) (fun r hr e he => ?_)
  unfold ProofShake256.keccakRoundTrace at he
  simp only [List.mem_append] at he
  rcases he with (((hC | hD) | hB) | hChi) | hRc
  · unfold ProofShake256.keccakLoopCTrace at hC
    refine wasmForTraceFrom_all (P := KeccakWriteOK) (Nat.le_refl _) (fun _ => trivial) (fun i hi x hx => ?_) e hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [KeccakWriteOK, FULL_SCRATCH_BASE, ADDR_KECCAK_C] <;> omega
  · unfold ProofShake256.keccakLoopDTrace at hD
    refine wasmForTraceFrom_all (P := KeccakWriteOK) (Nat.le_refl _) (fun _ => trivial) (fun i hi x hx => ?_) e hD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp [KeccakWriteOK, FULL_SCRATCH_BASE, ADDR_KECCAK_D] <;> omega
  · unfold ProofShake256.keccakLoopBTrace at hB
    refine wasmForTraceFrom_all (P := KeccakWriteOK) (Nat.le_refl _) (fun _ => trivial) (fun i hi x hx => ?_) e hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp [KeccakWriteOK, FULL_SCRATCH_BASE, ADDR_KECCAK_B] <;> omega
  · unfold ProofShake256.keccakLoopChiTrace at hChi
    refine wasmForTraceFrom_all (P := KeccakWriteOK) (Nat.le_refl _) (fun _ => trivial) (fun i hi x hx => ?_) e hChi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [KeccakWriteOK, FULL_SCRATCH_BASE, ADDR_KECCAK_A] <;> omega
  · unfold ProofShake256.keccakRcTrace at hRc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRc
    rcases hRc with rfl | rfl | rfl <;>
      simp [KeccakWriteOK, FULL_SCRATCH_BASE, ADDR_KECCAK_A]

private theorem keccakPermuteTrace_inBounds :
    ∀ e ∈ ProofShake256.keccakPermuteTrace, LeakInBounds 16384 e := by
  unfold ProofShake256.keccakPermuteTrace
  apply wasmForTrace_inBounds
  intro r hr e he
  unfold ProofShake256.keccakRoundTrace at he
  simp only [List.mem_append] at he
  rcases he with (((hC | hD) | hB) | hChi) | hRc
  · unfold ProofShake256.keccakLoopCTrace at hC
    exact wasmForTrace_inBounds (fun i hi e' he' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [LeakInBounds, ADDR_KECCAK_A, ADDR_KECCAK_C]; omega)) e hC
  · unfold ProofShake256.keccakLoopDTrace at hD
    exact wasmForTrace_inBounds (fun i hi e' he' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl <;>
        simp [LeakInBounds, ADDR_KECCAK_C, ADDR_KECCAK_D] <;> omega) e hD
  · unfold ProofShake256.keccakLoopBTrace at hB
    exact wasmForTrace_inBounds (fun i hi e' he' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      have hsrc : (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5) < 25 := by omega
      rcases he' with rfl | rfl | rfl | rfl | rfl <;>
        simp [LeakInBounds, ADDR_KECCAK_PI_SRC, ADDR_KECCAK_A, ADDR_KECCAK_D, ADDR_KECCAK_ROT, ADDR_KECCAK_B] <;> omega) e hB
  · unfold ProofShake256.keccakLoopChiTrace at hChi
    exact wasmForTrace_inBounds (fun i hi e' he' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl <;>
        simp [LeakInBounds, ADDR_KECCAK_B, ADDR_KECCAK_A] <;> omega) e hChi
  · unfold ProofShake256.keccakRcTrace at hRc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRc
    rcases hRc with rfl | rfl | rfl <;>
      simp [LeakInBounds, ADDR_KECCAK_A, ADDR_KECCAK_RC] <;> omega

private theorem shake256StreamInitTrace_inBounds {sz : Nat} (hsz : 16940 ≤ sz) :
    ∀ e ∈ shake256StreamInitTrace, LeakInBounds sz e := by
  intro e he
  unfold shake256StreamInitTrace at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [LeakInBounds, ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS] <;> omega

private theorem shake256StreamUpdateTrace_inBounds {sz pos0 ptr len : Nat}
    (hsz : 16940 ≤ sz) (hptr : ptr + len ≤ sz) :
    ∀ e ∈ shake256StreamUpdateTrace pos0 ptr len, LeakInBounds sz e := by
  intro e he
  unfold shake256StreamUpdateTrace at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (rfl | hloop) | rfl
  · simp [LeakInBounds, ADDR_STR_KECCAK_POS]; omega
  · refine wasmForTrace_inBounds (fun k hk e' he' => ?_) e hloop
    unfold shake256StreamUpdateIterTrace at he'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he'
    have hp : (pos0 + k) % 136 < 136 := Nat.mod_lt _ (by omega)
    rcases he' with (rfl | rfl | rfl) | hbr
    · simp [LeakInBounds, ADDR_STR_KECCAK_A]; omega
    · simp [LeakInBounds]; omega
    · simp [LeakInBounds, ADDR_STR_KECCAK_A]; omega
    · split at hbr
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hbr
        rcases hbr with (rfl | rfl | hkp) | rfl
        · trivial
        · simp [LeakInBounds, ADDR_KECCAK_A, ADDR_STR_KECCAK_A]; omega
        · exact leakInBounds_mono (by omega) (keccakPermuteTrace_inBounds e' hkp)
        · simp [LeakInBounds, ADDR_KECCAK_A, ADDR_STR_KECCAK_A]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
        rw [hbr]; trivial
  · simp [LeakInBounds, ADDR_STR_KECCAK_POS]; omega

private theorem shake256StreamFinalTrace_inBounds {sz pos0 outPtr outLen : Nat}
    (hsz : 16940 ≤ sz) (hpos : pos0 < 136) (hout : outPtr + outLen ≤ sz) :
    ∀ e ∈ shake256StreamFinalTrace pos0 outPtr outLen, LeakInBounds sz e := by
  intro e he
  unfold shake256StreamFinalTrace at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((rfl | rfl | rfl | rfl | rfl | rfl) | hkp) | hloop
  · simp [LeakInBounds, ADDR_STR_KECCAK_POS]; omega
  · simp [LeakInBounds, ADDR_STR_KECCAK_A]; omega
  · simp [LeakInBounds, ADDR_STR_KECCAK_A]; omega
  · simp [LeakInBounds, ADDR_STR_KECCAK_A]; omega
  · simp [LeakInBounds, ADDR_STR_KECCAK_A]; omega
  · simp [LeakInBounds, ADDR_KECCAK_A, ADDR_STR_KECCAK_A]; omega
  · exact leakInBounds_mono (by omega) (keccakPermuteTrace_inBounds e hkp)
  · refine wasmForTrace_inBounds (fun k hk e' he' => ?_) e hloop
    unfold shake256StreamSqueezeIterTrace at he'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he'
    have hp : (if k = 0 then 0 else ((k - 1) % 136) + 1) ≤ 136 := by
      split
      · omega
      · have := Nat.mod_lt (k - 1) (by omega : 0 < 136); omega
    rcases he' with hbr | (rfl | rfl)
    · by_cases hk0 : k = 0
      · simp [hk0] at hbr; rw [hbr]; trivial
      · simp only [hk0, ↓reduceIte] at hbr
        split at hbr
        · simp only [List.mem_cons] at hbr
          rcases hbr with rfl | hkp'
          · trivial
          · exact leakInBounds_mono (by omega) (keccakPermuteTrace_inBounds e' hkp')
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
          rw [hbr]; trivial
    · dsimp only [LeakInBounds, ADDR_KECCAK_A]
      split
      · split <;> omega
      · have hmod := Nat.mod_lt (k - 1) (by omega : 0 < 136)
        split <;> omega
    · dsimp only [LeakInBounds]; omega

/-! ## 2. Spec & Memory Helper Lemmas -/

private theorem paramOfId_n_bounds {pid : Nat} (hpid : pid < 12) :
    (paramOfId pid).n = 16 ∨ (paramOfId pid).n = 24 ∨ (paramOfId pid).n = 32 :=
  (paramOfId_valid hpid).n_cases

private theorem paramOfId_m_bounds {pid : Nat} (hpid : pid < 12) :
    30 ≤ (paramOfId pid).m ∧ (paramOfId pid).m ≤ 49 := by
  match pid with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide

private theorem toByte_1_eq (x : Nat) :
    Spec.toByte x 1 = [(BitVec.ofNat 32 x).truncate 8] := by
  simp only [Spec.toByte, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons.injEq, and_true]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate]

private theorem toByte_12_of_u64 (w : BitVec 64) :
    Spec.toByte w.toNat 12 = List.replicate 4 0#8 ++ Spec.toByte w.toNat 8 := by
  have hlt : w.toNat < 2 ^ 64 := w.isLt
  have hshr : ∀ s, 64 ≤ s → w.toNat >>> s = 0 := by
    intro s hs
    rw [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 64 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
    exact Nat.div_eq_of_lt (by omega)
  simp only [Spec.toByte, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.replicate]
  simp [hshr 64 (by omega), hshr 72 (by omega), hshr 80 (by omega), hshr 88 (by omega)]

private theorem adrs_compress_eq (layer : Nat) (tree : BitVec 64) (typ kp w2 w3 : Nat) :
    ({ layer := layer, tree := tree.toNat, typ := typ, keypair := kp, word2 := w2, word3 := w3 : Spec.Adrs }).compress =
    Spec.toByte layer 1 ++ Spec.toByte tree.toNat 8 ++ Spec.toByte typ 1 ++
      Spec.toByte kp 4 ++ Spec.toByte w2 4 ++ Spec.toByte w3 4 := by
  have hb : ({ layer := layer, tree := tree.toNat, typ := typ, keypair := kp, word2 := w2, word3 := w3 : Spec.Adrs }).bytes =
      Spec.toByte layer 4 ++ List.replicate 4 0#8 ++ Spec.toByte tree.toNat 8 ++
        Spec.toByte typ 4 ++ Spec.toByte kp 4 ++ Spec.toByte w2 4 ++ Spec.toByte w3 4 := by
    simp [Spec.Adrs.bytes, toByte_12_of_u64, List.append_assoc]
  have hlen : ∀ x k, (Spec.toByte x k).length = k := fun x k => by simp [Spec.toByte]
  have h4last : ∀ x, (Spec.toByte x 4)[3]'(by simp [Spec.toByte]) = BitVec.ofNat 8 x := fun x => by
    simp [Spec.toByte, List.range_succ, List.range_zero]
  have h1 : ∀ x, Spec.toByte x 1 = [BitVec.ofNat 8 x] := fun x => by
    simp [Spec.toByte, List.range_succ, List.range_zero]
  unfold Spec.Adrs.compress
  rw [hb]
  simp only [List.append_assoc]
  have h3 : (Spec.toByte layer 4 ++ (List.replicate 4 0#8 ++ (Spec.toByte tree.toNat 8 ++
      (Spec.toByte typ 4 ++ (Spec.toByte kp 4 ++ (Spec.toByte w2 4 ++ Spec.toByte w3 4))))))[3]! =
      BitVec.ofNat 8 layer := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by simp [hlen]),
        List.getElem?_eq_getElem (by simp [hlen]), h4last]; rfl
  have hdrop8 : List.drop 8 (Spec.toByte layer 4 ++ (List.replicate 4 0#8 ++ (Spec.toByte tree.toNat 8 ++
      (Spec.toByte typ 4 ++ (Spec.toByte kp 4 ++ (Spec.toByte w2 4 ++ Spec.toByte w3 4)))))) =
      Spec.toByte tree.toNat 8 ++ (Spec.toByte typ 4 ++ (Spec.toByte kp 4 ++ (Spec.toByte w2 4 ++ Spec.toByte w3 4))) := by
    rw [List.drop_append, List.drop_of_length_le (by simp [hlen]), List.nil_append, show 8 - (Spec.toByte layer 4).length = 4 by simp [hlen]]
    rw [List.drop_append, List.drop_of_length_le (by simp), List.nil_append, show 4 - (List.replicate 4 0#8).length = 0 by simp, List.drop_zero]
  have htake8 : List.take 8 (Spec.toByte tree.toNat 8 ++ (Spec.toByte typ 4 ++ (Spec.toByte kp 4 ++
      (Spec.toByte w2 4 ++ Spec.toByte w3 4)))) = Spec.toByte tree.toNat 8 := by
    rw [List.take_append_of_le_length (by simp [hlen]), List.take_of_length_le (by simp [hlen])]
  have h19 : (Spec.toByte layer 4 ++ (List.replicate 4 0#8 ++ (Spec.toByte tree.toNat 8 ++
      (Spec.toByte typ 4 ++ (Spec.toByte kp 4 ++ (Spec.toByte w2 4 ++ Spec.toByte w3 4))))))[19]! =
      BitVec.ofNat 8 typ := by
    rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_append_right (by simp [hlen]), show 19 - (Spec.toByte layer 4).length = 15 by simp [hlen],
        List.getElem?_append_right (by simp), show 15 - (List.replicate 4 0#8).length = 11 by simp,
        List.getElem?_append_right (by simp [hlen]), show 11 - (Spec.toByte tree.toNat 8).length = 3 by simp [hlen],
        List.getElem?_append_left (by simp [hlen]),
        List.getElem?_eq_getElem (by simp [hlen]), h4last]; rfl
  have hdrop20 : List.drop 20 (Spec.toByte layer 4 ++ (List.replicate 4 0#8 ++ (Spec.toByte tree.toNat 8 ++
      (Spec.toByte typ 4 ++ (Spec.toByte kp 4 ++ (Spec.toByte w2 4 ++ Spec.toByte w3 4)))))) =
      Spec.toByte kp 4 ++ (Spec.toByte w2 4 ++ Spec.toByte w3 4) := by
    rw [List.drop_append, List.drop_of_length_le (by simp [hlen]), List.nil_append, show 20 - (Spec.toByte layer 4).length = 16 by simp [hlen]]
    rw [List.drop_append, List.drop_of_length_le (by simp), List.nil_append, show 16 - (List.replicate 4 0#8).length = 12 by simp]
    rw [List.drop_append, List.drop_of_length_le (by simp [hlen]), List.nil_append, show 12 - (Spec.toByte tree.toNat 8).length = 4 by simp [hlen]]
    rw [List.drop_append, List.drop_of_length_le (by simp [hlen]), List.nil_append, show 4 - (Spec.toByte typ 4).length = 0 by simp [hlen], List.drop_zero]
  have htake12 : List.take 12 (Spec.toByte kp 4 ++ (Spec.toByte w2 4 ++ Spec.toByte w3 4)) =
      Spec.toByte kp 4 ++ (Spec.toByte w2 4 ++ Spec.toByte w3 4) := by
    apply List.take_of_length_le; simp [hlen]
  rw [h3, hdrop8, htake8, h19, hdrop20, htake12]
  simp [h1]

private theorem toByte_zero (k : Nat) : Spec.toByte 0 k = List.replicate k 0#8 := by
  unfold Spec.toByte
  have h0 : ∀ i, BitVec.ofNat 8 (0 >>> (8 * (k - 1 - i))) = 0#8 := fun _ => by simp
  simp only [h0]
  have : ∀ n, (List.range n).map (fun _ => (0#8 : BitVec 8)) = List.replicate n 0#8 := by
    intro n; induction n with
    | zero => rfl
    | succ m ih => rw [List.range_succ, List.map_append, ih, List.map_singleton, List.replicate_succ']
  exact this k

private theorem readBytes_append_eq {m : Mem} {ptr n1 n2 : Nat} :
    readBytes m ptr (n1 + n2) = readBytes m ptr n1 ++ readBytes m (ptr + n1) n2 := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.add_assoc]

private theorem readBytes_take_eq {m : Mem} {ptr len k : Nat} (hk : k ≤ len) :
    (readBytes m ptr len).take k = readBytes m ptr k := by
  have h1 : len = k + (len - k) := by omega
  rw [h1, readBytes_append_eq, List.take_append_of_le_length (by simp [readBytes]),
      List.take_of_length_le (by simp [readBytes])]

private theorem readBytes_replicate_of_memFill {m m' : Mem} {dst len : Nat} {val : BitVec 8}
    (h : memFill m dst val len = .ok m') (hb : dst + len ≤ m.size) :
    readBytes m' dst len = List.replicate len val := by
  obtain ⟨m1, h1, _, _, hrd⟩ := memFill_ok (m := m) (dst := dst) (b := val) (len := len) hb
  rw [h1] at h; injection h with hEq; subst hEq
  have hrb := readBytes_eq_of_memLoad8 (m := m1) (src := dst) (bs := List.replicate len val)
    (fun i hi => by
      simp only [List.length_replicate] at hi
      simp only [List.getElem_replicate]
      exact hrd (dst + i) (by omega) (by omega))
  simpa using hrb

private theorem readBytes_single_of_memStore8 {m m' : Mem} {addr : Nat} {b : BitVec 8}
    (h : memStore8 m addr b = .ok m') (hb : addr < m.size) :
    readBytes m' addr 1 = [b] := by
  obtain ⟨m1, h1, _, _, hl⟩ := memStore8_ok (m := m) (addr := addr) (b := b) hb
  rw [h1] at h; injection h with hEq; subst hEq
  have hrb := readBytes_eq_of_memLoad8 (m := m1) (src := addr) (bs := [b])
    (fun i hi => by
      simp only [List.length_singleton] at hi
      have : i = 0 := by omega
      subst this; simpa using hl)
  simpa using hrb

private theorem steps_loadParam32 {mod pBaseLoc off pBase stk locs mem w}
    (hpb : locs[pBaseLoc]? = some (.i32 (BitVec.ofNat 32 pBase)))
    (hp32 : pBase < 2 ^ 32)
    (hld : memLoad32LE mem (pBase + off) = .ok w) :
    Steps mod { stack := stk, locals := locs, mem := mem }
      (loadParam32 pBaseLoc off) .normal
      { stack := .i32 w :: stk, locals := locs, mem := mem }
      [.load (pBase + off) 4] := by
  unfold loadParam32
  have hp : (BitVec.ofNat 32 pBase).toNat = pBase := bv32_toNat_lt hp32
  apply step_localGet hpb
  have htr : [WasmLeak.load (pBase + off) 4] = [.load ((BitVec.ofNat 32 pBase).toNat + off) 4] := by simp [hp]
  rw [htr]
  apply step_i32Load (by simpa [hp] using hld)
  exact steps_nil _ _

/-! ## 3. Part A: FN_SLH_HASH Verification & slhHashContract -/

def slhHashStoreBE32Trace (addr : Nat) : List WasmLeak :=
  [.store addr 1, .store (addr + 1) 1, .store (addr + 2) 1, .store (addr + 3) 1]

def slhHashStoreBE64Trace (addr : Nat) : List WasmLeak :=
  [.store addr 1, .store (addr + 1) 1, .store (addr + 2) 1, .store (addr + 3) 1,
   .store (addr + 4) 1, .store (addr + 5) 1, .store (addr + 6) 1, .store (addr + 7) 1]

def slhHashTrace (pid isHT pkSeedPtr msgPtr msgLen outPtr : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let pBase := ADDR_PARAMS + pid * PARAM_STRIDE
  [.load (pBase + P_OFF_N) 4, .load (pBase + P_OFF_FAMILY) 4] ++
  match p.family with
  | .shake =>
    let aPtr := ADDR_HASH_IN + p.n
    [.br true, .copy ADDR_HASH_IN pkSeedPtr p.n] ++
    slhHashStoreBE32Trace aPtr ++
    [.fill (aPtr + 4) 4] ++
    slhHashStoreBE64Trace (aPtr + 8) ++
    slhHashStoreBE32Trace (aPtr + 16) ++
    slhHashStoreBE32Trace (aPtr + 20) ++
    slhHashStoreBE32Trace (aPtr + 24) ++
    slhHashStoreBE32Trace (aPtr + 28) ++
    [.copy (aPtr + 32) msgPtr msgLen] ++
    shake256StreamInitTrace ++
    shake256StreamUpdateTrace 0 ADDR_HASH_IN (p.n + 32 + msgLen) ++
    shake256StreamFinalTrace ((p.n + 32 + msgLen) % 136) outPtr p.n
  | .sha2 =>
    if isHT == 0 || p.n == 16 then
      let aPtr := ADDR_HASH_IN + 64
      [.br false, .br true, .copy ADDR_HASH_IN pkSeedPtr p.n,
       .fill (ADDR_HASH_IN + p.n) (64 - p.n),
       .store aPtr 1] ++
      slhHashStoreBE64Trace (aPtr + 1) ++
      [.store (aPtr + 9) 1] ++
      slhHashStoreBE32Trace (aPtr + 10) ++
      slhHashStoreBE32Trace (aPtr + 14) ++
      slhHashStoreBE32Trace (aPtr + 18) ++
      [.copy (ADDR_HASH_IN + 86) msgPtr msgLen] ++
      ProofSha256.sha256CoreInnerTrace 0 0 ADDR_HASH_IN (86 + msgLen) ADDR_HASH_OUT ++
      [.copy outPtr ADDR_HASH_OUT p.n]
    else
      let aPtr := ADDR_HASH_IN + 128
      [.br false, .br false, .copy ADDR_HASH_IN pkSeedPtr p.n,
       .fill (ADDR_HASH_IN + p.n) (128 - p.n),
       .store aPtr 1] ++
      slhHashStoreBE64Trace (aPtr + 1) ++
      [.store (aPtr + 9) 1] ++
      slhHashStoreBE32Trace (aPtr + 10) ++
      slhHashStoreBE32Trace (aPtr + 14) ++
      slhHashStoreBE32Trace (aPtr + 18) ++
      [.copy (ADDR_HASH_IN + 150) msgPtr msgLen] ++
      ProofSha512.sha512CoreInnerTrace 0 0 ADDR_HASH_IN (150 + msgLen) ADDR_HASH_OUT ++
      [.copy outPtr ADDR_HASH_OUT p.n]

private theorem fnSlhHash_lookup :
    slhDsaModule.funcs[FN_SLH_HASH]? = some fnSlhHash := by
  simp [slhDsaModule, primitivesModule, FN_SLH_HASH]

private theorem fnSlhHash_shake_body
    (pid isHT pkSeedPtr layer : Nat) (tree : BitVec 64)
    (typ kp w2 w3 msgPtr msgLen outPtr : Nat)
    (mem : Mem) (pkSeed msg : Spec.Bytes)
    (hpid : pid < 12) (hfam : (paramOfId pid).family = .shake)
    (hconst : SlhConstantsOK mem)
    (hpkLo : ADDR_HASH_OUT + 64 ≤ pkSeedPtr) (hpkSz : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hmsgLo : ADDR_HASH_OUT + 64 ≤ msgPtr) (hmsgSz : msgPtr + msgLen ≤ mem.size)
    (hmsg32 : msgPtr + msgLen < 2 ^ 32) (hmsgLen : msgLen ≤ 3072)
    (houtLo : ADDR_HASH_OUT + 64 ≤ outPtr) (houtSz : outPtr + (paramOfId pid).n ≤ mem.size)
    (hout32 : outPtr + (paramOfId pid).n < 2 ^ 32)
    (hlayer : layer < 2 ^ 32) (htyp : typ < 2 ^ 32) (hkp : kp < 2 ^ 32)
    (hw2 : w2 < 2 ^ 32) (hw3 : w3 < 2 ^ 32)
    (hpkLen : pkSeed.length = (paramOfId pid).n) (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed)
    (hmsgBytesLen : msg.length = msgLen) (hmsgBytes : readBytes mem msgPtr msgLen = msg)
    (locs : Array Val) (hlocsSz : locs.size = 16)
    (hl2 : locs[2]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)))
    (hl3 : locs[3]? = some (.i32 (BitVec.ofNat 32 layer)))
    (hl4 : locs[4]? = some (.i64 tree))
    (hl5 : locs[5]? = some (.i32 (BitVec.ofNat 32 typ)))
    (hl6 : locs[6]? = some (.i32 (BitVec.ofNat 32 kp)))
    (hl7 : locs[7]? = some (.i32 (BitVec.ofNat 32 w2)))
    (hl8 : locs[8]? = some (.i32 (BitVec.ofNat 32 w3)))
    (hl9 : locs[9]? = some (.i32 (BitVec.ofNat 32 msgPtr)))
    (hl10 : locs[10]? = some (.i32 (BitVec.ofNat 32 msgLen)))
    (hl11 : locs[11]? = some (.i32 (BitVec.ofNat 32 outPtr)))
    (hl13 : locs[13]? = some (.i32 (BitVec.ofNat 32 (paramOfId pid).n))) :
    let p := paramOfId pid
    let aPtr := ADDR_HASH_IN + p.n
    ∃ mem' locs',
      Steps slhDsaModule { stack := [], locals := locs, mem := mem }
        ([u32 ADDR_HASH_IN, .localGet 2, .localGet 13, .memoryCopy,
          u32 ADDR_HASH_IN, .localGet 13, .i32Add, .localSet 15] ++
         storeBE32Off 15 0 3 ++
         [.localGet 15, u32 4, .i32Add, u32 0, u32 4, .memoryFill] ++
         storeBE64Off 15 8 4 ++
         storeBE32Off 15 16 5 ++
         storeBE32Off 15 20 6 ++
         storeBE32Off 15 24 7 ++
         storeBE32Off 15 28 8 ++
         [.localGet 15, u32 32, .i32Add, .localGet 9, .localGet 10, .memoryCopy,
          .call FN_SHAKE256_STREAM_INIT,
          u32 ADDR_HASH_IN, .localGet 13, u32 32, .i32Add, .localGet 10, .i32Add,
          .call FN_SHAKE256_STREAM_UPDATE,
          .localGet 11, .localGet 13, .call FN_SHAKE256_STREAM_FINAL])
        .normal { stack := [], locals := locs', mem := mem' }
        ([.copy ADDR_HASH_IN pkSeedPtr p.n] ++
         slhHashStoreBE32Trace aPtr ++
         [.fill (aPtr + 4) 4] ++
         slhHashStoreBE64Trace (aPtr + 8) ++
         slhHashStoreBE32Trace (aPtr + 16) ++
         slhHashStoreBE32Trace (aPtr + 20) ++
         slhHashStoreBE32Trace (aPtr + 24) ++
         slhHashStoreBE32Trace (aPtr + 28) ++
         [.copy (aPtr + 32) msgPtr msgLen] ++
         shake256StreamInitTrace ++
         shake256StreamUpdateTrace 0 ADDR_HASH_IN (p.n + 32 + msgLen) ++
         shake256StreamFinalTrace ((p.n + 32 + msgLen) % 136) outPtr p.n) ∧
      HashFrame mem mem' outPtr p.n ∧
      readBytes mem' outPtr p.n =
        slhHashSpec p isHT pkSeed layer tree.toNat typ kp w2 w3 msg := by
  dsimp only
  let p := paramOfId pid
  let n := p.n
  let aPtr := ADDR_HASH_IN + n
  have hnCases : n = 16 ∨ n = 24 ∨ n = 32 := paramOfId_n_bounds hpid
  have hnLe32 : n ≤ 32 := by omega
  have hio : IO_END ≤ mem.size := hconst.2.1
  have hszHi : ADDR_HASH_IN + n + 32 + msgLen ≤ ADDR_HASH_OUT := by
    simp [ADDR_HASH_IN, ADDR_HASH_OUT]; omega
  have hszMem : ADDR_HASH_IN + n + 32 + msgLen ≤ mem.size := by
    simp [ADDR_HASH_OUT, IO_END] at hszHi hio; omega
  obtain ⟨m1, hcp1, sz1, fr1, hrbPk1'⟩ := memCopy_ok (m := mem) (dst := ADDR_HASH_IN) (src := pkSeedPtr) (len := n) hpkSz (by omega)
  have hrbPk1 : readBytes m1 ADDR_HASH_IN n = pkSeed := by rw [hrbPk1', hpkBytes]
  let locs1 := locs.set! 15 (.i32 (BitVec.ofNat 32 aPtr))
  have hl15 : locs1[15]? = some (.i32 (BitVec.ofNat 32 aPtr)) := by
    simp [locs1, hlocsSz]
  have hlo : ∀ j, j < 15 → locs1[j]? = locs[j]? := by
    intro j hj; exact getElem?_set!_ne (by omega : 15 ≠ j)
  have hstep1 : Steps slhDsaModule { stack := [], locals := locs, mem := mem }
      [u32 ADDR_HASH_IN, .localGet 2, .localGet 13, .memoryCopy,
       u32 ADDR_HASH_IN, .localGet 13, .i32Add, .localSet 15]
      .normal { stack := [], locals := locs1, mem := m1 }
      [.copy ADDR_HASH_IN pkSeedPtr n] := by
    have hpkN : (BitVec.ofNat 32 pkSeedPtr).toNat = pkSeedPtr := bv32_toNat_lt (by omega)
    have hnN : (BitVec.ofNat 32 n).toNat = n := bv32_toNat_lt (by omega)
    have hhiN : (BitVec.ofNat 32 ADDR_HASH_IN).toNat = ADDR_HASH_IN := by simp [ADDR_HASH_IN]
    apply step_u32; apply step_localGet hl2; apply step_localGet hl13
    rw [show [WasmLeak.copy ADDR_HASH_IN pkSeedPtr n] = [.copy (BitVec.ofNat 32 ADDR_HASH_IN).toNat (BitVec.ofNat 32 pkSeedPtr).toNat (BitVec.ofNat 32 n).toNat] by simp [hhiN, hpkN, hnN]]
    apply step_memoryCopy (by rw [hhiN, hpkN, hnN]; exact hcp1)
    apply step_u32; apply step_localGet hl13; apply step_i32Add
    rw [bv32_add]
    exact step_localSet (by omega) (steps_nil _ _)
  obtain ⟨m2, hst2, sz2, fr2, hrb2⟩ := steps_storeBE32Off (mod := slhDsaModule) (ptrLoc := 15) (off := 0) (valLoc := 3)
    (ptr := aPtr) (stk := []) (locs := locs1) (mem := m1) (w := BitVec.ofNat 32 layer)
    (by simp [aPtr, ADDR_HASH_IN]; omega) (by omega) hl15 (by rw [hlo 3 (by omega)]; exact hl3)
  obtain ⟨m3, hfl3, sz3, fr3, _⟩ := memFill_ok (m := m2) (dst := aPtr + 4) (b := 0#8) (len := 4) (by omega)
  have hrb3 : readBytes m3 (aPtr + 4) 4 = List.replicate 4 0#8 :=
    readBytes_replicate_of_memFill hfl3 (by omega)
  have hstep3 : Steps slhDsaModule { stack := [], locals := locs1, mem := m2 }
      [.localGet 15, u32 4, .i32Add, u32 0, u32 4, .memoryFill]
      .normal { stack := [], locals := locs1, mem := m3 }
      [.fill (aPtr + 4) 4] := by
    have ha4 : (BitVec.ofNat 32 aPtr + BitVec.ofNat 32 4).toNat = aPtr + 4 := by
      rw [bv32_add]; exact bv32_toNat_lt (by simp [aPtr, ADDR_HASH_IN]; omega)
    apply step_localGet hl15; apply step_u32; apply step_i32Add; apply step_u32; apply step_u32
    rw [show [WasmLeak.fill (aPtr + 4) 4] = [.fill (BitVec.ofNat 32 aPtr + BitVec.ofNat 32 4).toNat (BitVec.ofNat 32 4).toNat] by simp [ha4]]
    apply step_memFill (by simpa [ha4] using hfl3)
    exact steps_nil _ _
  obtain ⟨m4, hst4, sz4, fr4, hrb4⟩ := steps_storeBE64Off (mod := slhDsaModule) (ptrLoc := 15) (off := 8) (valLoc := 4)
    (ptr := aPtr) (stk := []) (locs := locs1) (mem := m3) (w := tree)
    (by simp [aPtr, ADDR_HASH_IN]; omega) (by omega) hl15 (by rw [hlo 4 (by omega)]; exact hl4)
  obtain ⟨m5, hst5, sz5, fr5, hrb5⟩ := steps_storeBE32Off (mod := slhDsaModule) (ptrLoc := 15) (off := 16) (valLoc := 5)
    (ptr := aPtr) (stk := []) (locs := locs1) (mem := m4) (w := BitVec.ofNat 32 typ)
    (by simp [aPtr, ADDR_HASH_IN]; omega) (by omega) hl15 (by rw [hlo 5 (by omega)]; exact hl5)
  obtain ⟨m6, hst6, sz6, fr6, hrb6⟩ := steps_storeBE32Off (mod := slhDsaModule) (ptrLoc := 15) (off := 20) (valLoc := 6)
    (ptr := aPtr) (stk := []) (locs := locs1) (mem := m5) (w := BitVec.ofNat 32 kp)
    (by simp [aPtr, ADDR_HASH_IN]; omega) (by omega) hl15 (by rw [hlo 6 (by omega)]; exact hl6)
  obtain ⟨m7, hst7, sz7, fr7, hrb7⟩ := steps_storeBE32Off (mod := slhDsaModule) (ptrLoc := 15) (off := 24) (valLoc := 7)
    (ptr := aPtr) (stk := []) (locs := locs1) (mem := m6) (w := BitVec.ofNat 32 w2)
    (by simp [aPtr, ADDR_HASH_IN]; omega) (by omega) hl15 (by rw [hlo 7 (by omega)]; exact hl7)
  obtain ⟨m8, hst8, sz8, fr8, hrb8⟩ := steps_storeBE32Off (mod := slhDsaModule) (ptrLoc := 15) (off := 28) (valLoc := 8)
    (ptr := aPtr) (stk := []) (locs := locs1) (mem := m7) (w := BitVec.ofNat 32 w3)
    (by simp [aPtr, ADDR_HASH_IN]; omega) (by omega) hl15 (by rw [hlo 8 (by omega)]; exact hl8)
  have hfr18 : MemEqOutside mem m8 ADDR_HASH_IN (aPtr + 32) :=
    memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (by omega) fr1) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr2) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr3) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr4) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr5) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr7)
      (memEqOutside_mono (by omega) (by omega) fr8)
  have hmsgBytes8 : readBytes m8 msgPtr msgLen = msg := by
    rw [readBytes_frame hfr18 (Or.inr (by simp [aPtr, ADDR_HASH_IN, ADDR_HASH_OUT] at hmsgLo ⊢; omega)), hmsgBytes]
  obtain ⟨m9, hcp9, sz9, fr9, hrbMsg9'⟩ := memCopy_ok (m := m8) (dst := aPtr + 32) (src := msgPtr) (len := msgLen) (by omega) (by omega)
  have hrbMsg9 : readBytes m9 (aPtr + 32) msgLen = msg := by rw [hrbMsg9', hmsgBytes8]
  have hstep9 : Steps slhDsaModule { stack := [], locals := locs1, mem := m8 }
      [.localGet 15, u32 32, .i32Add, .localGet 9, .localGet 10, .memoryCopy]
      .normal { stack := [], locals := locs1, mem := m9 }
      [.copy (aPtr + 32) msgPtr msgLen] := by
    have ha32 : (BitVec.ofNat 32 aPtr + BitVec.ofNat 32 32).toNat = aPtr + 32 := by
      rw [bv32_add]; exact bv32_toNat_lt (by simp [aPtr, ADDR_HASH_IN]; omega)
    have hmpN : (BitVec.ofNat 32 msgPtr).toNat = msgPtr := bv32_toNat_lt (by omega)
    have hmlN : (BitVec.ofNat 32 msgLen).toNat = msgLen := bv32_toNat_lt (by omega)
    apply step_localGet hl15; apply step_u32; apply step_i32Add
    apply step_localGet (by rw [hlo 9 (by omega)]; exact hl9)
    apply step_localGet (by rw [hlo 10 (by omega)]; exact hl10)
    rw [show [WasmLeak.copy (aPtr + 32) msgPtr msgLen] = [.copy (BitVec.ofNat 32 aPtr + BitVec.ofNat 32 32).toNat (BitVec.ofNat 32 msgPtr).toNat (BitVec.ofNat 32 msgLen).toNat] by simp [ha32, hmpN, hmlN]]
    apply step_memoryCopy (by simpa [ha32, hmpN, hmlN] using hcp9)
    exact steps_nil _ _
  have hfr09 : MemEqOutside mem m9 ADDR_HASH_IN (ADDR_HASH_IN + n + 32 + msgLen) :=
    memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (by omega) hfr18)
      (memEqOutside_mono (by omega) (by omega) fr9)
  have hconst9 : SlhConstantsOK m9 :=
    hconst.preserve hfr09 (by simp [FULL_SCRATCH_BASE, ADDR_HASH_IN])
  let adrs : Spec.Adrs := { layer := layer, tree := tree.toNat, typ := typ, keypair := kp, word2 := w2, word3 := w3 }
  have hbuf9 : readBytes m9 ADDR_HASH_IN (n + 32 + msgLen) = pkSeed ++ adrs.bytes ++ msg := by
    have h1 : readBytes m9 ADDR_HASH_IN n = pkSeed := by
      have hf : MemEqOutside m1 m9 aPtr (aPtr + 32 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr2) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr3) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr4) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr5) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr7) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr8)
          (memEqOutside_mono (by omega) (by omega) fr9)
      rw [readBytes_frame hf (Or.inl (by omega)), hrbPk1]
    have h2 : readBytes m9 aPtr 4 = Spec.toByte layer 4 := by
      have hf : MemEqOutside m2 m9 (aPtr + 4) (aPtr + 32 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr3) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr4) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr5) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr7) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr8)
          (memEqOutside_mono (by omega) (by omega) fr9)
      rw [readBytes_frame hf (Or.inl (by omega))]
      simpa [bv32_toNat_lt hlayer] using hrb2
    have h3 : readBytes m9 (aPtr + 4) 4 = List.replicate 4 0#8 := by
      have hf : MemEqOutside m3 m9 (aPtr + 8) (aPtr + 32 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr4) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr5) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr7) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr8)
          (memEqOutside_mono (by omega) (by omega) fr9)
      rw [readBytes_frame hf (Or.inl (by omega)), hrb3]
    have h4 : readBytes m9 (aPtr + 8) 8 = Spec.toByte tree.toNat 8 := by
      have hf : MemEqOutside m4 m9 (aPtr + 16) (aPtr + 32 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr5) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr7) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr8)
          (memEqOutside_mono (by omega) (by omega) fr9)
      rw [readBytes_frame hf (Or.inl (by omega)), hrb4]
    have h5 : readBytes m9 (aPtr + 16) 4 = Spec.toByte typ 4 := by
      have hf : MemEqOutside m5 m9 (aPtr + 20) (aPtr + 32 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr7) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr8)
          (memEqOutside_mono (by omega) (by omega) fr9)
      rw [readBytes_frame hf (Or.inl (by omega))]
      simpa [bv32_toNat_lt htyp] using hrb5
    have h6 : readBytes m9 (aPtr + 20) 4 = Spec.toByte kp 4 := by
      have hf : MemEqOutside m6 m9 (aPtr + 24) (aPtr + 32 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr7) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr8)
          (memEqOutside_mono (by omega) (by omega) fr9)
      rw [readBytes_frame hf (Or.inl (by omega))]
      simpa [bv32_toNat_lt hkp] using hrb6
    have h7 : readBytes m9 (aPtr + 24) 4 = Spec.toByte w2 4 := by
      have hf : MemEqOutside m7 m9 (aPtr + 28) (aPtr + 32 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr8)
          (memEqOutside_mono (by omega) (by omega) fr9)
      rw [readBytes_frame hf (Or.inl (by omega))]
      simpa [bv32_toNat_lt hw2] using hrb7
    have h8 : readBytes m9 (aPtr + 28) 4 = Spec.toByte w3 4 := by
      rw [readBytes_frame fr9 (Or.inl (by omega))]
      simpa [bv32_toNat_lt hw3] using hrb8
    rw [readBytes_append_eq (n1 := n + 32) (n2 := msgLen),
        readBytes_append_eq (n1 := n) (n2 := 32)]
    have h32eq : readBytes m9 aPtr 32 = adrs.bytes := by
      rw [show (32 : Nat) = 4 + (4 + (8 + (4 + (4 + (4 + 4))))) by rfl]
      simp only [readBytes_append_eq, Nat.add_assoc]
      rw [h2, h3, h4, h5, h6, h7, h8]
      simp [adrs, Spec.Adrs.bytes, toByte_12_of_u64, List.append_assoc]
    rw [h1, h32eq, show ADDR_HASH_IN + (n + 32) = aPtr + 32 by simp [aPtr, Nat.add_assoc], hrbMsg9]
  let m9P := padMem262144 m9
  have hm9P_pref : MemPrefix m9P m9 := padMem262144_prefix m9
  have hm9P_sz : 262144 ≤ m9P.size := padMem262144_size m9
  have hm9P_const : SlhConstantsOK m9P := padMem262144_slhConstantsOK hconst9
  have hbuf9P : readBytes m9P ADDR_HASH_IN (n + 32 + msgLen) = pkSeed ++ adrs.bytes ++ msg := by
    rw [← memPrefix_readBytes hm9P_pref (by omega), hbuf9]
  obtain ⟨m10P, hinitP, hst10P, sz10P, fr10P⟩ := fnShake256StreamInit_verified m9P hm9P_sz hm9P_const
  have hbuf10P : readBytes m10P ADDR_HASH_IN (n + 32 + msgLen) = pkSeed ++ adrs.bytes ++ msg := by
    rw [readBytes_frame fr10P (Or.inr (by simp [ADDR_STR_KECCAK_POS, ADDR_HASH_IN])), hbuf9P]
  have hm9Sz : m9.size = mem.size := hfr09.1.symm
  have houtSz' : outPtr + n ≤ mem.size := houtSz
  have htotLen : (pkSeed ++ adrs.bytes ++ msg).length = n + 32 + msgLen := by
    have hpkL : pkSeed.length = n := hpkLen
    have hadrsL : adrs.bytes.length = 32 := by simp [adrs, Spec.Adrs.bytes, Spec.toByte]
    simp [hpkL, hadrsL, hmsgBytesLen, Nat.add_assoc]
  obtain ⟨m11P, hupdP, hst11P, sz11P, fr11P⟩ := fnShake256StreamUpdate_verified
    ADDR_HASH_IN (n + 32 + msgLen) m10P [] (pkSeed ++ adrs.bytes ++ msg) hst10P
    (by have := hm9P_pref.size_le; omega)
    (by simp [ADDR_HASH_IN]; omega)
    (Or.inr (by simp [ADDR_HASH_IN]))
    (Or.inr (by simp [ADDR_STR_KECCAK_POS, ADDR_HASH_IN]))
    (by simp; omega)
    hbuf10P
  have hst11P' : Shake256StreamState m11P (pkSeed ++ adrs.bytes ++ msg) := by simpa using hst11P
  have houtSzP : outPtr + n ≤ m11P.size := by have := hm9P_pref.size_le; omega
  obtain ⟨m12P, hfinP, hrbOutP, hconst12P, sz12P, fr12P⟩ := fnShake256StreamFinal_verified
    outPtr n m11P (pkSeed ++ adrs.bytes ++ msg) hst11P'
    (by simp [ADDR_STR_KECCAK_POS, ADDR_HASH_OUT] at houtLo ⊢; omega)
    houtSzP hout32
  have hshakeStepsP : Steps slhDsaModule { stack := [], locals := locs1, mem := m9P }
      [.call FN_SHAKE256_STREAM_INIT,
       u32 ADDR_HASH_IN, .localGet 13, u32 32, .i32Add, .localGet 10, .i32Add,
       .call FN_SHAKE256_STREAM_UPDATE,
       .localGet 11, .localGet 13, .call FN_SHAKE256_STREAM_FINAL]
      .normal { stack := [], locals := locs1, mem := m12P }
      (shake256StreamInitTrace ++
       shake256StreamUpdateTrace 0 ADDR_HASH_IN (n + 32 + msgLen) ++
       shake256StreamFinalTrace ((n + 32 + msgLen) % 136) outPtr n) := by
    have h1 := hinitP [] locs1
    have h2 : Steps slhDsaModule { stack := [], locals := locs1, mem := m10P }
        [u32 ADDR_HASH_IN, .localGet 13, u32 32, .i32Add, .localGet 10, .i32Add, .call FN_SHAKE256_STREAM_UPDATE]
        .normal { stack := [], locals := locs1, mem := m11P }
        (shake256StreamUpdateTrace 0 ADDR_HASH_IN (n + 32 + msgLen)) := by
      apply step_u32
      apply step_localGet (by rw [hlo 13 (by omega)]; exact hl13)
      apply step_u32; apply step_i32Add
      apply step_localGet (by rw [hlo 10 (by omega)]; exact hl10)
      apply step_i32Add
      rw [bv32_add, bv32_add]
      simpa using hupdP [] locs1
    have h3 : Steps slhDsaModule { stack := [], locals := locs1, mem := m11P }
        [.localGet 11, .localGet 13, .call FN_SHAKE256_STREAM_FINAL]
        .normal { stack := [], locals := locs1, mem := m12P }
        (shake256StreamFinalTrace ((n + 32 + msgLen) % 136) outPtr n) := by
      apply step_localGet (by rw [hlo 11 (by omega)]; exact hl11)
      apply step_localGet (by rw [hlo 13 (by omega)]; exact hl13)
      rw [htotLen] at hfinP
      exact hfinP [] locs1
    have h12 := steps_append h1 h2
    simpa [List.append_assoc] using steps_append h12 h3
  have htrBounds : ∀ e ∈ (shake256StreamInitTrace ++
      shake256StreamUpdateTrace 0 ADDR_HASH_IN (n + 32 + msgLen) ++
      shake256StreamFinalTrace ((n + 32 + msgLen) % 136) outPtr n),
      LeakInBounds m9.size e := by
    intro e he
    simp only [List.mem_append] at he
    rcases he with (h1 | h2) | h3
    · exact shake256StreamInitTrace_inBounds (by simp [IO_END] at hio; omega) e h1
    · exact shake256StreamUpdateTrace_inBounds (by simp [IO_END] at hio; omega) (by omega) e h2
    · exact shake256StreamFinalTrace_inBounds (by simp [IO_END] at hio; omega) (Nat.mod_lt _ (by omega)) (by omega) e h3
  obtain ⟨m12, hshakeSteps, sz12, hm12_pref⟩ := steps_mem_shrink hshakeStepsP hm9P_pref htrBounds
  have hrbOut : readBytes m12 outPtr n = slhHashSpec p isHT pkSeed layer tree.toNat typ kp w2 w3 msg := by
    rw [memPrefix_readBytes hm12_pref (by omega), hrbOutP]
    unfold slhHashSpec Spec.F Spec.T
    split <;> simp [hfam, adrs, p, n, List.append_assoc]
  have hsteps : Steps slhDsaModule { stack := [], locals := locs, mem := mem }
      ([u32 ADDR_HASH_IN, .localGet 2, .localGet 13, .memoryCopy,
        u32 ADDR_HASH_IN, .localGet 13, .i32Add, .localSet 15] ++
       storeBE32Off 15 0 3 ++
       [.localGet 15, u32 4, .i32Add, u32 0, u32 4, .memoryFill] ++
       storeBE64Off 15 8 4 ++
       storeBE32Off 15 16 5 ++
       storeBE32Off 15 20 6 ++
       storeBE32Off 15 24 7 ++
       storeBE32Off 15 28 8 ++
       [.localGet 15, u32 32, .i32Add, .localGet 9, .localGet 10, .memoryCopy,
        .call FN_SHAKE256_STREAM_INIT,
        u32 ADDR_HASH_IN, .localGet 13, u32 32, .i32Add, .localGet 10, .i32Add,
        .call FN_SHAKE256_STREAM_UPDATE,
        .localGet 11, .localGet 13, .call FN_SHAKE256_STREAM_FINAL])
      .normal { stack := [], locals := locs1, mem := m12 }
      ([.copy ADDR_HASH_IN pkSeedPtr n] ++
       slhHashStoreBE32Trace aPtr ++
       [.fill (aPtr + 4) 4] ++
       slhHashStoreBE64Trace (aPtr + 8) ++
       slhHashStoreBE32Trace (aPtr + 16) ++
       slhHashStoreBE32Trace (aPtr + 20) ++
       slhHashStoreBE32Trace (aPtr + 24) ++
       slhHashStoreBE32Trace (aPtr + 28) ++
       [.copy (aPtr + 32) msgPtr msgLen] ++
       shake256StreamInitTrace ++
       shake256StreamUpdateTrace 0 ADDR_HASH_IN (n + 32 + msgLen) ++
       shake256StreamFinalTrace ((n + 32 + msgLen) % 136) outPtr n) := by
    have h12 := steps_append hstep1 (by simpa [slhHashStoreBE32Trace] using hst2)
    have h13 := steps_append h12 hstep3
    have h14 := steps_append h13 (by simpa [slhHashStoreBE64Trace] using hst4)
    have h15 := steps_append h14 (by simpa [slhHashStoreBE32Trace] using hst5)
    have h16 := steps_append h15 (by simpa [slhHashStoreBE32Trace] using hst6)
    have h17 := steps_append h16 (by simpa [slhHashStoreBE32Trace] using hst7)
    have h18 := steps_append h17 (by simpa [slhHashStoreBE32Trace] using hst8)
    have h19 := steps_append h18 hstep9
    have h112 := steps_append h19 hshakeSteps
    simpa [slhHashStoreBE32Trace, slhHashStoreBE64Trace, List.append_assoc] using h112
  have hhashFrame : HashFrame mem m12 outPtr n := by
    refine ⟨by omega, fun k hk h1 h2 => ?_⟩
    have hk' : k < 4096 ∨ (16384 ≤ k ∧ k < 16736) ∨ (16940 ≤ k ∧ k < 20480) ∨
        (24640 ≤ k ∧ (k < outPtr ∨ outPtr + n ≤ k)) := by
      simpa [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS, ADDR_HASH_IN, ADDR_HASH_OUT] using hk
    have hkpDisj : ∀ e ∈ ProofShake256.keccakPermuteTrace, LeakDisjoint k e := by
      intro e he
      have hr := keccakPermuteTrace_writeRange e he
      cases e with
      | br _ | load _ _ => trivial
      | store a w =>
        dsimp only [KeccakWriteOK, FULL_SCRATCH_BASE] at hr
        dsimp only [LeakDisjoint]; omega
      | fill _ _ => exact hr.elim
      | copy _ _ _ => exact hr.elim
    have hdisj : ∀ e ∈ (shake256StreamInitTrace ++
        shake256StreamUpdateTrace 0 ADDR_HASH_IN (n + 32 + msgLen) ++
        shake256StreamFinalTrace ((n + 32 + msgLen) % 136) outPtr n), LeakDisjoint k e := by
      intro e he; simp only [List.mem_append] at he
      rcases he with (h1 | h2) | h3
      · unfold shake256StreamInitTrace at h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;>
          (dsimp only [LeakDisjoint, ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS]; omega)
      · unfold shake256StreamUpdateTrace at h2
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with (rfl | hloop) | rfl
        · trivial
        · refine wasmForTraceFrom_all (Nat.le_refl _) (fun _ => trivial) (fun j hj x hx => ?_) e hloop
          unfold shake256StreamUpdateIterTrace at hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          have hp : (0 + j) % 136 < 136 := Nat.mod_lt _ (by omega)
          rcases hx with (rfl | rfl | rfl) | hbr
          · trivial
          · trivial
          · dsimp only [LeakDisjoint, ADDR_STR_KECCAK_A]; omega
          · split at hbr
            · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hbr
              rcases hbr with (rfl | rfl | hkp) | rfl
              · trivial
              · dsimp only [LeakDisjoint, ADDR_KECCAK_A]; omega
              · exact hkpDisj x hkp
              · dsimp only [LeakDisjoint, ADDR_STR_KECCAK_A]; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr; rw [hbr]; trivial
        · dsimp only [LeakDisjoint, ADDR_STR_KECCAK_POS]; omega
      · unfold shake256StreamFinalTrace at h3
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h3
        have hp : (n + 32 + msgLen) % 136 < 136 := Nat.mod_lt _ (by omega)
        rcases h3 with ((rfl | rfl | rfl | rfl | rfl | rfl) | hkp) | hloop
        · trivial
        · trivial
        · dsimp only [LeakDisjoint, ADDR_STR_KECCAK_A]; omega
        · trivial
        · dsimp only [LeakDisjoint, ADDR_STR_KECCAK_A]; omega
        · dsimp only [LeakDisjoint, ADDR_KECCAK_A]; omega
        · exact hkpDisj e hkp
        · refine wasmForTraceFrom_all (Nat.le_refl _) (fun _ => trivial) (fun j hj x hx => ?_) e hloop
          unfold shake256StreamSqueezeIterTrace at hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hbr | (rfl | rfl)
          · by_cases hj0 : j = 0
            · simp [hj0] at hbr; rw [hbr]; trivial
            · simp only [hj0, ↓reduceIte] at hbr
              split at hbr
              · simp only [List.mem_cons] at hbr
                rcases hbr with rfl | hkp'
                · trivial
                · exact hkpDisj x hkp'
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr; rw [hbr]; trivial
          · trivial
          · dsimp only [LeakDisjoint]
            simp only [ADDR_HASH_OUT] at houtLo; omega
    have hpt912 := (steps_mem_frame_pt hshakeSteps hdisj).2 (by dsimp only; omega) (by dsimp only; exact h2)
    have hpt09 : mem[k]'h1 = m9[k]'(by omega) :=
      hfr09.2 k (by simp only [ADDR_HASH_IN, ADDR_HASH_OUT] at hszHi ⊢; omega) h1 (by omega)
    exact hpt09.trans hpt912
  exact ⟨m12, locs1, hsteps, hhashFrame, hrbOut⟩

private theorem steps_write_compressed_adrs_and_msg
    (aPtr layer : Nat) (tree : BitVec 64) (typ kp w2 w3 msgPtr msgLen : Nat)
    (mem : Mem) (msg : Spec.Bytes)
    (_haLo : ADDR_HASH_IN ≤ aPtr) (haHi : aPtr + 22 + msgLen ≤ ADDR_HASH_OUT)
    (hmsgLo : ADDR_HASH_OUT + 64 ≤ msgPtr) (hmsgSz : msgPtr + msgLen ≤ mem.size)
    (hmsg32 : msgPtr + msgLen < 2 ^ 32)
    (hmemSz : ADDR_HASH_OUT ≤ mem.size)
    (_hlayer : layer < 2 ^ 32) (_htyp : typ < 2 ^ 32) (hkp : kp < 2 ^ 32)
    (hw2 : w2 < 2 ^ 32) (hw3 : w3 < 2 ^ 32)
    (hmsgBytes : readBytes mem msgPtr msgLen = msg)
    (locs : Array Val)
    (hl3 : locs[3]? = some (.i32 (BitVec.ofNat 32 layer)))
    (hl4 : locs[4]? = some (.i64 tree))
    (hl5 : locs[5]? = some (.i32 (BitVec.ofNat 32 typ)))
    (hl6 : locs[6]? = some (.i32 (BitVec.ofNat 32 kp)))
    (hl7 : locs[7]? = some (.i32 (BitVec.ofNat 32 w2)))
    (hl8 : locs[8]? = some (.i32 (BitVec.ofNat 32 w3)))
    (hl9 : locs[9]? = some (.i32 (BitVec.ofNat 32 msgPtr)))
    (hl10 : locs[10]? = some (.i32 (BitVec.ofNat 32 msgLen)))
    (hl15 : locs[15]? = some (.i32 (BitVec.ofNat 32 aPtr))) :
    let adrs : Spec.Adrs := { layer := layer, tree := tree.toNat, typ := typ, keypair := kp, word2 := w2, word3 := w3 }
    ∃ mem',
      Steps slhDsaModule { stack := [], locals := locs, mem := mem }
        ([.localGet 15, .localGet 3, .i32Store8 0] ++
         storeBE64Off 15 1 4 ++
         [.localGet 15, .localGet 5, .i32Store8 9] ++
         storeBE32Off 15 10 6 ++
         storeBE32Off 15 14 7 ++
         storeBE32Off 15 18 8 ++
         [u32 (aPtr + 22), .localGet 9, .localGet 10, .memoryCopy])
        .normal { stack := [], locals := locs, mem := mem' }
        ([.store aPtr 1] ++
         slhHashStoreBE64Trace (aPtr + 1) ++
         [.store (aPtr + 9) 1] ++
         slhHashStoreBE32Trace (aPtr + 10) ++
         slhHashStoreBE32Trace (aPtr + 14) ++
         slhHashStoreBE32Trace (aPtr + 18) ++
         [.copy (aPtr + 22) msgPtr msgLen]) ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' aPtr (aPtr + 22 + msgLen) ∧
      readBytes mem' aPtr (22 + msgLen) = adrs.compress ++ msg := by
  dsimp only
  let adrs : Spec.Adrs := { layer := layer, tree := tree.toNat, typ := typ, keypair := kp, word2 := w2, word3 := w3 }
  have ha32 : aPtr + 22 + msgLen < 2 ^ 32 := by simp [ADDR_HASH_OUT] at haHi; omega
  have haN : (BitVec.ofNat 32 aPtr).toNat = aPtr := bv32_toNat_lt (by omega)
  obtain ⟨m1, hs1, sz1, fr1, _⟩ := memStore8_ok (m := mem) (addr := aPtr) (b := (BitVec.ofNat 32 layer).truncate 8) (by omega)
  have hrb1 : readBytes m1 aPtr 1 = Spec.toByte layer 1 := by
    rw [readBytes_single_of_memStore8 hs1 (by omega), toByte_1_eq]
  have hstep1 : Steps slhDsaModule { stack := [], locals := locs, mem := mem }
      [.localGet 15, .localGet 3, .i32Store8 0] .normal { stack := [], locals := locs, mem := m1 } [.store aPtr 1] := by
    apply step_localGet hl15; apply step_localGet hl3
    rw [show [WasmLeak.store aPtr 1] = [.store ((BitVec.ofNat 32 aPtr).toNat + 0) 1] by simp [haN]]
    apply step_i32Store8 (by simpa [haN] using hs1)
    exact steps_nil _ _
  obtain ⟨m2, hst2, sz2, fr2, hrb2⟩ := steps_storeBE64Off (mod := slhDsaModule) (ptrLoc := 15) (off := 1) (valLoc := 4)
    (ptr := aPtr) (stk := []) (locs := locs) (mem := m1) (w := tree) (by omega) (by omega) hl15 hl4
  obtain ⟨m3, hs3, sz3, fr3, _⟩ := memStore8_ok (m := m2) (addr := aPtr + 9) (b := (BitVec.ofNat 32 typ).truncate 8) (by omega)
  have hrb3 : readBytes m3 (aPtr + 9) 1 = Spec.toByte typ 1 := by
    rw [readBytes_single_of_memStore8 hs3 (by omega), toByte_1_eq]
  have hstep3 : Steps slhDsaModule { stack := [], locals := locs, mem := m2 }
      [.localGet 15, .localGet 5, .i32Store8 9] .normal { stack := [], locals := locs, mem := m3 } [.store (aPtr + 9) 1] := by
    apply step_localGet hl15; apply step_localGet hl5
    rw [show [WasmLeak.store (aPtr + 9) 1] = [.store ((BitVec.ofNat 32 aPtr).toNat + 9) 1] by simp [haN]]
    apply step_i32Store8 (by simpa [haN] using hs3)
    exact steps_nil _ _
  obtain ⟨m4, hst4, sz4, fr4, hrb4⟩ := steps_storeBE32Off (mod := slhDsaModule) (ptrLoc := 15) (off := 10) (valLoc := 6)
    (ptr := aPtr) (stk := []) (locs := locs) (mem := m3) (w := BitVec.ofNat 32 kp) (by omega) (by omega) hl15 hl6
  obtain ⟨m5, hst5, sz5, fr5, hrb5⟩ := steps_storeBE32Off (mod := slhDsaModule) (ptrLoc := 15) (off := 14) (valLoc := 7)
    (ptr := aPtr) (stk := []) (locs := locs) (mem := m4) (w := BitVec.ofNat 32 w2) (by omega) (by omega) hl15 hl7
  obtain ⟨m6, hst6, sz6, fr6, hrb6⟩ := steps_storeBE32Off (mod := slhDsaModule) (ptrLoc := 15) (off := 18) (valLoc := 8)
    (ptr := aPtr) (stk := []) (locs := locs) (mem := m5) (w := BitVec.ofNat 32 w3) (by omega) (by omega) hl15 hl8
  have hfr06 : MemEqOutside mem m6 aPtr (aPtr + 22) :=
    memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (by omega) fr1) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr2) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr3) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr4) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr5)
      (memEqOutside_mono (by omega) (by omega) fr6)
  have hmsg6 : readBytes m6 msgPtr msgLen = msg := by
    rw [readBytes_frame hfr06 (Or.inr (by omega)), hmsgBytes]
  obtain ⟨m7, hcp7, sz7, fr7, hrb7'⟩ := memCopy_ok (m := m6) (dst := aPtr + 22) (src := msgPtr) (len := msgLen) (by omega) (by omega)
  have hrb7 : readBytes m7 (aPtr + 22) msgLen = msg := by rw [hrb7', hmsg6]
  have hstep7 : Steps slhDsaModule { stack := [], locals := locs, mem := m6 }
      [u32 (aPtr + 22), .localGet 9, .localGet 10, .memoryCopy]
      .normal { stack := [], locals := locs, mem := m7 } [.copy (aPtr + 22) msgPtr msgLen] := by
    have hdN : (BitVec.ofNat 32 (aPtr + 22)).toNat = aPtr + 22 := bv32_toNat_lt (by omega)
    have hsN : (BitVec.ofNat 32 msgPtr).toNat = msgPtr := bv32_toNat_lt (by omega)
    have hlN : (BitVec.ofNat 32 msgLen).toNat = msgLen := bv32_toNat_lt (by omega)
    apply step_u32; apply step_localGet hl9; apply step_localGet hl10
    rw [show [WasmLeak.copy (aPtr + 22) msgPtr msgLen] = [.copy (BitVec.ofNat 32 (aPtr + 22)).toNat (BitVec.ofNat 32 msgPtr).toNat (BitVec.ofNat 32 msgLen).toNat] by simp [hdN, hsN, hlN]]
    apply step_memoryCopy (by simpa [hdN, hsN, hlN] using hcp7)
    exact steps_nil _ _
  have hfr07 : MemEqOutside mem m7 aPtr (aPtr + 22 + msgLen) :=
    memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (by omega) hfr06)
      (memEqOutside_mono (by omega) (by omega) fr7)
  have hrbAll : readBytes m7 aPtr (22 + msgLen) = adrs.compress ++ msg := by
    have e1 : readBytes m7 aPtr 1 = Spec.toByte layer 1 := by
      have hf : MemEqOutside m1 m7 (aPtr + 1) (aPtr + 22 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr2) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr3) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr4) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr5) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6)
          (memEqOutside_mono (by omega) (by omega) fr7)
      rw [readBytes_frame hf (Or.inl (by omega)), hrb1]
    have e2 : readBytes m7 (aPtr + 1) 8 = Spec.toByte tree.toNat 8 := by
      have hf : MemEqOutside m2 m7 (aPtr + 9) (aPtr + 22 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr3) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr4) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr5) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6)
          (memEqOutside_mono (by omega) (by omega) fr7)
      rw [readBytes_frame hf (Or.inl (by omega)), hrb2]
    have e3 : readBytes m7 (aPtr + 9) 1 = Spec.toByte typ 1 := by
      have hf : MemEqOutside m3 m7 (aPtr + 10) (aPtr + 22 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr4) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr5) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6)
          (memEqOutside_mono (by omega) (by omega) fr7)
      rw [readBytes_frame hf (Or.inl (by omega)), hrb3]
    have e4 : readBytes m7 (aPtr + 10) 4 = Spec.toByte kp 4 := by
      have hf : MemEqOutside m4 m7 (aPtr + 14) (aPtr + 22 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr5) <|
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6)
          (memEqOutside_mono (by omega) (by omega) fr7)
      rw [readBytes_frame hf (Or.inl (by omega))]
      simpa [bv32_toNat_lt hkp] using hrb4
    have e5 : readBytes m7 (aPtr + 14) 4 = Spec.toByte w2 4 := by
      have hf : MemEqOutside m5 m7 (aPtr + 18) (aPtr + 22 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6)
          (memEqOutside_mono (by omega) (by omega) fr7)
      rw [readBytes_frame hf (Or.inl (by omega))]
      simpa [bv32_toNat_lt hw2] using hrb5
    have e6 : readBytes m7 (aPtr + 18) 4 = Spec.toByte w3 4 := by
      rw [readBytes_frame fr7 (Or.inl (by omega))]
      simpa [bv32_toNat_lt hw3] using hrb6
    rw [readBytes_append_eq (n1 := 22) (n2 := msgLen)]
    have h22 : readBytes m7 aPtr 22 = adrs.compress := by
      rw [show (22 : Nat) = 1 + (8 + (1 + (4 + (4 + 4)))) by rfl]
      simp only [readBytes_append_eq, Nat.add_assoc]
      rw [e1, e2, e3, e4, e5, e6]
      simpa [adrs, List.append_assoc] using (adrs_compress_eq layer tree typ kp w2 w3).symm
    rw [h22, hrb7]
  refine ⟨m7, ?_, by omega, hfr07, hrbAll⟩
  have h12 := steps_append hstep1 (by simpa [slhHashStoreBE64Trace] using hst2)
  have h13 := steps_append h12 hstep3
  have h14 := steps_append h13 (by simpa [slhHashStoreBE32Trace] using hst4)
  have h15 := steps_append h14 (by simpa [slhHashStoreBE32Trace] using hst5)
  have h16 := steps_append h15 (by simpa [slhHashStoreBE32Trace] using hst6)
  have h17 := steps_append h16 hstep7
  simpa [slhHashStoreBE32Trace, slhHashStoreBE64Trace, List.append_assoc] using h17

theorem fnSlhHash_verified
    (pid isHT pkSeedPtr layer : Nat) (tree : BitVec 64)
    (typ kp w2 w3 msgPtr msgLen outPtr : Nat)
    (mem : Mem) (pkSeed msg : Spec.Bytes)
    (hpid : pid < 12)
    (hisHT : isHT = 0 ∨ isHT = 1)
    (hconst : SlhConstantsOK mem)
    (hpkLo : ADDR_HASH_OUT + 64 ≤ pkSeedPtr)
    (hpkSz : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hmsgLo : ADDR_HASH_OUT + 64 ≤ msgPtr)
    (hmsgSz : msgPtr + msgLen ≤ mem.size)
    (hmsg32 : msgPtr + msgLen < 2 ^ 32)
    (hmsgLen : msgLen ≤ 3072)
    (houtLo : ADDR_HASH_OUT + 64 ≤ outPtr)
    (houtSz : outPtr + (paramOfId pid).n ≤ mem.size)
    (hout32 : outPtr + (paramOfId pid).n < 2 ^ 32)
    (hlayer : layer < 2 ^ 32) (htyp : typ < 2 ^ 32) (hkp : kp < 2 ^ 32)
    (hw2 : w2 < 2 ^ 32) (hw3 : w3 < 2 ^ 32)
    (hpkLen : pkSeed.length = (paramOfId pid).n)
    (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed)
    (hmsgBytesLen : msg.length = msgLen)
    (hmsgBytes : readBytes mem msgPtr msgLen = msg) :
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
        (slhHashTrace pid isHT pkSeedPtr msgPtr msgLen outPtr)) ∧
      HashFrame mem mem' outPtr (paramOfId pid).n ∧
      readBytes mem' outPtr (paramOfId pid).n =
        slhHashSpec (paramOfId pid) isHT pkSeed layer tree.toNat typ kp w2 w3 msg := by
  let p := paramOfId pid
  let n := p.n
  let pBase := ADDR_PARAMS + pid * PARAM_STRIDE
  have hnCases : n = 16 ∨ n = 24 ∨ n = 32 := paramOfId_n_bounds hpid
  have hnLe32 : n ≤ 32 := by omega
  have houtSz' : outPtr + n ≤ mem.size := houtSz
  have hio : IO_END ≤ mem.size := hconst.2.1
  have hrow := hconst.2.2 pid hpid
  have hpBase32 : pBase < 2 ^ 32 := by simp [pBase, ADDR_PARAMS, PARAM_STRIDE]; omega
  let initArgs : List Val :=
    [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 isHT),
     .i32 (BitVec.ofNat 32 pkSeedPtr), .i32 (BitVec.ofNat 32 layer),
     .i64 tree, .i32 (BitVec.ofNat 32 typ), .i32 (BitVec.ofNat 32 kp),
     .i32 (BitVec.ofNat 32 w2), .i32 (BitVec.ofNat 32 w3),
     .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen),
     .i32 (BitVec.ofNat 32 outPtr)]
  let initLocs : Array Val := (initArgs ++ fnSlhHash.locals.map defaultVal).toArray
  have hinitSz : initLocs.size = 16 := by simp [initLocs, initArgs, fnSlhHash]
  let locs1 := initLocs.set! 12 (.i32 (BitVec.ofNat 32 pBase))
  let locs2 := locs1.set! 13 (.i32 (BitVec.ofNat 32 n))
  let locs3 := locs2.set! 14 (.i32 (BitVec.ofNat 32 (familyBit p)))
  have hlocs3Sz : locs3.size = 16 := by simp [locs3, locs2, locs1, hinitSz]
  have hpre : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem }
      (setParamBase 0 12 ++ loadParam32 12 P_OFF_N ++ [.localSet 13] ++
       loadParam32 12 P_OFF_FAMILY ++ [.localSet 14])
      .normal { stack := [], locals := locs3, mem := mem }
      [.load (pBase + P_OFF_N) 4, .load (pBase + P_OFF_FAMILY) 4] := by
    have hs0 := steps_setParamBase (mod := slhDsaModule) (paramIdLoc := 0) (pBaseLoc := 12)
      (pid := pid) (stk := []) (locs := initLocs) (mem := mem)
      (by simp [initLocs, initArgs]) (by omega)
    have hl12_1 : locs1[12]? = some (.i32 (BitVec.ofNat 32 pBase)) := by simp [locs1, hinitSz]
    have hs1 := steps_loadParam32 (mod := slhDsaModule) (pBaseLoc := 12) (off := P_OFF_N)
      (pBase := pBase) (stk := []) (locs := locs1) (mem := mem) hl12_1 hpBase32 hrow.2.1
    have hs2 : Steps slhDsaModule { stack := [.i32 (BitVec.ofNat 32 n)], locals := locs1, mem := mem }
        [.localSet 13] .normal { stack := [], locals := locs2, mem := mem } [] :=
      step_localSet (by simp [locs1, hinitSz]) (steps_nil _ _)
    have hl12_2 : locs2[12]? = some (.i32 (BitVec.ofNat 32 pBase)) := by
      simp [locs2, hl12_1]
    have hs3 := steps_loadParam32 (mod := slhDsaModule) (pBaseLoc := 12) (off := P_OFF_FAMILY)
      (pBase := pBase) (stk := []) (locs := locs2) (mem := mem) hl12_2 hpBase32 hrow.1
    have hs4 : Steps slhDsaModule { stack := [.i32 (BitVec.ofNat 32 (familyBit p))], locals := locs2, mem := mem }
        [.localSet 14] .normal { stack := [], locals := locs3, mem := mem } [] :=
      step_localSet (by simp [locs2, locs1, hinitSz]) (steps_nil _ _)
    simpa [List.append_assoc] using steps_append (steps_append (steps_append (steps_append hs0 hs1) hs2) hs3) hs4
  have hl1 : locs3[1]? = some (.i32 (BitVec.ofNat 32 isHT)) := by simp [locs3, locs2, locs1, initLocs, initArgs]
  have hl2 : locs3[2]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) := by simp [locs3, locs2, locs1, initLocs, initArgs]
  have hl3 : locs3[3]? = some (.i32 (BitVec.ofNat 32 layer)) := by simp [locs3, locs2, locs1, initLocs, initArgs]
  have hl4 : locs3[4]? = some (.i64 tree) := by simp [locs3, locs2, locs1, initLocs, initArgs]
  have hl5 : locs3[5]? = some (.i32 (BitVec.ofNat 32 typ)) := by simp [locs3, locs2, locs1, initLocs, initArgs]
  have hl6 : locs3[6]? = some (.i32 (BitVec.ofNat 32 kp)) := by simp [locs3, locs2, locs1, initLocs, initArgs]
  have hl7 : locs3[7]? = some (.i32 (BitVec.ofNat 32 w2)) := by simp [locs3, locs2, locs1, initLocs, initArgs]
  have hl8 : locs3[8]? = some (.i32 (BitVec.ofNat 32 w3)) := by simp [locs3, locs2, locs1, initLocs, initArgs]
  have hl9 : locs3[9]? = some (.i32 (BitVec.ofNat 32 msgPtr)) := by simp [locs3, locs2, locs1, initLocs, initArgs]
  have hl10 : locs3[10]? = some (.i32 (BitVec.ofNat 32 msgLen)) := by simp [locs3, locs2, locs1, initLocs, initArgs]
  have hl11 : locs3[11]? = some (.i32 (BitVec.ofNat 32 outPtr)) := by simp [locs3, locs2, locs1, initLocs, initArgs]
  have hl13 : locs3[13]? = some (.i32 (BitVec.ofNat 32 n)) := by
    simp [locs3, locs2, locs1, hinitSz]
  have hl14 : locs3[14]? = some (.i32 (BitVec.ofNat 32 (familyBit p))) := by
    simp [locs3, locs2, locs1, hinitSz]
  cases hfam : p.family with
  | shake =>
    obtain ⟨mem', locs', hbranch, hfr, hrb⟩ := fnSlhHash_shake_body
      pid isHT pkSeedPtr layer tree typ kp w2 w3 msgPtr msgLen outPtr mem pkSeed msg
      hpid hfam hconst hpkLo hpkSz hpk32 hmsgLo hmsgSz hmsg32 hmsgLen houtLo houtSz hout32
      hlayer htyp hkp hw2 hw3 hpkLen hpkBytes hmsgBytesLen hmsgBytes locs3 hlocs3Sz
      hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl13
    have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem }
        fnSlhHash.body .normal { stack := [], locals := locs', mem := mem' }
        (slhHashTrace pid isHT pkSeedPtr msgPtr msgLen outPtr) := by
      unfold fnSlhHash slhHashTrace; dsimp only; rw [hfam]
      have hnz : BitVec.ofNat 32 (familyBit p) ≠ 0#32 := by simp [familyBit, hfam]
      refine steps_append hpre ?_
      apply step_localGet hl14
      simpa [p, n, pBase, List.append_assoc] using steps_if_true_normal hnz hbranch
    exact ⟨mem', fun stk locs => steps_call_void (args := initArgs) fnSlhHash_lookup rfl rfl rfl (Or.inl rfl) hbody, hfr, hrb⟩
  | sha2 =>
    have hfamZ : BitVec.ofNat 32 (familyBit p) = 0#32 := by simp [familyBit, hfam]
    have hcond : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        [.localGet 1, .i32Eqz, .localGet 13, u32 16, .i32Eq, .i32Or]
        .normal { stack := [.i32 (if (isHT == 0 || n == 16) then 1#32 else 0#32)], locals := locs3, mem := mem } [] := by
      apply step_localGet hl1; apply step_i32Eqz
      apply step_localGet hl13; apply step_u32; apply step_i32Eq; apply step_i32Or
      have hEq : ((if BitVec.ofNat 32 isHT == 0#32 then 1#32 else 0#32) |||
          (if BitVec.ofNat 32 n == BitVec.ofNat 32 16 then 1#32 else 0#32)) =
          (if (isHT == 0 || n == 16) then 1#32 else 0#32) := by
        rcases hisHT with rfl | rfl <;> rcases hnCases with hn | hn | hn <;> simp [hn]
      rw [hEq]; exact steps_nil _ _
    have hpkN : (BitVec.ofNat 32 pkSeedPtr).toNat = pkSeedPtr := bv32_toNat_lt (by omega)
    have hnN : (BitVec.ofNat 32 n).toNat = n := bv32_toNat_lt (by omega)
    have hhiN : (BitVec.ofNat 32 ADDR_HASH_IN).toNat = ADDR_HASH_IN := by simp [ADDR_HASH_IN]
    have hhoN : (BitVec.ofNat 32 ADDR_HASH_OUT).toNat = ADDR_HASH_OUT := by simp [ADDR_HASH_OUT]
    have houtN : (BitVec.ofNat 32 outPtr).toNat = outPtr := bv32_toNat_lt (by omega)
    by_cases h256 : (isHT == 0 || n == 16) = true
    · let aPtr := ADDR_HASH_IN + 64
      have hsz256 : ADDR_HASH_IN + 86 + msgLen ≤ ADDR_HASH_OUT := by simp [ADDR_HASH_IN, ADDR_HASH_OUT]; omega
      obtain ⟨m1, hcp1, sz1, fr1, hrbPk1'⟩ := memCopy_ok (m := mem) (dst := ADDR_HASH_IN) (src := pkSeedPtr) (len := n) hpkSz (by simp [ADDR_HASH_IN, IO_END] at hio ⊢; omega)
      have hrbPk1 : readBytes m1 ADDR_HASH_IN n = pkSeed := by rw [hrbPk1', hpkBytes]
      obtain ⟨m2, hfl2, sz2, fr2, _⟩ := memFill_ok (m := m1) (dst := ADDR_HASH_IN + n) (b := 0#8) (len := 64 - n) (by simp [ADDR_HASH_IN, IO_END] at hio ⊢; omega)
      have hrbPad2 : readBytes m2 (ADDR_HASH_IN + n) (64 - n) = List.replicate (64 - n) 0#8 :=
        readBytes_replicate_of_memFill hfl2 (by simp [ADDR_HASH_IN, IO_END] at hio ⊢; omega)
      let locs4 := locs3.set! 15 (.i32 (BitVec.ofNat 32 aPtr))
      have hl4_15 : locs4[15]? = some (.i32 (BitVec.ofNat 32 aPtr)) := by simp [locs4, hlocs3Sz]
      have hlo4 : ∀ j, j < 15 → locs4[j]? = locs3[j]? := fun j hj => getElem?_set!_ne (by omega : 15 ≠ j)
      have hstA : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
          [u32 ADDR_HASH_IN, .localGet 2, .localGet 13, .memoryCopy,
           u32 ADDR_HASH_IN, .localGet 13, .i32Add, u32 0, u32 64, .localGet 13, .i32Sub, .memoryFill,
           u32 aPtr, .localSet 15]
          .normal { stack := [], locals := locs4, mem := m2 }
          [.copy ADDR_HASH_IN pkSeedPtr n, .fill (ADDR_HASH_IN + n) (64 - n)] := by
        have hsumN : (BitVec.ofNat 32 ADDR_HASH_IN + BitVec.ofNat 32 n).toNat = ADDR_HASH_IN + n := by
          rw [bv32_add]; exact bv32_toNat_lt (by simp [ADDR_HASH_IN]; omega)
        have hsubN : (BitVec.ofNat 32 64 - BitVec.ofNat 32 n).toNat = 64 - n := by
          rcases hnCases with hn | hn | hn <;> simp [hn]
        apply step_u32; apply step_localGet hl2; apply step_localGet hl13
        rw [show [WasmLeak.copy ADDR_HASH_IN pkSeedPtr n, .fill (ADDR_HASH_IN + n) (64 - n)] =
            [.copy (BitVec.ofNat 32 ADDR_HASH_IN).toNat (BitVec.ofNat 32 pkSeedPtr).toNat (BitVec.ofNat 32 n).toNat,
             .fill (BitVec.ofNat 32 ADDR_HASH_IN + BitVec.ofNat 32 n).toNat (BitVec.ofNat 32 64 - BitVec.ofNat 32 n).toNat] by simp [hhiN, hpkN, hnN, hsumN, hsubN]]
        apply step_memoryCopy (by rw [hhiN, hpkN, hnN]; exact hcp1)
        apply step_u32; apply step_localGet hl13; apply step_i32Add
        apply step_u32; apply step_u32; apply step_localGet hl13; apply step_i32Sub
        apply step_memFill (by simpa [hsumN, hsubN] using hfl2)
        apply step_u32; exact step_localSet (by omega) (steps_nil _ _)
      have hfr02 : MemEqOutside mem m2 ADDR_HASH_IN (ADDR_HASH_IN + 64) :=
        memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (by omega) fr1)
          (memEqOutside_mono (by omega) (by omega) fr2)
      have hmsg2 : readBytes m2 msgPtr msgLen = msg := by
        rw [readBytes_frame hfr02 (Or.inr (by simp [ADDR_HASH_IN, ADDR_HASH_OUT] at hmsgLo ⊢; omega)), hmsgBytes]
      obtain ⟨m3, hstB, sz3, fr3, hrbB⟩ := steps_write_compressed_adrs_and_msg
        aPtr layer tree typ kp w2 w3 msgPtr msgLen m2 msg
        (by simp [aPtr]) (by simp [aPtr, ADDR_HASH_IN, ADDR_HASH_OUT]; omega)
        hmsgLo (by omega) hmsg32 (by simp [ADDR_HASH_OUT, IO_END] at hio ⊢; omega)
        hlayer htyp hkp hw2 hw3 hmsg2 locs4
        (by rw [hlo4 3 (by omega)]; exact hl3) (by rw [hlo4 4 (by omega)]; exact hl4)
        (by rw [hlo4 5 (by omega)]; exact hl5) (by rw [hlo4 6 (by omega)]; exact hl6)
        (by rw [hlo4 7 (by omega)]; exact hl7) (by rw [hlo4 8 (by omega)]; exact hl8)
        (by rw [hlo4 9 (by omega)]; exact hl9) (by rw [hlo4 10 (by omega)]; exact hl10)
        hl4_15
      have hfr03 : MemEqOutside mem m3 ADDR_HASH_IN (ADDR_HASH_IN + 86 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (by omega) hfr02)
          (memEqOutside_mono (by simp [aPtr]) (by dsimp only [aPtr]; omega) fr3)
      have hconst3 : SlhConstantsOK m3 := hconst.preserve hfr03 (by simp [FULL_SCRATCH_BASE, ADDR_HASH_IN])
      let adrs : Spec.Adrs := { layer := layer, tree := tree.toNat, typ := typ, keypair := kp, word2 := w2, word3 := w3 }
      let fullIn := pkSeed ++ List.replicate (64 - n) 0#8 ++ adrs.compress ++ msg
      have hfullLen : fullIn.length = 86 + msgLen := by
        have hcomp : adrs.compress.length = 22 := by
          rw [show adrs.compress = _ from adrs_compress_eq layer tree typ kp w2 w3]
          simp [Spec.toByte]
        have hpkL : pkSeed.length = n := hpkLen
        have : fullIn.length = n + (64 - n) + 22 + msgLen := by
          simp [fullIn, hpkL, hcomp, hmsgBytesLen, Nat.add_assoc]
        omega
      have hfullBytes : readBytes m3 ADDR_HASH_IN (86 + msgLen) = fullIn := by
        have h1 : readBytes m3 ADDR_HASH_IN n = pkSeed := by
          have hf : MemEqOutside m1 m3 (ADDR_HASH_IN + n) (ADDR_HASH_IN + 86 + msgLen) :=
            memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (by omega) fr2)
              (memEqOutside_mono (by dsimp only [aPtr]; omega) (by dsimp only [aPtr]; omega) fr3)
          rw [readBytes_frame hf (Or.inl (by omega)), hrbPk1]
        have h2 : readBytes m3 (ADDR_HASH_IN + n) (64 - n) = List.replicate (64 - n) 0#8 := by
          rw [readBytes_frame fr3 (Or.inl (by dsimp only [aPtr]; omega)), hrbPad2]
        rw [show 86 + msgLen = 64 + (22 + msgLen) by omega, readBytes_append_eq,
            show (64 : Nat) = n + (64 - n) by omega, readBytes_append_eq, h1, h2]
        have hrbB' : readBytes m3 (ADDR_HASH_IN + 64) (22 + msgLen) = adrs.compress ++ msg := hrbB
        rw [show ADDR_HASH_IN + (n + (64 - n)) = ADDR_HASH_IN + 64 by omega, hrbB']
        simp [fullIn, List.append_assoc]
      have hm3Sz : m3.size = mem.size := hfr03.1.symm
      obtain ⟨m4, hsha, sz4, fr4, hrb4⟩ := slh_sha256_core_inner ADDR_HASH_IN (86 + msgLen) ADDR_HASH_OUT
        (by simp [ADDR_TAIL256, ADDR_HASH_IN]) (by simp [ADDR_HASH_IN]; omega) (by omega)
        (by simp [ADDR_TAIL256, ADDR_HASH_OUT]) (by simp [ADDR_HASH_OUT])
        m3 fullIn hconst3.1 hfullLen hfullBytes (by simp [ADDR_HASH_OUT, IO_END] at hio hsz256; omega)
        (by simp [IO_END] at hio; omega)
      have hm4Sz : m4.size = mem.size := by omega
      obtain ⟨m5, hcp5, sz5, fr5, hrbOut5⟩ := memCopy_ok (m := m4) (dst := outPtr) (src := ADDR_HASH_OUT) (len := n)
        (by simp [IO_END] at hio; omega) (by omega)
      have hrbOut : readBytes m5 outPtr n = slhHashSpec p isHT pkSeed layer tree.toNat typ kp w2 w3 msg := by
        rw [hrbOut5, ← readBytes_take_eq (len := 32) hnLe32, hrb4]
        unfold slhHashSpec Spec.F Spec.T
        split
        · simp [hfam, fullIn, adrs, toByte_zero, List.append_assoc, p, n]
        · have hn16 : p.n = 16 := by
            simp only [Bool.or_eq_true, beq_iff_eq] at h256
            rcases h256 with h0 | h16
            · contradiction
            · exact h16
          simp [hfam, hn16, fullIn, adrs, toByte_zero, List.append_assoc, p, n]
      have hstC : Steps slhDsaModule { stack := [], locals := locs4, mem := m3 }
          [u32 0, u32 0, u32 ADDR_HASH_IN, u32 86, .localGet 10, .i32Add, u32 ADDR_HASH_OUT,
           .call FN_SHA256_CORE_INNER,
           .localGet 11, u32 ADDR_HASH_OUT, .localGet 13, .memoryCopy]
          .normal { stack := [], locals := locs4, mem := m5 }
          (ProofSha256.sha256CoreInnerTrace 0 0 ADDR_HASH_IN (86 + msgLen) ADDR_HASH_OUT ++ [.copy outPtr ADDR_HASH_OUT n]) := by
        have h1 : Steps slhDsaModule { stack := [], locals := locs4, mem := m3 }
            [u32 0, u32 0, u32 ADDR_HASH_IN, u32 86, .localGet 10, .i32Add, u32 ADDR_HASH_OUT, .call FN_SHA256_CORE_INNER]
            .normal { stack := [], locals := locs4, mem := m4 }
            (ProofSha256.sha256CoreInnerTrace 0 0 ADDR_HASH_IN (86 + msgLen) ADDR_HASH_OUT) := by
          apply step_u32; apply step_u32; apply step_u32; apply step_u32
          apply step_localGet (by rw [hlo4 10 (by omega)]; exact hl10); apply step_i32Add
          rw [bv32_add]; apply step_u32; exact hsha [] locs4
        have h2 : Steps slhDsaModule { stack := [], locals := locs4, mem := m4 }
            [.localGet 11, u32 ADDR_HASH_OUT, .localGet 13, .memoryCopy]
            .normal { stack := [], locals := locs4, mem := m5 } [.copy outPtr ADDR_HASH_OUT n] := by
          apply step_localGet (by rw [hlo4 11 (by omega)]; exact hl11); apply step_u32
          apply step_localGet (by rw [hlo4 13 (by omega)]; exact hl13)
          rw [show [WasmLeak.copy outPtr ADDR_HASH_OUT n] = [.copy (BitVec.ofNat 32 outPtr).toNat (BitVec.ofNat 32 ADDR_HASH_OUT).toNat (BitVec.ofNat 32 n).toNat] by simp [houtN, hhoN, hnN]]
          apply step_memoryCopy (by simpa [houtN, hhoN, hnN] using hcp5)
          exact steps_nil _ _
        exact steps_append h1 h2
      have hhashFrame : HashFrame mem m5 outPtr n := by
        refine ⟨by omega, fun k hk h1 h2 => ?_⟩
        have hk' : k < 4096 ∨ (16384 ≤ k ∧ k < 16736) ∨ (16940 ≤ k ∧ k < 20480) ∨
            (24640 ≤ k ∧ (k < outPtr ∨ outPtr + n ≤ k)) := by
          simpa [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS, ADDR_HASH_IN, ADDR_HASH_OUT] using hk
        have e03 : mem[k]'h1 = m3[k]'(by omega) :=
          hfr03.2 k (by simp only [ADDR_HASH_IN, ADDR_HASH_OUT] at hsz256 ⊢; omega) h1 (by omega)
        have e34 : m3[k]'(by omega) = m4[k]'(by omega) := fr4.2 k
          (by simp only [ADDR_ST256, ADDR_TAIL256]; omega)
          (by simp only [ADDR_HASH_OUT]; omega) (by omega) (by omega)
        have e45 : m4[k]'(by omega) = m5[k]'h2 :=
          fr5.2 k (by simp only [ADDR_HASH_OUT] at houtLo; omega) (by omega) h2
        exact e03.trans (e34.trans e45)
      have hinner := steps_append (steps_append hstA (by simpa [aPtr, show ADDR_HASH_IN + 64 + 22 = ADDR_HASH_IN + 86 by omega] using hstB)) hstC
      have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem }
          fnSlhHash.body .normal { stack := [], locals := locs4, mem := m5 }
          (slhHashTrace pid isHT pkSeedPtr msgPtr msgLen outPtr) := by
        unfold fnSlhHash slhHashTrace; dsimp only; rw [hfam]; simp only [p, n, h256, ↓reduceIte]
        have hl14' : locs3[14]? = some (.i32 0#32) := by rw [hl14, hfamZ]
        refine steps_append hpre ?_
        apply step_localGet hl14'
        refine steps_if_false_normal ?_
        refine steps_append (by simpa [h256] using hcond) ?_
        simpa [p, n, pBase, aPtr, List.append_assoc] using
          steps_if_true_normal (by decide : (1#32 : BitVec 32) ≠ 0#32) hinner
      exact ⟨m5, fun stk locs => steps_call_void (args := initArgs) fnSlhHash_lookup rfl rfl rfl (Or.inl rfl) hbody,
        hhashFrame, hrbOut⟩
    · have h256F : (isHT == 0 || n == 16) = false := by cases h : (isHT == 0 || n == 16) <;> simp_all
      let aPtr := ADDR_HASH_IN + 128
      have hsz512 : ADDR_HASH_IN + 150 + msgLen ≤ ADDR_HASH_OUT := by simp [ADDR_HASH_IN, ADDR_HASH_OUT]; omega
      obtain ⟨m1, hcp1, sz1, fr1, hrbPk1'⟩ := memCopy_ok (m := mem) (dst := ADDR_HASH_IN) (src := pkSeedPtr) (len := n) hpkSz (by simp [ADDR_HASH_IN, IO_END] at hio ⊢; omega)
      have hrbPk1 : readBytes m1 ADDR_HASH_IN n = pkSeed := by rw [hrbPk1', hpkBytes]
      obtain ⟨m2, hfl2, sz2, fr2, _⟩ := memFill_ok (m := m1) (dst := ADDR_HASH_IN + n) (b := 0#8) (len := 128 - n) (by simp [ADDR_HASH_IN, IO_END] at hio ⊢; omega)
      have hrbPad2 : readBytes m2 (ADDR_HASH_IN + n) (128 - n) = List.replicate (128 - n) 0#8 :=
        readBytes_replicate_of_memFill hfl2 (by simp [ADDR_HASH_IN, IO_END] at hio ⊢; omega)
      let locs4 := locs3.set! 15 (.i32 (BitVec.ofNat 32 aPtr))
      have hl4_15 : locs4[15]? = some (.i32 (BitVec.ofNat 32 aPtr)) := by simp [locs4, hlocs3Sz]
      have hlo4 : ∀ j, j < 15 → locs4[j]? = locs3[j]? := fun j hj => getElem?_set!_ne (by omega : 15 ≠ j)
      have hstA : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
          [u32 ADDR_HASH_IN, .localGet 2, .localGet 13, .memoryCopy,
           u32 ADDR_HASH_IN, .localGet 13, .i32Add, u32 0, u32 128, .localGet 13, .i32Sub, .memoryFill,
           u32 aPtr, .localSet 15]
          .normal { stack := [], locals := locs4, mem := m2 }
          [.copy ADDR_HASH_IN pkSeedPtr n, .fill (ADDR_HASH_IN + n) (128 - n)] := by
        have hsumN : (BitVec.ofNat 32 ADDR_HASH_IN + BitVec.ofNat 32 n).toNat = ADDR_HASH_IN + n := by
          rw [bv32_add]; exact bv32_toNat_lt (by simp [ADDR_HASH_IN]; omega)
        have hsubN : (BitVec.ofNat 32 128 - BitVec.ofNat 32 n).toNat = 128 - n := by
          rcases hnCases with hn | hn | hn <;> simp [hn]
        apply step_u32; apply step_localGet hl2; apply step_localGet hl13
        rw [show [WasmLeak.copy ADDR_HASH_IN pkSeedPtr n, .fill (ADDR_HASH_IN + n) (128 - n)] =
            [.copy (BitVec.ofNat 32 ADDR_HASH_IN).toNat (BitVec.ofNat 32 pkSeedPtr).toNat (BitVec.ofNat 32 n).toNat,
             .fill (BitVec.ofNat 32 ADDR_HASH_IN + BitVec.ofNat 32 n).toNat (BitVec.ofNat 32 128 - BitVec.ofNat 32 n).toNat] by simp [hhiN, hpkN, hnN, hsumN, hsubN]]
        apply step_memoryCopy (by rw [hhiN, hpkN, hnN]; exact hcp1)
        apply step_u32; apply step_localGet hl13; apply step_i32Add
        apply step_u32; apply step_u32; apply step_localGet hl13; apply step_i32Sub
        apply step_memFill (by simpa [hsumN, hsubN] using hfl2)
        apply step_u32; exact step_localSet (by omega) (steps_nil _ _)
      have hfr02 : MemEqOutside mem m2 ADDR_HASH_IN (ADDR_HASH_IN + 128) :=
        memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (by omega) fr1)
          (memEqOutside_mono (by omega) (by omega) fr2)
      have hmsg2 : readBytes m2 msgPtr msgLen = msg := by
        rw [readBytes_frame hfr02 (Or.inr (by simp [ADDR_HASH_IN, ADDR_HASH_OUT] at hmsgLo ⊢; omega)), hmsgBytes]
      obtain ⟨m3, hstB, sz3, fr3, hrbB⟩ := steps_write_compressed_adrs_and_msg
        aPtr layer tree typ kp w2 w3 msgPtr msgLen m2 msg
        (by simp [aPtr]) (by simp [aPtr, ADDR_HASH_IN, ADDR_HASH_OUT]; omega)
        hmsgLo (by omega) hmsg32 (by simp [ADDR_HASH_OUT, IO_END] at hio ⊢; omega)
        hlayer htyp hkp hw2 hw3 hmsg2 locs4
        (by rw [hlo4 3 (by omega)]; exact hl3) (by rw [hlo4 4 (by omega)]; exact hl4)
        (by rw [hlo4 5 (by omega)]; exact hl5) (by rw [hlo4 6 (by omega)]; exact hl6)
        (by rw [hlo4 7 (by omega)]; exact hl7) (by rw [hlo4 8 (by omega)]; exact hl8)
        (by rw [hlo4 9 (by omega)]; exact hl9) (by rw [hlo4 10 (by omega)]; exact hl10)
        hl4_15
      have hfr03 : MemEqOutside mem m3 ADDR_HASH_IN (ADDR_HASH_IN + 150 + msgLen) :=
        memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (by omega) hfr02)
          (memEqOutside_mono (by simp [aPtr]) (by dsimp only [aPtr]; omega) fr3)
      have hconst3 : SlhConstantsOK m3 := hconst.preserve hfr03 (by simp [FULL_SCRATCH_BASE, ADDR_HASH_IN])
      let adrs : Spec.Adrs := { layer := layer, tree := tree.toNat, typ := typ, keypair := kp, word2 := w2, word3 := w3 }
      let fullIn := pkSeed ++ List.replicate (128 - n) 0#8 ++ adrs.compress ++ msg
      have hfullLen : fullIn.length = 150 + msgLen := by
        have hcomp : adrs.compress.length = 22 := by
          rw [show adrs.compress = _ from adrs_compress_eq layer tree typ kp w2 w3]
          simp [Spec.toByte]
        have hpkL : pkSeed.length = n := hpkLen
        have : fullIn.length = n + (128 - n) + 22 + msgLen := by
          simp [fullIn, hpkL, hcomp, hmsgBytesLen, Nat.add_assoc]
        omega
      have hfullBytes : readBytes m3 ADDR_HASH_IN (150 + msgLen) = fullIn := by
        have h1 : readBytes m3 ADDR_HASH_IN n = pkSeed := by
          have hf : MemEqOutside m1 m3 (ADDR_HASH_IN + n) (ADDR_HASH_IN + 150 + msgLen) :=
            memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (by omega) fr2)
              (memEqOutside_mono (by dsimp only [aPtr]; omega) (by dsimp only [aPtr]; omega) fr3)
          rw [readBytes_frame hf (Or.inl (by omega)), hrbPk1]
        have h2 : readBytes m3 (ADDR_HASH_IN + n) (128 - n) = List.replicate (128 - n) 0#8 := by
          rw [readBytes_frame fr3 (Or.inl (by dsimp only [aPtr]; omega)), hrbPad2]
        rw [show 150 + msgLen = 128 + (22 + msgLen) by omega, readBytes_append_eq,
            show (128 : Nat) = n + (128 - n) by omega, readBytes_append_eq, h1, h2]
        have hrbB' : readBytes m3 (ADDR_HASH_IN + 128) (22 + msgLen) = adrs.compress ++ msg := hrbB
        rw [show ADDR_HASH_IN + (n + (128 - n)) = ADDR_HASH_IN + 128 by omega, hrbB']
        simp [fullIn, List.append_assoc]
      have hm3Sz : m3.size = mem.size := hfr03.1.symm
      obtain ⟨m4, hsha, sz4, fr4, hrb4⟩ := slh_sha512_core_inner ADDR_HASH_IN (150 + msgLen) ADDR_HASH_OUT
        (by simp [ADDR_TAIL512, ADDR_HASH_IN]) (by simp [ADDR_HASH_IN]; omega) (by omega)
        (by simp [ADDR_TAIL512, ADDR_HASH_OUT]) (by simp [ADDR_HASH_OUT])
        m3 fullIn hconst3.1 hfullLen hfullBytes (by simp [ADDR_HASH_OUT, IO_END] at hio hsz512; omega)
        (by simp [IO_END] at hio; omega)
      have hm4Sz : m4.size = mem.size := by omega
      obtain ⟨m5, hcp5, sz5, fr5, hrbOut5⟩ := memCopy_ok (m := m4) (dst := outPtr) (src := ADDR_HASH_OUT) (len := n)
        (by simp [IO_END] at hio; omega) (by omega)
      have hrbOut : readBytes m5 outPtr n = slhHashSpec p isHT pkSeed layer tree.toNat typ kp w2 w3 msg := by
        rw [hrbOut5, ← readBytes_take_eq (len := 64) (by omega), hrb4]
        have hisHTnz : isHT ≠ 0 ∧ p.n ≠ 16 := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h256F
          exact h256F
        unfold slhHashSpec Spec.T
        simp [hisHTnz.1, hisHTnz.2, hfam, fullIn, adrs, toByte_zero, p, n, List.append_assoc]
      have hstC : Steps slhDsaModule { stack := [], locals := locs4, mem := m3 }
          [u32 0, u32 0, u32 ADDR_HASH_IN, u32 150, .localGet 10, .i32Add, u32 ADDR_HASH_OUT,
           .call FN_SHA512_CORE_INNER,
           .localGet 11, u32 ADDR_HASH_OUT, .localGet 13, .memoryCopy]
          .normal { stack := [], locals := locs4, mem := m5 }
          (ProofSha512.sha512CoreInnerTrace 0 0 ADDR_HASH_IN (150 + msgLen) ADDR_HASH_OUT ++ [.copy outPtr ADDR_HASH_OUT n]) := by
        have h1 : Steps slhDsaModule { stack := [], locals := locs4, mem := m3 }
            [u32 0, u32 0, u32 ADDR_HASH_IN, u32 150, .localGet 10, .i32Add, u32 ADDR_HASH_OUT, .call FN_SHA512_CORE_INNER]
            .normal { stack := [], locals := locs4, mem := m4 }
            (ProofSha512.sha512CoreInnerTrace 0 0 ADDR_HASH_IN (150 + msgLen) ADDR_HASH_OUT) := by
          apply step_u32; apply step_u32; apply step_u32; apply step_u32
          apply step_localGet (by rw [hlo4 10 (by omega)]; exact hl10); apply step_i32Add
          rw [bv32_add]; apply step_u32; exact hsha [] locs4
        have h2 : Steps slhDsaModule { stack := [], locals := locs4, mem := m4 }
            [.localGet 11, u32 ADDR_HASH_OUT, .localGet 13, .memoryCopy]
            .normal { stack := [], locals := locs4, mem := m5 } [.copy outPtr ADDR_HASH_OUT n] := by
          apply step_localGet (by rw [hlo4 11 (by omega)]; exact hl11); apply step_u32
          apply step_localGet (by rw [hlo4 13 (by omega)]; exact hl13)
          rw [show [WasmLeak.copy outPtr ADDR_HASH_OUT n] = [.copy (BitVec.ofNat 32 outPtr).toNat (BitVec.ofNat 32 ADDR_HASH_OUT).toNat (BitVec.ofNat 32 n).toNat] by simp [houtN, hhoN, hnN]]
          apply step_memoryCopy (by simpa [houtN, hhoN, hnN] using hcp5)
          exact steps_nil _ _
        exact steps_append h1 h2
      have hhashFrame : HashFrame mem m5 outPtr n := by
        refine ⟨by omega, fun k hk h1 h2 => ?_⟩
        have hk' : k < 4096 ∨ (16384 ≤ k ∧ k < 16736) ∨ (16940 ≤ k ∧ k < 20480) ∨
            (24640 ≤ k ∧ (k < outPtr ∨ outPtr + n ≤ k)) := by
          simpa [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS, ADDR_HASH_IN, ADDR_HASH_OUT] using hk
        have e03 : mem[k]'h1 = m3[k]'(by omega) :=
          hfr03.2 k (by simp only [ADDR_HASH_IN, ADDR_HASH_OUT] at hsz512 ⊢; omega) h1 (by omega)
        have e34 : m3[k]'(by omega) = m4[k]'(by omega) := fr4.2 k
          (by simp only [ADDR_ST512, ADDR_TAIL512]; omega)
          (by simp only [ADDR_HASH_OUT]; omega) (by omega) (by omega)
        have e45 : m4[k]'(by omega) = m5[k]'h2 :=
          fr5.2 k (by simp only [ADDR_HASH_OUT] at houtLo; omega) (by omega) h2
        exact e03.trans (e34.trans e45)
      have hinner := steps_append (steps_append hstA (by simpa [aPtr, show ADDR_HASH_IN + 128 + 22 = ADDR_HASH_IN + 150 by omega] using hstB)) hstC
      have hbody : Steps slhDsaModule { stack := [], locals := initLocs, mem := mem }
          fnSlhHash.body .normal { stack := [], locals := locs4, mem := m5 }
          (slhHashTrace pid isHT pkSeedPtr msgPtr msgLen outPtr) := by
        unfold fnSlhHash slhHashTrace; dsimp only; rw [hfam]; simp only [p, n, h256F, Bool.false_eq_true, ↓reduceIte]
        have hl14' : locs3[14]? = some (.i32 0#32) := by rw [hl14, hfamZ]
        refine steps_append hpre ?_
        apply step_localGet hl14'
        refine steps_if_false_normal ?_
        refine steps_append (by simpa [h256F] using hcond) ?_
        simpa [p, n, pBase, aPtr, List.append_assoc] using steps_if_false_normal hinner
      exact ⟨m5, fun stk locs => steps_call_void (args := initArgs) fnSlhHash_lookup rfl rfl rfl (Or.inl rfl) hbody,
        hhashFrame, hrbOut⟩

def slhHashContract : SlhHashContract where
  trace := slhHashTrace
  verified := fnSlhHash_verified

end Wasm.ProofSlhHash
