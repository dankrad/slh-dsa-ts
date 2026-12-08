import Wasm.ProofSlhWots

/-!
# SLH-DSA XMSS & Branchless Climb WebAssembly Proofs (`Wasm.ProofSlhXmss`)

Proves functional correctness, memory framing, and universal constant-time leakage traces for all
four XMSS WebAssembly functions in `Wasm.SlhDsaModule`:
1. `fnXmssNode_verified` (`FN_XMSS_NODE = 26`)
2. `fnClimb_verified` (`FN_CLIMB = 27`)
3. `fnXmssSignAndRoot_verified` (`FN_XMSS_SIGN_AND_ROOT = 28`)
4. `fnXmssPkFromSig_verified` (`FN_XMSS_PK_FROM_SIG = 29`)

All theorems are parameterized by `(H : SlhHashContract)`.
-/

namespace Wasm.ProofSlhXmss

open Wasm
open Wasm.Rules
open Wasm.ProofHelpers
open Wasm.PrimitivesModule
open Wasm.SlhDsaModule
open Wasm.SlhRules
open Wasm.ProofSlhBase
open Wasm.ProofSlhWots

/-! ## 1. Scratch Bounds, Framing, BitVec, and Byte Helpers -/

/-- Upper bound (exclusive) of climb scratch memory `[ADDR_CLIMB_PAIR .. ADDR_CLIMB_NODE + 32)`
    (= `[28864 .. 28960)`). -/
def CLIMB_SCRATCH_END : Nat := ADDR_CLIMB_NODE + 32

/-- Upper bound (exclusive) of all XMSS working scratch memory `[4096 .. 30208)`,
    covering hash, WOTS, climb, and the 1024-byte XMSS node stack `ADDR_NODE_STACK`. -/
def XMSS_SCRATCH_END : Nat := ADDR_NODE_STACK + 1024

private theorem xmss_layout_bounds :
    FULL_SCRATCH_BASE ≤ ADDR_HASH_OUT + 64 ∧
    ADDR_HASH_OUT + 64 ≤ WOTS_SCRATCH_END ∧
    WOTS_SCRATCH_END ≤ ADDR_CLIMB_PAIR ∧
    ADDR_CLIMB_PAIR + 64 = ADDR_CLIMB_NODE ∧
    ADDR_CLIMB_NODE + 32 = CLIMB_SCRATCH_END ∧
    CLIMB_SCRATCH_END ≤ ADDR_NODE_STACK ∧
    ADDR_NODE_STACK + 1024 = XMSS_SCRATCH_END ∧
    XMSS_SCRATCH_END ≤ IO_END ∧
    XMSS_SCRATCH_END < 2 ^ 32 := by
  decide

/-- ADRS with `layer` and `tree` set and all other fields zero. -/
def layerTreeAdrs (layer tree : Nat) : Spec.Adrs :=
  { Spec.Adrs.zero with layer := layer, tree := tree }

private theorem memEqOutside2_to_3_13 {m1 m2 lo1 hi1 lo2 hi2 lo3 hi3}
    (h : MemEqOutside2 m1 m2 lo1 hi1 lo3 hi3) :
    MemEqOutside3 m1 m2 lo1 hi1 lo2 hi2 lo3 hi3 :=
  ⟨h.size_eq, fun i o1 _ o3 h1 h2 => h.eq_out i o1 o3 h1 h2⟩

private theorem memEqOutside2_to_3_12 {m1 m2 lo1 hi1 lo2 hi2 lo3 hi3}
    (h : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2) :
    MemEqOutside3 m1 m2 lo1 hi1 lo2 hi2 lo3 hi3 :=
  ⟨h.size_eq, fun i o1 o2 _ h1 h2 => h.eq_out i o1 o2 h1 h2⟩

private theorem memEqOutside3_mono {m1 m2 lo1 hi1 lo2 hi2 lo3 hi3 lo1' hi1' lo2' hi2' lo3' hi3'}
    (h : MemEqOutside3 m1 m2 lo1 hi1 lo2 hi2 lo3 hi3)
    (hlo1 : lo1' ≤ lo1) (hhi1 : hi1 ≤ hi1')
    (hlo2 : lo2' ≤ lo2) (hhi2 : hi2 ≤ hi2')
    (hlo3 : lo3' ≤ lo3) (hhi3 : hi3 ≤ hi3') :
    MemEqOutside3 m1 m2 lo1' hi1' lo2' hi2' lo3' hi3' :=
  ⟨h.size_eq, fun i o1 o2 o3 => h.eq_out i (by omega) (by omega) (by omega)⟩

private theorem memEqOutside2_mono {m1 m2 lo1 hi1 lo2 hi2 lo1' hi1' lo2' hi2'}
    (h : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (hlo1 : lo1' ≤ lo1) (hhi1 : hi1 ≤ hi1')
    (hlo2 : lo2' ≤ lo2) (hhi2 : hi2 ≤ hi2') :
    MemEqOutside2 m1 m2 lo1' hi1' lo2' hi2' :=
  ⟨h.size_eq, fun i o1 o2 => h.eq_out i (by omega) (by omega)⟩

private theorem memEqOutside3_collapse_12 {m1 m2 lo1 hi1 lo2 hi2 lo3 hi3}
    (h : MemEqOutside3 m1 m2 lo1 hi1 lo2 hi2 lo3 hi3)
    (hlo : lo1 ≤ lo2) (hhi : hi2 ≤ hi1) :
    MemEqOutside2 m1 m2 lo1 hi1 lo3 hi3 :=
  ⟨h.size_eq, fun i o1 o3 => h.eq_out i o1 (by omega) o3⟩

private theorem memEqOutside3_merge_23 {m1 m2 lo1 hi1 lo2 hi2 lo3 hi3 hi23}
    (h : MemEqOutside3 m1 m2 lo1 hi1 lo2 hi2 lo3 hi3)
    (h2 : hi2 ≤ hi23) (h3l : lo2 ≤ lo3) (h3h : hi3 ≤ hi23) :
    MemEqOutside2 m1 m2 lo1 hi1 lo2 hi23 :=
  ⟨h.size_eq, fun i o1 o23 => h.eq_out i o1 (by omega) (by omega)⟩

private theorem readBytes_len (m : Mem) (src len : Nat) :
    (readBytes m src len).length = len := by
  simp [readBytes]

private theorem readBytes_take (m : Mem) (src total len : Nat) (h : len ≤ total) :
    (readBytes m src total).take len = readBytes m src len := by
  have htot : total = len + (total - len) := by omega
  rw [htot, readBytes_append, List.take_append_of_le_length (by simp [readBytes]),
      List.take_of_length_le (by simp [readBytes])]

private theorem readBytes_drop_take (m : Mem) (src total off len : Nat) (h : off + len ≤ total) :
    ((readBytes m src total).drop off).take len = readBytes m (src + off) len := by
  have htot : total = off + (len + (total - (off + len))) := by omega
  rw [htot, readBytes_append, readBytes_append]
  rw [List.drop_append_of_le_length (by simp [readBytes]),
      List.drop_eq_nil_of_le (by simp [readBytes]), List.nil_append]
  rw [List.take_append_of_le_length (by simp [readBytes]),
      List.take_of_length_le (by simp [readBytes])]

private theorem readBytes_block (p : Spec.Params) (m : Mem) (src total i : Nat)
    (h : (i + 1) * p.n ≤ total) :
    Spec.block p (readBytes m src total) i = readBytes m (src + i * p.n) p.n := by
  unfold Spec.block
  exact readBytes_drop_take m src total (i * p.n) p.n (by rw [Nat.succ_mul] at h; exact h)

private theorem readBytes_eq_of_blocks (m : Mem) (base blkLen : Nat) (f : Nat → Spec.Bytes) :
    ∀ count,
      (∀ j, j < count → readBytes m (base + j * blkLen) blkLen = f j) →
      readBytes m base (count * blkLen) = (List.range count).flatMap f
  | 0, _ => by simp [readBytes]
  | count + 1, hf => by
    rw [Nat.succ_mul, readBytes_append, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [readBytes_eq_of_blocks m base blkLen f count (fun j hj => hf j (by omega)),
        hf count (by omega)]

private theorem readBytes_ext_bytes {m : Mem} {base len : Nat} {bs : Spec.Bytes}
    (hlen : bs.length = len)
    (hb : ∀ i (hi : i < len), memLoad8 m (base + i) = .ok (bs[i]'(by omega))) :
    readBytes m base len = bs := by
  apply List.ext_getElem
  · simp [readBytes, hlen]
  · intro i h1 h2
    have hi : i < len := by simp [readBytes] at h1; exact h1
    have hload := hb i hi
    unfold memLoad8 at hload
    split at hload
    · rename_i hlt
      simp only [Except.ok.injEq] at hload
      simp only [readBytes, List.getElem_map, List.getElem_range, hlt, ↓reduceDIte]
      exact hload
    · cases hload

private theorem bv32_shl1 (a : Nat) :
    BitVec.ofNat 32 a <<< ((BitVec.ofNat 32 1).toNat % 32) = BitVec.ofNat 32 (2 * a) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 32 1).toNat % 32 = 1 := rfl
  rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.pow_one]
  calc (a % 2 ^ 32 * 2) % 2 ^ 32 = ((a % 2 ^ 32) * (2 % 2 ^ 32)) % 2 ^ 32 := by rfl
    _ = (a * 2) % 2 ^ 32 := (Nat.mul_mod a 2 (2 ^ 32)).symm
    _ = (2 * a) % 2 ^ 32 := by rw [Nat.mul_comm]

private theorem bv32_shrU {a s : Nat} (ha : a < 2 ^ 32) (hs : s < 32) :
    BitVec.ofNat 32 a >>> ((BitVec.ofNat 32 s).toNat % 32) = BitVec.ofNat 32 (a / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv32_toNat_lt (by omega : s < 2 ^ 32), Nat.mod_eq_of_lt hs,
      BitVec.toNat_ushiftRight, bv32_toNat_lt ha, Nat.shiftRight_eq_div_pow,
      bv32_toNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

private theorem bv32_and1 (a : Nat) :
    BitVec.ofNat 32 a &&& BitVec.ofNat 32 1 = BitVec.ofNat 32 (a % 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 32 1).toNat = 1 := rfl
  have hm : a % 2 < 2 ^ 32 := by have := Nat.mod_lt a (by decide : 0 < 2); omega
  rw [BitVec.toNat_and, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32),
      Nat.mod_eq_of_lt hm]

private theorem bv32_xor1 {a : Nat} (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 1 = BitVec.ofNat 32 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : a ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow ha (by decide)
  rw [BitVec.toNat_xor, bv32_toNat_lt ha, bv32_toNat_lt (by decide), bv32_toNat_lt hlt]

private theorem bv32_allOnes_eq : (BitVec.ofNat 32 0 - BitVec.ofNat 32 1) = BitVec.allOnes 32 := by
  decide

private theorem ct_swap_left (x y : BitVec 8) (bit : Nat) (hbit : bit = 0 ∨ bit = 1) :
    ((x.zeroExtend 32) ^^^
      (((x.zeroExtend 32) ^^^ (y.zeroExtend 32)) &&&
        (BitVec.ofNat 32 0 - BitVec.ofNat 32 bit))).truncate 8 =
      if bit = 0 then x else y := by
  rcases hbit with rfl | rfl
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have h0 : BitVec.ofNat 32 0 - BitVec.ofNat 32 0 = 0#32 := by decide
    rw [h0]
    simp [hk]
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [bv32_allOnes_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk32 : k < 32 := by omega
    simp only [getLsbD_truncate', BitVec.getLsbD_xor, BitVec.getLsbD_and,
      BitVec.getLsbD_allOnes, hk, hk32, decide_true, Bool.true_and, Bool.and_true]
    cases x.getLsbD k <;> cases y.getLsbD k <;> rfl

private theorem ct_swap_right (x y : BitVec 8) (bit : Nat) (hbit : bit = 0 ∨ bit = 1) :
    ((y.zeroExtend 32) ^^^
      (((x.zeroExtend 32) ^^^ (y.zeroExtend 32)) &&&
        (BitVec.ofNat 32 0 - BitVec.ofNat 32 bit))).truncate 8 =
      if bit = 0 then y else x := by
  rcases hbit with rfl | rfl
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have h0 : BitVec.ofNat 32 0 - BitVec.ofNat 32 0 = 0#32 := by decide
    rw [h0]
    simp [hk]
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [bv32_allOnes_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk32 : k < 32 := by omega
    simp only [getLsbD_truncate', BitVec.getLsbD_xor, BitVec.getLsbD_and,
      BitVec.getLsbD_allOnes, hk, hk32, decide_true, Bool.true_and, Bool.and_true]
    cases x.getLsbD k <;> cases y.getLsbD k <;> rfl

/-! ## 2. Parameter Table Properties & XMSS Spec Lemmas -/

private theorem spec_T_len {p : Spec.Params} (hv : p.Valid)
    (pkSeed : Spec.Bytes) (adrs : Spec.Adrs) (msg : Spec.Bytes) :
    (Spec.T p pkSeed adrs msg).length = p.n :=
  slhHashSpec_len (p := p) (isHT := 1) (layer := adrs.layer) (tree := adrs.tree)
    (typ := adrs.typ) (kp := adrs.keypair) (w2 := adrs.word2) (w3 := adrs.word3)
    (pkSeed := pkSeed) (msg := msg) hv

private theorem spec_H_len {p : Spec.Params} (hv : p.Valid)
    (pkSeed : Spec.Bytes) (adrs : Spec.Adrs) (msg : Spec.Bytes) :
    (Spec.H p pkSeed adrs msg).length = p.n :=
  spec_T_len hv pkSeed adrs msg

private theorem valid_xmss_props {p : Spec.Params} (hv : p.Valid)
    (h16 : 16 ≤ p.n) (h32 : p.n ≤ 32) (hlen : p.len ≤ 67) :
    p.Valid ∧
    16 ≤ p.n ∧ p.n ≤ 32 ∧
    p.len ≤ 67 ∧
    1 ≤ p.hp ∧ p.hp ≤ 9 ∧
    p.len * p.n ≤ 2144 ∧
    p.hp * p.n ≤ 288 ∧
    p.xmssSigBytes = p.len * p.n + p.hp * p.n ∧
    p.xmssSigBytes ≤ 2432 ∧
    2 ^ p.hp ≤ 512 := by
  have hhp1 : 1 ≤ p.hp := by have := hv.hp_pos; omega
  have hhp9 : p.hp ≤ 9 := hv.hp_le
  have hln : p.len * p.n ≤ 2144 :=
    Nat.le_trans (Nat.mul_le_mul hlen h32) (by decide)
  have hhn : p.hp * p.n ≤ 288 :=
    Nat.le_trans (Nat.mul_le_mul hhp9 h32) (by decide)
  have hsig : p.xmssSigBytes = p.len * p.n + p.hp * p.n := by
    simp [Spec.Params.xmssSigBytes, Nat.add_mul]
  have hpow : 2 ^ p.hp ≤ 512 := Nat.pow_le_pow_right (by decide) hhp9
  exact ⟨hv, h16, h32, hlen, hhp1, hhp9, hln, hhn, hsig, by omega, hpow⟩

theorem paramOfId_xmss_props {pid : Nat} (hpid : pid < 12) :
    let p := paramOfId pid
    p.Valid ∧
    16 ≤ p.n ∧ p.n ≤ 32 ∧
    p.len ≤ 67 ∧
    1 ≤ p.hp ∧ p.hp ≤ 9 ∧
    p.len * p.n ≤ 2144 ∧
    p.hp * p.n ≤ 288 ∧
    p.xmssSigBytes = p.len * p.n + p.hp * p.n ∧
    p.xmssSigBytes ≤ 2432 ∧
    2 ^ p.hp ≤ 512 := by
  have hv := paramOfId_valid hpid
  have hbounds : 16 ≤ (paramOfId pid).n ∧ (paramOfId pid).n ≤ 32 ∧ (paramOfId pid).len ≤ 67 := by
    match pid, hpid with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
      decide
    | _ + 12, h => omega
  exact valid_xmss_props hv hbounds.1 hbounds.2.1 hbounds.2.2

theorem xmssNode_len {p : Spec.Params} (hv : p.Valid)
    (skSeed : Spec.Bytes) (i z : Nat) (pkSeed : Spec.Bytes) (adrs : Spec.Adrs) :
    (Spec.xmssNode p skSeed i z pkSeed adrs).length = p.n := by
  induction z generalizing i with
  | zero =>
    unfold Spec.xmssNode Spec.wotsPkGen
    exact spec_T_len hv _ _ _
  | succ z _ =>
    unfold Spec.xmssNode
    exact spec_H_len hv _ _ _

private theorem nat_testBit_one_succ (k : Nat) : Nat.testBit 1 (k + 1) = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h2 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 * 1 := by omega
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 (Nat.two_pow_pos k)
      _ = 2 ^ (k + 1) := (Nat.pow_succ').symm
  rw [Nat.div_eq_of_lt (by omega)]
  rfl

private theorem nat_testBit_two_mul_succ (m k : Nat) :
    Nat.testBit (2 * m) (k + 1) = Nat.testBit m k := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
  have hd : (2 * m) / 2 = m := by omega
  rw [hd]

private theorem nat_testBit_two_mul_add1_succ (m k : Nat) :
    Nat.testBit (2 * m + 1) (k + 1) = Nat.testBit m k := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
  have hd : (2 * m + 1) / 2 = m := by omega
  rw [hd]

private theorem nat_xor1_even {q : Nat} (hq : q % 2 = 0) : q ^^^ 1 = q + 1 := by
  have hq2 : q = 2 * (q / 2) := by omega
  rw [hq2]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    simp [Nat.testBit_zero]
  | succ k' =>
    rw [nat_testBit_one_succ, nat_testBit_two_mul_succ, nat_testBit_two_mul_add1_succ, Bool.xor_false]

private theorem nat_xor1_odd {q : Nat} (hq : q % 2 = 1) : q ^^^ 1 = q - 1 := by
  have hq2 : q = 2 * (q / 2) + 1 := by omega
  rw [hq2]
  have hsub : 2 * (q / 2) + 1 - 1 = 2 * (q / 2) := by omega
  rw [hsub]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    simp [Nat.testBit_zero]
  | succ k' =>
    rw [nat_testBit_one_succ, nat_testBit_two_mul_add1_succ, nat_testBit_two_mul_succ, Bool.xor_false]

private theorem xor1_div_bound (idx j m : Nat) (hidx : idx < 2 ^ m) (hj : j < m) :
    (((idx / 2 ^ j) ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ m := by
  have hq_lt : idx / 2 ^ j < 2 ^ (m - j) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact hidx
  have h1_lt : 1 < 2 ^ (m - j) := by
    have : 2 ^ 1 ≤ 2 ^ (m - j) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hxor_lt : (idx / 2 ^ j) ^^^ 1 < 2 ^ (m - j) := Nat.xor_lt_two_pow hq_lt h1_lt
  calc (((idx / 2 ^ j) ^^^ 1) + 1) * 2 ^ j
      ≤ 2 ^ (m - j) * 2 ^ j := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hxor_lt)
    _ = 2 ^ m := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]

/-- Single fold step of `Spec.climb`. -/
private def climbStep (p : Spec.Params) (idx : Nat) (auth pkSeed : Spec.Bytes) (adrs : Spec.Adrs)
    (st : Spec.Bytes × Nat) (j : Nat) : Spec.Bytes × Nat :=
  let (node, ti) := st
  if (idx / 2 ^ j) % 2 = 0 then
    let ti := ti / 2
    (Spec.H p pkSeed { adrs with word2 := j + 1, word3 := ti } (node ++ Spec.block p auth j), ti)
  else
    let ti := (ti - 1) / 2
    (Spec.H p pkSeed { adrs with word2 := j + 1, word3 := ti } (Spec.block p auth j ++ node), ti)

private theorem climb_eq_foldl (p : Spec.Params) (baseNode : Spec.Bytes) (idx treeIdx : Nat)
    (auth : Spec.Bytes) (height : Nat) (pkSeed : Spec.Bytes) (adrs : Spec.Adrs) :
    Spec.climb p baseNode idx treeIdx auth height pkSeed adrs =
      ((List.range height).foldl (climbStep p idx auth pkSeed adrs) (baseNode, treeIdx)).1 :=
  rfl

private theorem climbFold_props (p : Spec.Params) (hv : p.Valid) (baseNode : Spec.Bytes)
    (hbaseLen : baseNode.length = p.n) (idx treeIdx height : Nat)
    (auth pkSeed : Spec.Bytes) (adrs : Spec.Adrs)
    (hpar : ∀ j, j < height → (treeIdx / 2 ^ j) % 2 = (idx / 2 ^ j) % 2) :
    ∀ k ≤ height,
      let st := (List.range k).foldl (climbStep p idx auth pkSeed adrs) (baseNode, treeIdx)
      st.1.length = p.n ∧ st.2 = treeIdx / 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [hbaseLen]
  | succ k ih =>
    intro hk
    obtain ⟨hlen, hti⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hst : (List.range k).foldl (climbStep p idx auth pkSeed adrs) (baseNode, treeIdx) = st at hlen hti ⊢
    have hpar_k := hpar k (by omega)
    unfold climbStep
    dsimp only
    split
    · refine ⟨spec_H_len hv _ _ _, ?_⟩
      rw [hti, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    · refine ⟨spec_H_len hv _ _ _, ?_⟩
      have hmod1 : (treeIdx / 2 ^ k) % 2 = 1 := by omega
      have hdiv : (treeIdx / 2 ^ k - 1) / 2 = (treeIdx / 2 ^ k) / 2 := by omega
      rw [hti, hdiv, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

/-- Climbing from leaf `xmssNode p skSeed leaf 0 pkSeed adrs` using sibling nodes
    `xmssNode p skSeed ((leaf / 2^j) ^^^ 1) j pkSeed adrs` for `j < z`
    produces `xmssNode p skSeed (leaf / 2^z) z pkSeed adrs`. -/
theorem climb_xmss_auth_eq_node (p : Spec.Params) (skSeed pkSeed auth : Spec.Bytes)
    (adrs : Spec.Adrs) (leaf : Nat) :
    ∀ z,
      (∀ j, j < z →
        Spec.block p auth j = Spec.xmssNode p skSeed ((leaf / 2 ^ j) ^^^ 1) j pkSeed adrs) →
      (List.range z).foldl
          (climbStep p leaf auth pkSeed (adrs.setTypeAndClear Spec.TREE))
          (Spec.xmssNode p skSeed leaf 0 pkSeed adrs, leaf) =
        (Spec.xmssNode p skSeed (leaf / 2 ^ z) z pkSeed adrs, leaf / 2 ^ z)
  | 0, _ => by simp
  | z + 1, hauth => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [climb_xmss_auth_eq_node p skSeed pkSeed auth adrs leaf z (fun j hj => hauth j (by omega))]
    unfold climbStep
    dsimp only
    have hblk := hauth z (by omega)
    rw [hblk]
    have hdiv : (leaf / 2 ^ z) / 2 = leaf / 2 ^ (z + 1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    split
    · rename_i hev
      have hx : (leaf / 2 ^ z) ^^^ 1 = 2 * (leaf / 2 ^ (z + 1)) + 1 := by
        rw [nat_xor1_even hev, ← hdiv]; omega
      have hq : leaf / 2 ^ z = 2 * (leaf / 2 ^ (z + 1)) := by
        rw [← hdiv]; omega
      rw [hdiv, hx]
      have hstep : Spec.xmssNode p skSeed (leaf / 2 ^ (z + 1)) (z + 1) pkSeed adrs =
          Spec.H p pkSeed { adrs.setTypeAndClear Spec.TREE with word2 := z + 1, word3 := leaf / 2 ^ (z + 1) }
            (Spec.xmssNode p skSeed (2 * (leaf / 2 ^ (z + 1))) z pkSeed adrs ++
             Spec.xmssNode p skSeed (2 * (leaf / 2 ^ (z + 1)) + 1) z pkSeed adrs) := rfl
      rw [hstep, ← hq]
    · rename_i hodd
      have hm1 : (leaf / 2 ^ z) % 2 = 1 := by omega
      have hsubdiv : (leaf / 2 ^ z - 1) / 2 = leaf / 2 ^ (z + 1) := by
        rw [← hdiv]
        generalize leaf / 2 ^ z = q at hm1 ⊢
        omega
      have hx : (leaf / 2 ^ z) ^^^ 1 = 2 * (leaf / 2 ^ (z + 1)) := by
        rw [nat_xor1_odd hm1, ← hdiv]; omega
      have hq : leaf / 2 ^ z = 2 * (leaf / 2 ^ (z + 1)) + 1 := by
        rw [← hdiv]; omega
      rw [hsubdiv, hx]
      have hstep : Spec.xmssNode p skSeed (leaf / 2 ^ (z + 1)) (z + 1) pkSeed adrs =
          Spec.H p pkSeed { adrs.setTypeAndClear Spec.TREE with word2 := z + 1, word3 := leaf / 2 ^ (z + 1) }
            (Spec.xmssNode p skSeed (2 * (leaf / 2 ^ (z + 1))) z pkSeed adrs ++
             Spec.xmssNode p skSeed (2 * (leaf / 2 ^ (z + 1)) + 1) z pkSeed adrs) := rfl
      rw [hstep, ← hq]

/-- Climbing from leaf `xmssNode p skSeed leaf 0 pkSeed adrs` through all `p.hp`
    authentication nodes yields the XMSS root `xmssNode p skSeed 0 p.hp pkSeed adrs`. -/
theorem climb_xmss_auth_eq_root (p : Spec.Params) (skSeed pkSeed auth : Spec.Bytes)
    (adrs : Spec.Adrs) (leaf : Nat) (hleaf : leaf < 2 ^ p.hp)
    (hauth : ∀ j, j < p.hp →
      Spec.block p auth j = Spec.xmssNode p skSeed ((leaf / 2 ^ j) ^^^ 1) j pkSeed adrs) :
    Spec.climb p (Spec.xmssNode p skSeed leaf 0 pkSeed adrs) leaf leaf auth p.hp pkSeed
        (adrs.setTypeAndClear Spec.TREE) =
      Spec.xmssNode p skSeed 0 p.hp pkSeed adrs := by
  rw [climb_eq_foldl, climb_xmss_auth_eq_node p skSeed pkSeed auth adrs leaf p.hp hauth]
  dsimp only
  rw [Nat.div_eq_of_lt hleaf]

/-! ## 3. `FN_XMSS_NODE` (`fnXmssNode`) -/

/-- Universal constant-time leakage trace of `FN_XMSS_NODE`.
    Depends only on `(H, pid, skSeedPtr, pkSeedPtr, height, outPtr)` — completely independent
    of `idx`, `layer`, `tree`, `skSeed`, and `pkSeed`. -/
def xmssNodeTrace (H : SlhHashContract)
    (pid skSeedPtr pkSeedPtr height outPtr : Nat) : List WasmLeak :=
  match height with
  | 0 => .br true :: wotsPkGenTrace H pid skSeedPtr pkSeedPtr outPtr
  | z + 1 =>
    let p := paramOfId pid
    let slot := ADDR_NODE_STACK + z * 64
    [.br false, .load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4] ++
    xmssNodeTrace H pid skSeedPtr pkSeedPtr z slot ++
    xmssNodeTrace H pid skSeedPtr pkSeedPtr z (slot + p.n) ++
    H.trace pid 1 pkSeedPtr slot (2 * p.n) outPtr

/-- Full verification of `FN_XMSS_NODE` (`fnXmssNode`). -/
theorem fnXmssNode_verified (H : SlhHashContract)
    (pid skSeedPtr pkSeedPtr layer : Nat) (tree : BitVec 64)
    (idx height outPtr : Nat)
    (mem : Mem) (skSeed pkSeed : Spec.Bytes)
    (hpid : pid < 12)
    (hconst : SlhConstantsOK mem)
    (hheight : height ≤ 16)
    (hidx : (idx + 1) * 2 ^ height ≤ 2 ^ 32)
    (hlayer : layer < 2 ^ 32)
    (hskBase : WOTS_SCRATCH_END ≤ skSeedPtr)
    (hskDisj : skSeedPtr + (paramOfId pid).n ≤ ADDR_NODE_STACK ∨
               ADDR_NODE_STACK + height * 64 ≤ skSeedPtr)
    (hskBound : skSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hsk32 : skSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hpkBase : WOTS_SCRATCH_END ≤ pkSeedPtr)
    (hpkDisj : pkSeedPtr + (paramOfId pid).n ≤ ADDR_NODE_STACK ∨
               ADDR_NODE_STACK + height * 64 ≤ pkSeedPtr)
    (hpkBound : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (houtBase : WOTS_SCRATCH_END ≤ outPtr)
    (houtBound : outPtr + (paramOfId pid).n ≤ mem.size)
    (hout32 : outPtr + (paramOfId pid).n < 2 ^ 32)
    (hskLen : skSeed.length = (paramOfId pid).n)
    (hskBytes : readBytes mem skSeedPtr (paramOfId pid).n = skSeed)
    (hpkLen : pkSeed.length = (paramOfId pid).n)
    (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 height) ::
                   .i32 (BitVec.ofNat 32 idx) :: .i64 tree ::
                   .i32 (BitVec.ofNat 32 layer) :: .i32 (BitVec.ofNat 32 pkSeedPtr) ::
                   .i32 (BitVec.ofNat 32 skSeedPtr) :: .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_XMSS_NODE] .normal { stack := stk, locals := locs, mem := mem' }
        (xmssNodeTrace H pid skSeedPtr pkSeedPtr height outPtr)) ∧
      SlhConstantsOK mem' ∧
      MemEqOutside3 mem mem' FULL_SCRATCH_BASE WOTS_SCRATCH_END
        ADDR_NODE_STACK (ADDR_NODE_STACK + height * 64)
        outPtr (outPtr + (paramOfId pid).n) ∧
      readBytes mem' outPtr (paramOfId pid).n =
        Spec.xmssNode (paramOfId pid) skSeed idx height pkSeed
          (layerTreeAdrs layer tree.toNat) := by
  have hfn : slhDsaModule.funcs[FN_XMSS_NODE]? = some fnXmssNode := rfl
  have hxp := paramOfId_xmss_props hpid
  let p := paramOfId pid
  have hpv : p.Valid := hxp.1
  have hpn32 : p.n ≤ 32 := hxp.2.2.1
  induction height generalizing idx outPtr mem with
  | zero =>
    have hidx32 : idx < 2 ^ 32 := by simp at hidx; omega
    obtain ⟨mem', hWots, hconst', hfrW, hresW⟩ :=
      fnWotsPkGen_verified H pid skSeedPtr pkSeedPtr layer tree idx outPtr mem skSeed pkSeed
        hpid hconst hskBase hskBound hsk32 hpkBase hpkBound hpk32
        houtBase houtBound hout32 hlayer hidx32 hskLen hskBytes hpkLen hpkBytes
    refine ⟨mem', ?_, hconst', memEqOutside2_to_3_13 hfrW, ?_⟩
    · intro stk locs
      let args : List Val :=
        [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 skSeedPtr),
         .i32 (BitVec.ofNat 32 pkSeedPtr), .i32 (BitVec.ofNat 32 layer),
         .i64 tree, .i32 (BitVec.ofNat 32 idx),
         .i32 (BitVec.ofNat 32 0), .i32 (BitVec.ofNat 32 outPtr)]
      let locs0 : Array Val := (args ++ fnXmssNode.locals.map defaultVal).toArray
      have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          fnXmssNode.body .normal { stack := [], locals := locs0, mem := mem' }
          (xmssNodeTrace H pid skSeedPtr pkSeedPtr 0 outPtr) := by
        unfold fnXmssNode xmssNodeTrace
        dsimp only
        apply step_localGet (v := .i32 (BitVec.ofNat 32 0)) (by rfl)
        apply step_i32Eqz
        have hz : (BitVec.ofNat 32 0 == 0#32) = true := rfl
        rw [hz]; simp only [↓reduceIte]
        apply steps_if_true_normal (by decide : (1#32 : BitVec 32) ≠ 0#32)
        apply step_localGet (v := .i32 (BitVec.ofNat 32 pid)) (by rfl)
        apply step_localGet (v := .i32 (BitVec.ofNat 32 skSeedPtr)) (by rfl)
        apply step_localGet (v := .i32 (BitVec.ofNat 32 pkSeedPtr)) (by rfl)
        apply step_localGet (v := .i32 (BitVec.ofNat 32 layer)) (by rfl)
        apply step_localGet (v := .i64 tree) (by rfl)
        apply step_localGet (v := .i32 (BitVec.ofNat 32 idx)) (by rfl)
        apply step_localGet (v := .i32 (BitVec.ofNat 32 outPtr)) (by rfl)
        exact hWots [] locs0
      exact steps_call_void hfn rfl rfl rfl (Or.inl rfl) hbody
    · exact hresW
  | succ z ih =>
    let slot := ADDR_NODE_STACK + z * 64
    have hmsz_io : IO_END ≤ mem.size := hconst.2.1
    have hslotBase : WOTS_SCRATCH_END ≤ slot := by
      simp only [slot, WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_NODE_STACK]; omega
    have hslot2n_le : slot + 2 * p.n ≤ ADDR_NODE_STACK + (z + 1) * 64 := by
      simp only [slot]; omega
    have hslotEnd_io : ADDR_NODE_STACK + (z + 1) * 64 ≤ IO_END := by
      simp only [ADDR_NODE_STACK, IO_END]; omega
    have hslot_sz : slot + p.n ≤ mem.size := by omega
    have hslot_32 : slot + p.n < 2 ^ 32 := by
      simp only [slot, ADDR_NODE_STACK]; omega
    have hslotR_Base : WOTS_SCRATCH_END ≤ slot + p.n := by omega
    have hslotR_sz : slot + p.n + p.n ≤ mem.size := by omega
    have hslotR_32 : slot + p.n + p.n < 2 ^ 32 := by
      simp only [slot, ADDR_NODE_STACK]; omega
    have hskDisj_z : skSeedPtr + p.n ≤ ADDR_NODE_STACK ∨ ADDR_NODE_STACK + z * 64 ≤ skSeedPtr := by
      rcases hskDisj with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hpkDisj_z : pkSeedPtr + p.n ≤ ADDR_NODE_STACK ∨ ADDR_NODE_STACK + z * 64 ≤ pkSeedPtr := by
      rcases hpkDisj with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hidxL : (2 * idx + 1) * 2 ^ z ≤ 2 ^ 32 := by
      have hpow : 2 ^ (z + 1) = 2 * 2 ^ z := Nat.pow_succ'
      rw [hpow] at hidx
      have hmul : (2 * idx + 1) * 2 ^ z ≤ (idx + 1) * (2 * 2 ^ z) := by
        have : (idx + 1) * (2 * 2 ^ z) = (2 * idx + 2) * 2 ^ z := by
          rw [← Nat.mul_assoc]; congr 1; omega
        rw [this]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hidxR : (2 * idx + 1 + 1) * 2 ^ z ≤ 2 ^ 32 := by
      have hpow : 2 ^ (z + 1) = 2 * 2 ^ z := Nat.pow_succ'
      rw [hpow] at hidx
      have : (2 * idx + 1 + 1) * 2 ^ z = (idx + 1) * (2 * 2 ^ z) := by
        rw [← Nat.mul_assoc]; congr 1; omega
      rw [this]; exact hidx
    have hidx32 : idx < 2 ^ 32 := by
      have hpow : 1 ≤ 2 ^ (z + 1) := Nat.two_pow_pos (z + 1)
      have : idx + 1 ≤ (idx + 1) * 2 ^ (z + 1) := Nat.le_mul_of_pos_right _ hpow
      omega
    -- Recursive call 1: left child at slot
    obtain ⟨m1, hCall1, hconst1, hfr1, hres1⟩ :=
      ih (2 * idx) slot mem hconst (by omega) hidxL hskDisj_z hskBound hpkDisj_z hpkBound
        hslotBase hslot_sz hslot_32 hskBytes hpkBytes
    have hfr1_m : MemEqOutside2 mem m1 FULL_SCRATCH_BASE WOTS_SCRATCH_END
        ADDR_NODE_STACK (ADDR_NODE_STACK + (z + 1) * 64) :=
      memEqOutside3_merge_23 hfr1 (by omega) (by simp only [slot]; omega) (by simp only [slot]; omega)
    have hsz1 : m1.size = mem.size := hfr1.size_eq.symm
    have hskBytes1 : readBytes m1 skSeedPtr p.n = skSeed := by
      rw [readBytes_frame2 hfr1_m (Or.inr hskBase) hskDisj, hskBytes]
    have hpkBytes1 : readBytes m1 pkSeedPtr p.n = pkSeed := by
      rw [readBytes_frame2 hfr1_m (Or.inr hpkBase) hpkDisj, hpkBytes]
    -- Recursive call 2: right child at slot + p.n
    obtain ⟨m2, hCall2, hconst2, hfr2, hres2⟩ :=
      ih (2 * idx + 1) (slot + p.n) m1 hconst1 (by omega) hidxR hskDisj_z (by omega)
        hpkDisj_z (by omega) hslotR_Base (by omega) hslotR_32 hskBytes1 hpkBytes1
    have hfr2_m : MemEqOutside2 m1 m2 FULL_SCRATCH_BASE WOTS_SCRATCH_END
        ADDR_NODE_STACK (ADDR_NODE_STACK + (z + 1) * 64) :=
      memEqOutside3_merge_23 hfr2 (by omega) (by simp only [slot]; omega) (by simp only [slot]; omega)
    have hfr12 : MemEqOutside2 mem m2 FULL_SCRATCH_BASE WOTS_SCRATCH_END
        ADDR_NODE_STACK (ADDR_NODE_STACK + (z + 1) * 64) :=
      memEqOutside2_trans hfr1_m hfr2_m
    have hsz2 : m2.size = mem.size := hfr12.size_eq.symm
    have hpkBytes2 : readBytes m2 pkSeedPtr p.n = pkSeed := by
      rw [readBytes_frame2 hfr12 (Or.inr hpkBase) hpkDisj, hpkBytes]
    have hleft2 : readBytes m2 slot p.n =
        Spec.xmssNode p skSeed (2 * idx) z pkSeed (layerTreeAdrs layer tree.toNat) := by
      rw [readBytes_frame3 hfr2 (Or.inr hslotBase) (Or.inr (by simp only [slot]; omega))
            (Or.inl (Nat.le_refl _)), hres1]
    have hpair2 : readBytes m2 slot (2 * p.n) =
        Spec.xmssNode p skSeed (2 * idx) z pkSeed (layerTreeAdrs layer tree.toNat) ++
        Spec.xmssNode p skSeed (2 * idx + 1) z pkSeed (layerTreeAdrs layer tree.toNat) := by
      have h2n : 2 * p.n = p.n + p.n := by omega
      rw [h2n, readBytes_append, hleft2, hres2]
    have hpairLen :
        (Spec.xmssNode p skSeed (2 * idx) z pkSeed (layerTreeAdrs layer tree.toNat) ++
         Spec.xmssNode p skSeed (2 * idx + 1) z pkSeed (layerTreeAdrs layer tree.toNat)).length =
          2 * p.n := by
      rw [List.length_append, xmssNode_len hpv, xmssNode_len hpv]; omega
    -- Final FN_SLH_HASH combining left ++ right
    obtain ⟨m3, hHash, hhf, hres3⟩ :=
      H.verified pid 1 pkSeedPtr layer tree Spec.TREE 0 (z + 1) idx slot (2 * p.n) outPtr
        m2 pkSeed
        (Spec.xmssNode p skSeed (2 * idx) z pkSeed (layerTreeAdrs layer tree.toNat) ++
         Spec.xmssNode p skSeed (2 * idx + 1) z pkSeed (layerTreeAdrs layer tree.toNat))
        hpid (Or.inr rfl) hconst2
        (by simp only [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hpkBase ⊢; omega)
        (by omega) hpk32
        (by simp only [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hslotBase ⊢; omega)
        (by omega) (by simp only [slot, ADDR_NODE_STACK]; omega) (by omega)
        (by simp only [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at houtBase ⊢; omega)
        (by omega) hout32
        hlayer (by simp [Spec.TREE]) (by decide) (by omega) hidx32
        hpkLen hpkBytes2 hpairLen hpair2
    have hconst3 : SlhConstantsOK m3 := hhf.preserve_const hconst2
    have hfr23 : MemEqOutside3 m2 m3 FULL_SCRATCH_BASE WOTS_SCRATCH_END
        ADDR_NODE_STACK (ADDR_NODE_STACK + (z + 1) * 64) outPtr (outPtr + p.n) :=
      memEqOutside2_to_3_13 (hashFrame_to_memEqOutside2_wots hhf)
    have hfrAll : MemEqOutside3 mem m3 FULL_SCRATCH_BASE WOTS_SCRATCH_END
        ADDR_NODE_STACK (ADDR_NODE_STACK + (z + 1) * 64) outPtr (outPtr + p.n) :=
      memEqOutside3_trans (memEqOutside2_to_3_12 hfr12) hfr23
    refine ⟨m3, ?_, hconst3, hfrAll, hres3⟩
    intro stk locs
    let args : List Val :=
      [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 skSeedPtr),
       .i32 (BitVec.ofNat 32 pkSeedPtr), .i32 (BitVec.ofNat 32 layer),
       .i64 tree, .i32 (BitVec.ofNat 32 idx),
       .i32 (BitVec.ofNat 32 (z + 1)), .i32 (BitVec.ofNat 32 outPtr)]
    let locs0 : Array Val := (args ++ fnXmssNode.locals.map defaultVal).toArray
    have hsz0 : locs0.size = 11 := rfl
    let pBase := ADDR_PARAMS + pid * PARAM_STRIDE
    let locs1 := locs0.set! 8 (.i32 (BitVec.ofNat 32 pBase))
    let locs2 := locs1.set! 9 (.i32 (BitVec.ofNat 32 p.n))
    let locs3 := locs2.set! 10 (.i32 (BitVec.ofNat 32 slot))
    have hpb32 : pBase < 2 ^ 32 := by simp [pBase, ADDR_PARAMS, PARAM_STRIDE]; omega
    have hloadN : memLoad32LE mem (pBase + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) :=
      (hconst.2.2 pid hpid).2.1
    have hstep1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 8) .normal { stack := [], locals := locs1, mem := mem } [] :=
      steps_setParamBase (by rfl) (by rw [hsz0]; decide)
    have hstep2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
        (loadParam32 8 P_OFF_N ++ [.localSet 9]) .normal
        { stack := [], locals := locs2, mem := mem } [.load (pBase + P_OFF_N) 4] := by
      unfold loadParam32; simp only [List.cons_append, List.nil_append]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pBase)) (by simp [locs1, hsz0])
      apply step_i32Load_off hpb32 hloadN
      exact step_localSet (by simp [locs1, hsz0]) (steps_nil _ _)
    have hstep3 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
        [u32 ADDR_NODE_STACK, .localGet 6, u32 1, .i32Sub, u32 64, .i32Mul, .i32Add, .localSet 10]
        .normal { stack := [], locals := locs3, mem := mem } [] := by
      apply step_u32
      apply step_localGet (v := .i32 (BitVec.ofNat 32 (z + 1))) (by simp [locs2, locs1, locs0, args])
      apply step_u32
      apply step_i32Sub
      rw [bv32_sub (by omega) (by omega), show z + 1 - 1 = z by omega]
      apply step_u32
      apply step_i32Mul
      rw [bv32_mul]
      apply step_i32Add
      rw [bv32_add]
      exact step_localSet (by simp [locs2, locs1, hsz0]) (steps_nil _ _)
    have hstep4 : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4,
         .localGet 5, u32 1, .i32Shl, .localGet 6, u32 1, .i32Sub, .localGet 10,
         .call FN_XMSS_NODE]
        .normal { stack := [], locals := locs3, mem := m1 }
        (xmssNodeTrace H pid skSeedPtr pkSeedPtr z slot) := by
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pid)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 skSeedPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pkSeedPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 layer)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i64 tree) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 idx)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_u32
      apply step_i32Shl
      rw [bv32_shl1]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 (z + 1))) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_u32
      apply step_i32Sub
      rw [bv32_sub (by omega) (by omega), show z + 1 - 1 = z by omega]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 slot)) (by simp [locs3, locs2, locs1, hsz0])
      exact hCall1 [] locs3
    have hstep5 : Steps slhDsaModule { stack := [], locals := locs3, mem := m1 }
        [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4,
         .localGet 5, u32 1, .i32Shl, u32 1, .i32Add, .localGet 6, u32 1, .i32Sub,
         .localGet 10, .localGet 9, .i32Add, .call FN_XMSS_NODE]
        .normal { stack := [], locals := locs3, mem := m2 }
        (xmssNodeTrace H pid skSeedPtr pkSeedPtr z (slot + p.n)) := by
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pid)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 skSeedPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pkSeedPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 layer)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i64 tree) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 idx)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_u32
      apply step_i32Shl
      rw [bv32_shl1]
      apply step_u32
      apply step_i32Add
      rw [bv32_add]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 (z + 1))) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_u32
      apply step_i32Sub
      rw [bv32_sub (by omega) (by omega), show z + 1 - 1 = z by omega]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 slot)) (by simp [locs3, locs2, locs1, hsz0])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 p.n)) (by simp [locs3, locs2, locs1, hsz0])
      apply step_i32Add
      rw [bv32_add]
      exact hCall2 [] locs3
    have hstep6 : Steps slhDsaModule { stack := [], locals := locs3, mem := m2 }
        [.localGet 0, u32 1, .localGet 2, .localGet 3, .localGet 4, u32 Spec.TREE, u32 0,
         .localGet 6, .localGet 5, .localGet 10, .localGet 9, u32 1, .i32Shl, .localGet 7,
         .call FN_SLH_HASH]
        .normal { stack := [], locals := locs3, mem := m3 }
        (H.trace pid 1 pkSeedPtr slot (2 * p.n) outPtr) := by
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pid)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_u32
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pkSeedPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 layer)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i64 tree) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_u32
      apply step_u32
      apply step_localGet (v := .i32 (BitVec.ofNat 32 (z + 1))) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 idx)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 slot)) (by simp [locs3, locs2, locs1, hsz0])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 p.n)) (by simp [locs3, locs2, locs1, hsz0])
      apply step_u32
      apply step_i32Shl
      rw [bv32_shl1]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 outPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      exact hHash [] locs3
    have helse : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 8 ++ loadParam32 8 P_OFF_N ++ [.localSet 9] ++
         [u32 ADDR_NODE_STACK, .localGet 6, u32 1, .i32Sub, u32 64, .i32Mul, .i32Add, .localSet 10,
          .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4,
          .localGet 5, u32 1, .i32Shl, .localGet 6, u32 1, .i32Sub, .localGet 10,
          .call FN_XMSS_NODE,
          .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4,
          .localGet 5, u32 1, .i32Shl, u32 1, .i32Add, .localGet 6, u32 1, .i32Sub,
          .localGet 10, .localGet 9, .i32Add, .call FN_XMSS_NODE,
          .localGet 0, u32 1, .localGet 2, .localGet 3, .localGet 4, u32 Spec.TREE, u32 0,
          .localGet 6, .localGet 5, .localGet 10, .localGet 9, u32 1, .i32Shl, .localGet 7,
          .call FN_SLH_HASH])
        .normal { stack := [], locals := locs3, mem := m3 }
        ([.load (pBase + P_OFF_N) 4] ++
         xmssNodeTrace H pid skSeedPtr pkSeedPtr z slot ++
         xmssNodeTrace H pid skSeedPtr pkSeedPtr z (slot + p.n) ++
         H.trace pid 1 pkSeedPtr slot (2 * p.n) outPtr) := by
      have ha := steps_append0 hstep1 hstep2
      have hb := steps_append_right0 ha hstep3
      have hc := steps_append hb hstep4
      have hd := steps_append hc hstep5
      have he := steps_append hd hstep6
      simpa [List.append_assoc] using he
    have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        fnXmssNode.body .normal { stack := [], locals := locs3, mem := m3 }
        (xmssNodeTrace H pid skSeedPtr pkSeedPtr (z + 1) outPtr) := by
      unfold fnXmssNode xmssNodeTrace
      dsimp only
      apply step_localGet (v := .i32 (BitVec.ofNat 32 (z + 1))) (by rfl)
      apply step_i32Eqz
      have hnz : (BitVec.ofNat 32 (z + 1) == 0#32) = false := bv32_ne_zero (by omega) (by omega)
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply steps_if_false_normal
      simpa [List.append_assoc, pBase, slot] using helse
    exact steps_call_void hfn rfl rfl rfl (Or.inl rfl) hbody

/-! ## 4. `FN_CLIMB` (`fnClimb`) -/

/-- Universal constant-time leakage trace of `FN_CLIMB`.
    Depends only on `(H, pid, nodePtr, authPtr, height, pkSeedPtr, outPtr)` — completely
    independent of `idx`, `treeIdx`, `layer`, `tree`, `typ`, `keypair`,
    `baseNode`, `auth`, and `pkSeed`. -/
def climbTrace (H : SlhHashContract)
    (pid nodePtr authPtr height pkSeedPtr outPtr : Nat) : List WasmLeak :=
  let p := paramOfId pid
  [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4,
   .copy ADDR_CLIMB_NODE nodePtr p.n] ++
  wasmForTrace height (fun j =>
    wasmForTrace p.n (fun b =>
      [.load (ADDR_CLIMB_NODE + b) 1,
       .load (authPtr + j * p.n + b) 1,
       .store (ADDR_CLIMB_PAIR + b) 1,
       .store (ADDR_CLIMB_PAIR + p.n + b) 1]) ++
    H.trace pid 1 pkSeedPtr ADDR_CLIMB_PAIR (2 * p.n) ADDR_CLIMB_NODE) ++
  [.copy outPtr ADDR_CLIMB_NODE p.n]

/-- Full verification of the branchless constant-time Merkle climb `FN_CLIMB` (`fnClimb`).
    Covers both XMSS (`typ = Spec.TREE`, `keypair = 0`, `treeIdx = idx`) and FORS
    (`typ = Spec.FORS_TREE`, `treeIdx = i * 2^a + idx`). -/
theorem fnClimb_verified (H : SlhHashContract)
    (pid nodePtr idx treeIdx authPtr height pkSeedPtr layer : Nat)
    (tree : BitVec 64) (typ keypair outPtr : Nat)
    (mem : Mem) (baseNode auth pkSeed : Spec.Bytes)
    (hpid : pid < 12)
    (hconst : SlhConstantsOK mem)
    (hheight : height < 32)
    (hidx32 : idx < 2 ^ 32)
    (htreeIdx32 : treeIdx < 2 ^ 32)
    (hpar : ∀ j, j < height → (treeIdx / 2 ^ j) % 2 = (idx / 2 ^ j) % 2)
    (hlayer : layer < 2 ^ 32)
    (htyp : typ < 2 ^ 32)
    (hkp : keypair < 2 ^ 32)
    (hnodeBound : nodePtr + (paramOfId pid).n ≤ mem.size)
    (hnode32 : nodePtr + (paramOfId pid).n < 2 ^ 32)
    (hauthBase : WOTS_SCRATCH_END ≤ authPtr)
    (hauthDisj : authPtr + height * (paramOfId pid).n ≤ ADDR_CLIMB_PAIR ∨
                 CLIMB_SCRATCH_END ≤ authPtr)
    (hauthBound : authPtr + height * (paramOfId pid).n ≤ mem.size)
    (hauth32 : authPtr + height * (paramOfId pid).n < 2 ^ 32)
    (hpkBase : WOTS_SCRATCH_END ≤ pkSeedPtr)
    (hpkDisj : pkSeedPtr + (paramOfId pid).n ≤ ADDR_CLIMB_PAIR ∨
               CLIMB_SCRATCH_END ≤ pkSeedPtr)
    (hpkBound : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (houtBase : FULL_SCRATCH_BASE ≤ outPtr)
    (houtBound : outPtr + (paramOfId pid).n ≤ mem.size)
    (hout32 : outPtr + (paramOfId pid).n < 2 ^ 32)
    (hbaseLen : baseNode.length = (paramOfId pid).n)
    (hbaseBytes : readBytes mem nodePtr (paramOfId pid).n = baseNode)
    (hauthLen : auth.length = height * (paramOfId pid).n)
    (hauthBytes : readBytes mem authPtr (height * (paramOfId pid).n) = auth)
    (hpkLen : pkSeed.length = (paramOfId pid).n)
    (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 keypair) ::
                   .i32 (BitVec.ofNat 32 typ) :: .i64 tree ::
                   .i32 (BitVec.ofNat 32 layer) :: .i32 (BitVec.ofNat 32 pkSeedPtr) ::
                   .i32 (BitVec.ofNat 32 height) :: .i32 (BitVec.ofNat 32 authPtr) ::
                   .i32 (BitVec.ofNat 32 treeIdx) :: .i32 (BitVec.ofNat 32 idx) ::
                   .i32 (BitVec.ofNat 32 nodePtr) :: .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_CLIMB] .normal { stack := stk, locals := locs, mem := mem' }
        (climbTrace H pid nodePtr authPtr height pkSeedPtr outPtr)) ∧
      SlhConstantsOK mem' ∧
      MemEqOutside3 mem mem' FULL_SCRATCH_BASE WOTS_SCRATCH_END
        ADDR_CLIMB_PAIR CLIMB_SCRATCH_END
        outPtr (outPtr + (paramOfId pid).n) ∧
      readBytes mem' outPtr (paramOfId pid).n =
        Spec.climb (paramOfId pid) baseNode idx treeIdx auth height pkSeed
          { layer := layer, tree := tree.toNat, typ := typ, keypair := keypair,
            word2 := 0, word3 := 0 } := by
  have hfn : slhDsaModule.funcs[FN_CLIMB]? = some fnClimb := rfl
  have hxp := paramOfId_xmss_props hpid
  let p := paramOfId pid
  have hpn_eq : p.n = (paramOfId pid).n := rfl
  have hhn_eq : height * p.n = height * (paramOfId pid).n := rfl
  have hlay := xmss_layout_bounds
  have hpv : p.Valid := hxp.1
  have hpn32 : p.n ≤ 32 := hxp.2.2.1
  let adrs0 : Spec.Adrs :=
    { layer := layer, tree := tree.toNat, typ := typ, keypair := keypair, word2 := 0, word3 := 0 }
  let args : List Val :=
    [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 nodePtr),
     .i32 (BitVec.ofNat 32 idx), .i32 (BitVec.ofNat 32 treeIdx),
     .i32 (BitVec.ofNat 32 authPtr), .i32 (BitVec.ofNat 32 height),
     .i32 (BitVec.ofNat 32 pkSeedPtr), .i32 (BitVec.ofNat 32 layer),
     .i64 tree, .i32 (BitVec.ofNat 32 typ),
     .i32 (BitVec.ofNat 32 keypair), .i32 (BitVec.ofNat 32 outPtr)]
  let locs0 : Array Val := (args ++ fnClimb.locals.map defaultVal).toArray
  have hsz0 : locs0.size = 21 := rfl
  let pBase := ADDR_PARAMS + pid * PARAM_STRIDE
  let locs1 := locs0.set! 12 (.i32 (BitVec.ofNat 32 pBase))
  let locs2 := locs1.set! 13 (.i32 (BitVec.ofNat 32 p.n))
  have hpb32 : pBase < 2 ^ 32 := by simp [pBase, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hloadN : memLoad32LE mem (pBase + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) :=
    (hconst.2.2 pid hpid).2.1
  have hmsz_io : IO_END ≤ mem.size := hconst.2.1
  have hclimb_sz : CLIMB_SCRATCH_END ≤ mem.size := by
    simp only [CLIMB_SCRATCH_END, ADDR_CLIMB_NODE, IO_END] at hmsz_io ⊢; omega
  have hnode_copy_dst : ADDR_CLIMB_NODE + p.n ≤ mem.size := by
    simp only [CLIMB_SCRATCH_END, ADDR_CLIMB_NODE] at hclimb_sz ⊢; omega
  -- Initial copy: nodePtr -> ADDR_CLIMB_NODE
  obtain ⟨m0, hm0Copy, hm0Sz, hfr0, hm0Node⟩ := memCopy_ok hnodeBound hnode_copy_dst
  have hfr0_2 : MemEqOutside2 mem m0 FULL_SCRATCH_BASE WOTS_SCRATCH_END
      ADDR_CLIMB_PAIR CLIMB_SCRATCH_END :=
    memEqOutside_to_2_right (memEqOutside_mono
      (by simp only [ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE]; omega)
      (by simp only [CLIMB_SCRATCH_END, ADDR_CLIMB_NODE]; omega) hfr0)
  have hconst0 : SlhConstantsOK m0 :=
    hconst.preserve hfr0 (by decide)
  have hstepPreamble : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      (setParamBase 0 12 ++ loadParam32 12 P_OFF_N ++ [.localSet 13] ++
       [u32 ADDR_CLIMB_NODE, .localGet 1, .localGet 13, .memoryCopy])
      .normal { stack := [], locals := locs2, mem := m0 }
      [.load (pBase + P_OFF_N) 4, .copy ADDR_CLIMB_NODE nodePtr p.n] := by
    have h1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 12) .normal { stack := [], locals := locs1, mem := mem } [] :=
      steps_setParamBase (by rfl) (by rw [hsz0]; decide)
    have h2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
        (loadParam32 12 P_OFF_N ++ [.localSet 13]) .normal
        { stack := [], locals := locs2, mem := mem } [.load (pBase + P_OFF_N) 4] := by
      unfold loadParam32; simp only [List.cons_append, List.nil_append]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pBase)) (by simp [locs1, hsz0])
      apply step_i32Load_off hpb32 hloadN
      exact step_localSet (by simp [locs1, hsz0]) (steps_nil _ _)
    have h3 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
        [u32 ADDR_CLIMB_NODE, .localGet 1, .localGet 13, .memoryCopy]
        .normal { stack := [], locals := locs2, mem := m0 }
        [.copy ADDR_CLIMB_NODE nodePtr p.n] := by
      apply step_u32
      apply step_localGet (v := .i32 (BitVec.ofNat 32 nodePtr)) (by simp [locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 p.n)) (by simp [locs2, locs1, hsz0])
      have hcn : (BitVec.ofNat 32 ADDR_CLIMB_NODE).toNat = ADDR_CLIMB_NODE := by decide
      have hnp : (BitVec.ofNat 32 nodePtr).toNat = nodePtr := bv32_toNat_lt (by omega)
      have hpn : (BitVec.ofNat 32 p.n).toNat = p.n := bv32_toNat_lt (by omega)
      have hc' : memCopy mem (BitVec.ofNat 32 ADDR_CLIMB_NODE).toNat
          (BitVec.ofNat 32 nodePtr).toNat (BitVec.ofNat 32 p.n).toNat = .ok m0 := by
        rw [hcn, hnp, hpn]; exact hm0Copy
      have hmc := step_memoryCopy hc' (steps_nil slhDsaModule { stack := [], locals := locs2, mem := m0 })
      rw [hcn, hnp, hpn] at hmc
      exact hmc
    have ha := steps_append0 h1 h2
    have hb := steps_append ha h3
    simpa [List.append_assoc] using hb
  -- Outer loop: j = 0 .. height
  let stAt (j : Nat) : Spec.Bytes × Nat :=
    (List.range j).foldl (climbStep p idx auth pkSeed adrs0) (baseNode, treeIdx)
  let OuterInv (j : Nat) (locs : Array Val) (m : Mem) : Prop :=
    locs[0]? = some (.i32 (BitVec.ofNat 32 pid)) ∧
    locs[2]? = some (.i32 (BitVec.ofNat 32 idx)) ∧
    locs[3]? = some (.i32 (BitVec.ofNat 32 (stAt j).2)) ∧
    locs[4]? = some (.i32 (BitVec.ofNat 32 authPtr)) ∧
    locs[5]? = some (.i32 (BitVec.ofNat 32 height)) ∧
    locs[6]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) ∧
    locs[7]? = some (.i32 (BitVec.ofNat 32 layer)) ∧
    locs[8]? = some (.i64 tree) ∧
    locs[9]? = some (.i32 (BitVec.ofNat 32 typ)) ∧
    locs[10]? = some (.i32 (BitVec.ofNat 32 keypair)) ∧
    locs[11]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
    locs[13]? = some (.i32 (BitVec.ofNat 32 p.n)) ∧
    SlhConstantsOK m ∧
    MemEqOutside2 mem m FULL_SCRATCH_BASE WOTS_SCRATCH_END ADDR_CLIMB_PAIR CLIMB_SCRATCH_END ∧
    readBytes m ADDR_CLIMB_NODE p.n = (stAt j).1
  let outerTr (j : Nat) : List WasmLeak :=
    wasmForTrace p.n (fun b =>
      [.load (ADDR_CLIMB_NODE + b) 1,
       .load (authPtr + j * p.n + b) 1,
       .store (ADDR_CLIMB_PAIR + b) 1,
       .store (ADDR_CLIMB_PAIR + p.n + b) 1]) ++
    H.trace pid 1 pkSeedPtr ADDR_CLIMB_PAIR (2 * p.n) ADDR_CLIMB_NODE
  have houterBound : ∀ j ≤ height, ∀ locs m, OuterInv j locs m → locs.size = 21 →
      Steps slhDsaModule { stack := [.i32 (BitVec.ofNat 32 j)], locals := locs, mem := m }
        [.localGet 5] .normal
        { stack := [.i32 (BitVec.ofNat 32 height), .i32 (BitVec.ofNat 32 j)], locals := locs, mem := m } [] := by
    intro j _ locs m hinv _
    exact step_localGet hinv.2.2.2.2.1 (steps_nil _ _)
  have houterStep : ∀ j < height, ∀ locs m,
      OuterInv j locs m → locs.size = 21 → locs[14]? = some (.i32 (BitVec.ofNat 32 j)) →
      ∃ locs' m',
        Steps slhDsaModule { stack := [], locals := locs, mem := m }
          (([.localGet 2, .localGet 14, .i32ShrU, u32 1, .i32And, .localSet 15,
             u32 0, .localGet 15, .i32Sub, .localSet 16,
             .localGet 3, .localGet 15, .i32Sub, u32 1, .i32ShrU, .localSet 3] ++
            wasmFor 17 [.localGet 13]
              [u32 ADDR_CLIMB_NODE, .localGet 17, .i32Add, .i32Load8U 0, .localSet 18,
               .localGet 4, .localGet 14, .localGet 13, .i32Mul, .i32Add, .localGet 17, .i32Add,
               .i32Load8U 0, .localSet 19,
               .localGet 18, .localGet 19, .i32Xor, .localGet 16, .i32And, .localSet 20,
               u32 ADDR_CLIMB_PAIR, .localGet 17, .i32Add,
               .localGet 18, .localGet 20, .i32Xor, .i32Store8 0,
               u32 ADDR_CLIMB_PAIR, .localGet 13, .i32Add, .localGet 17, .i32Add,
               .localGet 19, .localGet 20, .i32Xor, .i32Store8 0]) ++
           [.localGet 0, u32 1, .localGet 6, .localGet 7, .localGet 8,
            .localGet 9, .localGet 10, .localGet 14, u32 1, .i32Add, .localGet 3,
            u32 ADDR_CLIMB_PAIR, .localGet 13, u32 1, .i32Shl, u32 ADDR_CLIMB_NODE,
            .call FN_SLH_HASH])
          .normal { stack := [], locals := locs', mem := m' } (outerTr j) ∧
        locs'.size = 21 ∧
        locs'[14]? = some (.i32 (BitVec.ofNat 32 j)) ∧
        OuterInv (j + 1) (locs'.set! 14 (.i32 (BitVec.ofNat 32 (j + 1)))) m' := by
    intro j hj locs m hinv hsz hloc14
    rcases hinv with ⟨hl0, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl13,
      hconstM, hfrM, hnodeM⟩
    have hpropsJ := climbFold_props p hpv baseNode hbaseLen idx treeIdx height auth pkSeed adrs0 hpar j (by omega)
    have hnodeLen : (stAt j).1.length = p.n := hpropsJ.1
    have htiEq : (stAt j).2 = treeIdx / 2 ^ j := hpropsJ.2
    have hti32 : (stAt j).2 < 2 ^ 32 := by
      rw [htiEq]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) htreeIdx32
    let bit := (idx / 2 ^ j) % 2
    have hbit01 : bit = 0 ∨ bit = 1 := by simp only [bit]; omega
    have hbit_le_ti : bit ≤ (stAt j).2 := by
      have hpj := hpar j hj
      rw [htiEq]
      simp only [bit] at hbit01 ⊢
      omega
    let ti' := ((stAt j).2 - bit) / 2
    have hti'_eq : ti' = (stAt (j + 1)).2 := by
      have hstep : stAt (j + 1) = climbStep p idx auth pkSeed adrs0 (stAt j) j := by
        simp only [stAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep]
      unfold climbStep
      dsimp only
      rcases hbit01 with hb0 | hb1
      · have hev : (idx / 2 ^ j) % 2 = 0 := hb0
        simp [ti', bit, hev]
      · have hne : ¬((idx / 2 ^ j) % 2 = 0) := by omega
        have hb1' : idx / 2 ^ j % 2 = 1 := hb1
        simp [ti', bit, hb1']
    let maskVal : BitVec 32 := BitVec.ofNat 32 0 - BitVec.ofNat 32 bit
    let locsA := ((locs.set! 15 (.i32 (BitVec.ofNat 32 bit))).set! 16 (.i32 maskVal)).set! 3
      (.i32 (BitVec.ofNat 32 ti'))
    have hszA : locsA.size = 21 := by simp [locsA, hsz]
    -- Step 1: compute bit, mask, updated treeIdx
    have hpre : Steps slhDsaModule { stack := [], locals := locs, mem := m }
        [.localGet 2, .localGet 14, .i32ShrU, u32 1, .i32And, .localSet 15,
         u32 0, .localGet 15, .i32Sub, .localSet 16,
         .localGet 3, .localGet 15, .i32Sub, u32 1, .i32ShrU, .localSet 3]
        .normal { stack := [], locals := locsA, mem := m } [] := by
      apply step_localGet hl2
      apply step_localGet hloc14
      apply step_i32ShrU
      rw [bv32_shrU hidx32 (by omega)]
      apply step_u32
      apply step_i32And
      rw [bv32_and1]
      apply step_localSet (by omega)
      apply step_u32
      apply step_localGet (v := .i32 (BitVec.ofNat 32 bit)) (by simp [bit, hsz])
      apply step_i32Sub
      apply step_localSet (by simp [hsz])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 (stAt j).2)) (by
        rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl3)
      apply step_localGet (v := .i32 (BitVec.ofNat 32 bit)) (by
        rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)])
      apply step_i32Sub
      rw [bv32_sub hti32 hbit_le_ti]
      apply step_u32
      apply step_i32ShrU
      rw [bv32_shrU (by omega) (by decide), Nat.pow_one]
      exact step_localSet (by simp [hsz]) (steps_nil _ _)
    -- Auth sibling at step j
    have hauthM : readBytes m authPtr (height * p.n) = auth := by
      rw [readBytes_frame2 hfrM (Or.inr hauthBase) hauthDisj, hauthBytes]
    have hauthOff : (j + 1) * p.n ≤ height * p.n :=
      Nat.mul_le_mul_right p.n (by omega)
    let sib := Spec.block p auth j
    have hsibBytes : readBytes m (authPtr + j * p.n) p.n = sib := by
      simp only [sib]
      rw [← hauthM, readBytes_block p m authPtr (height * p.n) j hauthOff]
    have hsibLen : sib.length = p.n := by
      rw [← hsibBytes, readBytes_len]
    have hmSz : m.size = mem.size := hfrM.size_eq.symm
    let leftBytes := if bit = 0 then (stAt j).1 else sib
    let rightBytes := if bit = 0 then sib else (stAt j).1
    have hleftLen : leftBytes.length = p.n := by
      rcases hbit01 with h | h <;> simp [leftBytes, h, hnodeLen, hsibLen]
    have hrightLen : rightBytes.length = p.n := by
      rcases hbit01 with h | h <;> simp [rightBytes, h, hnodeLen, hsibLen]
    -- Step 2: inner branchless byte-swap loop (b = 0 .. p.n)
    let InnerInv (b : Nat) (locsI : Array Val) (mI : Mem) : Prop :=
      locsI[0]? = some (.i32 (BitVec.ofNat 32 pid)) ∧
      locsI[2]? = some (.i32 (BitVec.ofNat 32 idx)) ∧
      locsI[3]? = some (.i32 (BitVec.ofNat 32 ti')) ∧
      locsI[4]? = some (.i32 (BitVec.ofNat 32 authPtr)) ∧
      locsI[5]? = some (.i32 (BitVec.ofNat 32 height)) ∧
      locsI[6]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) ∧
      locsI[7]? = some (.i32 (BitVec.ofNat 32 layer)) ∧
      locsI[8]? = some (.i64 tree) ∧
      locsI[9]? = some (.i32 (BitVec.ofNat 32 typ)) ∧
      locsI[10]? = some (.i32 (BitVec.ofNat 32 keypair)) ∧
      locsI[11]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
      locsI[13]? = some (.i32 (BitVec.ofNat 32 p.n)) ∧
      locsI[14]? = some (.i32 (BitVec.ofNat 32 j)) ∧
      locsI[16]? = some (.i32 maskVal) ∧
      MemEqOutside m mI ADDR_CLIMB_PAIR (ADDR_CLIMB_PAIR + 2 * p.n) ∧
      (∀ i (hi : i < b) (hin : i < p.n),
        memLoad8 mI (ADDR_CLIMB_PAIR + i) = .ok (leftBytes[i]'(by omega)) ∧
        memLoad8 mI (ADDR_CLIMB_PAIR + p.n + i) = .ok (rightBytes[i]'(by omega)))
    have hinnerBound : ∀ b ≤ p.n, ∀ locsI mI, InnerInv b locsI mI → locsI.size = 21 →
        Steps slhDsaModule { stack := [.i32 (BitVec.ofNat 32 b)], locals := locsI, mem := mI }
          [.localGet 13] .normal
          { stack := [.i32 (BitVec.ofNat 32 p.n), .i32 (BitVec.ofNat 32 b)], locals := locsI, mem := mI } [] := by
      intro b _ locsI mI hi _
      exact step_localGet hi.2.2.2.2.2.2.2.2.2.2.2.1 (steps_nil _ _)
    have hinnerStep : ∀ b < p.n, ∀ locsI mI,
        InnerInv b locsI mI → locsI.size = 21 → locsI[17]? = some (.i32 (BitVec.ofNat 32 b)) →
        ∃ locsI' mI',
          Steps slhDsaModule { stack := [], locals := locsI, mem := mI }
            [u32 ADDR_CLIMB_NODE, .localGet 17, .i32Add, .i32Load8U 0, .localSet 18,
             .localGet 4, .localGet 14, .localGet 13, .i32Mul, .i32Add, .localGet 17, .i32Add,
             .i32Load8U 0, .localSet 19,
             .localGet 18, .localGet 19, .i32Xor, .localGet 16, .i32And, .localSet 20,
             u32 ADDR_CLIMB_PAIR, .localGet 17, .i32Add,
             .localGet 18, .localGet 20, .i32Xor, .i32Store8 0,
             u32 ADDR_CLIMB_PAIR, .localGet 13, .i32Add, .localGet 17, .i32Add,
             .localGet 19, .localGet 20, .i32Xor, .i32Store8 0]
            .normal { stack := [], locals := locsI', mem := mI' }
            [.load (ADDR_CLIMB_NODE + b) 1,
             .load (authPtr + j * p.n + b) 1,
             .store (ADDR_CLIMB_PAIR + b) 1,
             .store (ADDR_CLIMB_PAIR + p.n + b) 1] ∧
          locsI'.size = 21 ∧
          locsI'[17]? = some (.i32 (BitVec.ofNat 32 b)) ∧
          InnerInv (b + 1) (locsI'.set! 17 (.i32 (BitVec.ofNat 32 (b + 1)))) mI' := by
      intro b hb locsI mI hi hszI hloc17
      rcases hi with ⟨i0, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i13, i14, i16, hfrI, hbytesI⟩
      have hmISz : mI.size = mem.size := by rw [← hfrI.size_eq, hmSz]
      have hpair_le_node : ADDR_CLIMB_PAIR + 2 * p.n ≤ ADDR_CLIMB_NODE := by
        simp only [ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE]; omega
      -- Read byte b of node and sib
      have hnb_m : memLoad8 m (ADDR_CLIMB_NODE + b) = .ok ((stAt j).1[b]'(by omega)) :=
        memLoad8_of_readBytes (by omega) (by rw [hnodeLen]; exact hnodeM) (by omega)
      have hnb_mI : memLoad8 mI (ADDR_CLIMB_NODE + b) = .ok ((stAt j).1[b]'(by omega)) := by
        rw [memLoad8_frame hfrI (Or.inr (by omega))]; exact hnb_m
      have hab_m : memLoad8 m (authPtr + j * p.n + b) = .ok (sib[b]'(by omega)) :=
        memLoad8_of_readBytes (by
          have : authPtr + j * p.n + p.n ≤ authPtr + height * p.n := by
            have := Nat.mul_le_mul_right p.n (show j + 1 ≤ height by omega)
            rw [Nat.succ_mul] at this; omega
          omega) (by rw [hsibLen]; exact hsibBytes) (by omega)
      have hab_disj : authPtr + j * p.n + b < ADDR_CLIMB_PAIR ∨
          ADDR_CLIMB_PAIR + 2 * p.n ≤ authPtr + j * p.n + b := by
        rcases hauthDisj with h | h
        · have : authPtr + j * p.n + p.n ≤ authPtr + height * p.n := by
            have := Nat.mul_le_mul_right p.n (show j + 1 ≤ height by omega)
            rw [Nat.succ_mul] at this; omega
          exact Or.inl (by omega)
        · exact Or.inr (by simp only [CLIMB_SCRATCH_END, ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE] at h ⊢; omega)
      have hab_mI : memLoad8 mI (authPtr + j * p.n + b) = .ok (sib[b]'(by omega)) := by
        rw [memLoad8_frame hfrI hab_disj]; exact hab_m
      let nbByte : BitVec 8 := (stAt j).1[b]'(by omega)
      let abByte : BitVec 8 := sib[b]'(by omega)
      let nb32 : BitVec 32 := nbByte.zeroExtend 32
      let ab32 : BitVec 32 := abByte.zeroExtend 32
      let diff32 : BitVec 32 := (nb32 ^^^ ab32) &&& maskVal
      have hleftByte : (nb32 ^^^ diff32).truncate 8 = leftBytes[b]'(by omega) := by
        have hct := ct_swap_left nbByte abByte bit hbit01
        rcases hbit01 with hb0 | hb1
        · simp only [nb32, ab32, diff32, maskVal, leftBytes, nbByte, abByte, hb0, ↓reduceIte] at hct ⊢
          exact hct
        · simp only [nb32, ab32, diff32, maskVal, leftBytes, nbByte, abByte, hb1,
            show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hct ⊢
          exact hct
      have hrightByte : (ab32 ^^^ diff32).truncate 8 = rightBytes[b]'(by omega) := by
        have hct := ct_swap_right nbByte abByte bit hbit01
        rcases hbit01 with hb0 | hb1
        · simp only [nb32, ab32, diff32, maskVal, rightBytes, nbByte, abByte, hb0, ↓reduceIte] at hct ⊢
          exact hct
        · simp only [nb32, ab32, diff32, maskVal, rightBytes, nbByte, abByte, hb1,
            show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hct ⊢
          exact hct
      -- Store left byte at ADDR_CLIMB_PAIR + b and right byte at ADDR_CLIMB_PAIR + p.n + b
      obtain ⟨mI1, hst1, hszI1, hfrSt1, hldSt1⟩ :=
        memStore8_ok (m := mI) (addr := ADDR_CLIMB_PAIR + b) (b := (nb32 ^^^ diff32).truncate 8)
          (by simp only [CLIMB_SCRATCH_END, ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE] at hclimb_sz ⊢; omega)
      obtain ⟨mI2, hst2, hszI2, hfrSt2, hldSt2⟩ :=
        memStore8_ok (m := mI1) (addr := ADDR_CLIMB_PAIR + p.n + b) (b := (ab32 ^^^ diff32).truncate 8)
          (by simp only [CLIMB_SCRATCH_END, ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE] at hclimb_sz ⊢; omega)
      let locsI' := ((locsI.set! 18 (.i32 nb32)).set! 19 (.i32 ab32)).set! 20 (.i32 diff32)
      have hszI' : locsI'.size = 21 := by simp [locsI', hszI]
      have hstepsB : Steps slhDsaModule { stack := [], locals := locsI, mem := mI }
          [u32 ADDR_CLIMB_NODE, .localGet 17, .i32Add, .i32Load8U 0, .localSet 18,
           .localGet 4, .localGet 14, .localGet 13, .i32Mul, .i32Add, .localGet 17, .i32Add,
           .i32Load8U 0, .localSet 19,
           .localGet 18, .localGet 19, .i32Xor, .localGet 16, .i32And, .localSet 20,
           u32 ADDR_CLIMB_PAIR, .localGet 17, .i32Add,
           .localGet 18, .localGet 20, .i32Xor, .i32Store8 0,
           u32 ADDR_CLIMB_PAIR, .localGet 13, .i32Add, .localGet 17, .i32Add,
           .localGet 19, .localGet 20, .i32Xor, .i32Store8 0]
          .normal { stack := [], locals := locsI', mem := mI2 }
          [.load (ADDR_CLIMB_NODE + b) 1,
           .load (authPtr + j * p.n + b) 1,
           .store (ADDR_CLIMB_PAIR + b) 1,
           .store (ADDR_CLIMB_PAIR + p.n + b) 1] := by
        apply step_u32
        apply step_localGet hloc17
        apply step_i32Add
        rw [bv32_add]
        apply step_i32Load8U0 (by simp only [ADDR_CLIMB_NODE]; omega) hnb_mI
        apply step_localSet (by omega)
        apply step_localGet (v := .i32 (BitVec.ofNat 32 authPtr)) (by rw [getElem?_set!_ne (by decide)]; exact i4)
        apply step_localGet (v := .i32 (BitVec.ofNat 32 j)) (by rw [getElem?_set!_ne (by decide)]; exact i14)
        apply step_localGet (v := .i32 (BitVec.ofNat 32 p.n)) (by rw [getElem?_set!_ne (by decide)]; exact i13)
        apply step_i32Mul
        rw [bv32_mul]
        apply step_i32Add
        rw [bv32_add]
        apply step_localGet (v := .i32 (BitVec.ofNat 32 b)) (by rw [getElem?_set!_ne (by decide)]; exact hloc17)
        apply step_i32Add
        rw [bv32_add]
        apply step_i32Load8U0 (by
          have : authPtr + j * p.n + p.n ≤ authPtr + height * p.n := by
            have := Nat.mul_le_mul_right p.n (show j + 1 ≤ height by omega)
            rw [Nat.succ_mul] at this; omega
          omega) hab_mI
        apply step_localSet (by simp [hszI])
        apply step_localGet (v := .i32 nb32) (by
          rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)])
        apply step_localGet (v := .i32 ab32) (by simp [ab32, abByte, hszI])
        apply step_i32Xor
        apply step_localGet (v := .i32 maskVal) (by
          rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i16)
        apply step_i32And
        apply step_localSet (by simp [hszI])
        apply step_u32
        apply step_localGet (v := .i32 (BitVec.ofNat 32 b)) (by
          rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hloc17)
        apply step_i32Add
        rw [bv32_add]
        apply step_localGet (v := .i32 nb32) (by
          rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)])
        apply step_localGet (v := .i32 diff32) (by simp [diff32, hszI])
        apply step_i32Xor
        apply step_i32Store80 (by simp only [ADDR_CLIMB_PAIR]; omega) hst1
        apply step_u32
        apply step_localGet (v := .i32 (BitVec.ofNat 32 p.n)) (by
          rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i13)
        apply step_i32Add
        rw [bv32_add]
        apply step_localGet (v := .i32 (BitVec.ofNat 32 b)) (by
          rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hloc17)
        apply step_i32Add
        rw [bv32_add]
        apply step_localGet (v := .i32 ab32) (by
          rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [hszI])])
        apply step_localGet (v := .i32 diff32) (by simp [diff32, hszI])
        apply step_i32Xor
        exact step_i32Store80 (by simp only [ADDR_CLIMB_PAIR]; omega) hst2 (steps_nil _ _)
      have hfrSt12 : MemEqOutside mI mI2 ADDR_CLIMB_PAIR (ADDR_CLIMB_PAIR + 2 * p.n) :=
        memEqOutside_trans
          (memEqOutside_mono (by omega) (by omega) hfrSt1)
          (memEqOutside_mono (by omega) (by omega) hfrSt2)
      refine ⟨locsI', mI2, hstepsB, hszI', ?_, ?_⟩
      · simp only [locsI']
        rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]
        exact hloc17
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          memEqOutside_trans hfrI hfrSt12, ?_⟩
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i0
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i2
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i3
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i4
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i5
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i6
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i7
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i8
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i9
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i10
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i11
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i13
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i14
        · simp only [locsI']; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i16
        · intro i hi hin
          by_cases hib : i = b
          · subst hib
            refine ⟨?_, ?_⟩
            · rw [memLoad8_frame hfrSt2 (Or.inl (by omega)), hldSt1, hleftByte]
            · rw [hldSt2, hrightByte]
          · have hilt : i < b := by omega
            obtain ⟨hl_old, hr_old⟩ := hbytesI i hilt hin
            refine ⟨?_, ?_⟩
            · rw [memLoad8_frame hfrSt2 (Or.inl (by omega)),
                  memLoad8_frame hfrSt1 (Or.inl (by omega)), hl_old]
            · rw [memLoad8_frame hfrSt2 (Or.inl (by omega)),
                  memLoad8_frame hfrSt1 (Or.inr (by omega)), hr_old]
    have hinnerInv0 : InnerInv 0 (locsA.set! 17 (.i32 0#32)) m := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        memEqOutside_refl _ _ _, fun i hi _ => by omega⟩
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl0
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl2
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [hsz])]
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl4
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl5
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl6
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl7
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl8
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl9
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl10
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl11
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl13
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hloc14
      · simp only [locsA]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [hsz])]
    obtain ⟨locsB, m1, hinner, hszB, _, hinnerEnd⟩ :=
      steps_wasmFor_explicit (mod := slhDsaModule) (idx := 17) (n := p.n) (nLocals := 21) (stk := [])
        (by omega) (by decide) _ InnerInv hinnerBound hinnerStep hszA hinnerInv0
    rcases hinnerEnd with ⟨b0, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b13, b14, _, hfr1, hbytes1⟩
    have hfr_m1 : MemEqOutside2 mem m1 FULL_SCRATCH_BASE WOTS_SCRATCH_END
        ADDR_CLIMB_PAIR CLIMB_SCRATCH_END :=
      memEqOutside2_trans hfrM
        (memEqOutside_to_2_right (memEqOutside_mono (Nat.le_refl _)
          (by simp only [CLIMB_SCRATCH_END, ADDR_CLIMB_PAIR, ADDR_CLIMB_NODE]; omega) hfr1))
    have hconst1 : SlhConstantsOK m1 :=
      hconstM.preserve hfr1 (by decide)
    have hm1Sz : m1.size = mem.size := hfr_m1.size_eq.symm
    have hpkBytes1 : readBytes m1 pkSeedPtr p.n = pkSeed := by
      rw [readBytes_frame2 hfr_m1 (Or.inr hpkBase) hpkDisj, hpkBytes]
    have hpair1 : readBytes m1 ADDR_CLIMB_PAIR (2 * p.n) = leftBytes ++ rightBytes := by
      have h2n : 2 * p.n = p.n + p.n := by omega
      rw [h2n, readBytes_append]
      congr 1
      · exact readBytes_ext_bytes hleftLen (fun i hi => (hbytes1 i hi hi).1)
      · exact readBytes_ext_bytes hrightLen (fun i hi => (hbytes1 i hi hi).2)
    have hpairLen : (leftBytes ++ rightBytes).length = 2 * p.n := by
      rw [List.length_append, hleftLen, hrightLen]; omega
    -- Step 3: FN_SLH_HASH on ADDR_CLIMB_PAIR (length 2 * p.n) -> ADDR_CLIMB_NODE
    obtain ⟨m2, hHash, hhf, hres2⟩ :=
      H.verified pid 1 pkSeedPtr layer tree typ keypair (j + 1) ti'
        ADDR_CLIMB_PAIR (2 * p.n) ADDR_CLIMB_NODE m1 pkSeed (leftBytes ++ rightBytes)
        hpid (Or.inr rfl) hconst1
        (by simp only [WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HASH_OUT] at hpkBase ⊢; omega)
        (by omega) hpk32
        (by decide)
        (by omega)
        (by simp only [ADDR_CLIMB_PAIR]; omega) (by omega)
        (by decide)
        (by omega) (by simp only [ADDR_CLIMB_NODE]; omega)
        hlayer htyp hkp (by omega) (by omega)
        hpkLen hpkBytes1 hpairLen hpair1
    have hconst2 : SlhConstantsOK m2 := hhf.preserve_const hconst1
    have hfr12 : MemEqOutside2 m1 m2 FULL_SCRATCH_BASE WOTS_SCRATCH_END
        ADDR_CLIMB_PAIR CLIMB_SCRATCH_END :=
      memEqOutside2_mono (hashFrame_to_memEqOutside2_wots hhf)
        (Nat.le_refl _) (Nat.le_refl _)
        (by decide)
        (by omega)
    have hfr_m2 : MemEqOutside2 mem m2 FULL_SCRATCH_BASE WOTS_SCRATCH_END
        ADDR_CLIMB_PAIR CLIMB_SCRATCH_END :=
      memEqOutside2_trans hfr_m1 hfr12
    have hnode2 : readBytes m2 ADDR_CLIMB_NODE p.n = (stAt (j + 1)).1 := by
      have hstep : stAt (j + 1) = climbStep p idx auth pkSeed adrs0 (stAt j) j := by
        simp only [stAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hres2, hstep]
      unfold climbStep
      dsimp only
      rcases hbit01 with hb0 | hb1
      · have hev : (idx / 2 ^ j) % 2 = 0 := hb0
        simp only [hev, ↓reduceIte, leftBytes, rightBytes, bit, ti', Nat.sub_zero]
        rfl
      · have hb1' : idx / 2 ^ j % 2 = 1 := hb1
        simp only [↓reduceIte, leftBytes, rightBytes, bit, ti', hb1', show (1 : Nat) ≠ 0 by decide]
        rfl
    have hhashStep : Steps slhDsaModule { stack := [], locals := locsB, mem := m1 }
        [.localGet 0, u32 1, .localGet 6, .localGet 7, .localGet 8,
         .localGet 9, .localGet 10, .localGet 14, u32 1, .i32Add, .localGet 3,
         u32 ADDR_CLIMB_PAIR, .localGet 13, u32 1, .i32Shl, u32 ADDR_CLIMB_NODE,
         .call FN_SLH_HASH]
        .normal { stack := [], locals := locsB, mem := m2 }
        (H.trace pid 1 pkSeedPtr ADDR_CLIMB_PAIR (2 * p.n) ADDR_CLIMB_NODE) := by
      apply step_localGet b0
      apply step_u32
      apply step_localGet b6
      apply step_localGet b7
      apply step_localGet b8
      apply step_localGet b9
      apply step_localGet b10
      apply step_localGet b14
      apply step_u32
      apply step_i32Add
      rw [bv32_add]
      apply step_localGet b3
      apply step_u32
      apply step_localGet b13
      apply step_u32
      apply step_i32Shl
      rw [bv32_shl1]
      apply step_u32
      exact hHash [] locsB
    refine ⟨locsB, m2, ?_, hszB, b14, ?_⟩
    · exact steps_append (steps_append0 hpre hinner) hhashStep
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hconst2, hfr_m2, hnode2⟩
      · rw [getElem?_set!_ne (by decide)]; exact b0
      · rw [getElem?_set!_ne (by decide)]; exact b2
      · rw [getElem?_set!_ne (by decide), ← hti'_eq]; exact b3
      · rw [getElem?_set!_ne (by decide)]; exact b4
      · rw [getElem?_set!_ne (by decide)]; exact b5
      · rw [getElem?_set!_ne (by decide)]; exact b6
      · rw [getElem?_set!_ne (by decide)]; exact b7
      · rw [getElem?_set!_ne (by decide)]; exact b8
      · rw [getElem?_set!_ne (by decide)]; exact b9
      · rw [getElem?_set!_ne (by decide)]; exact b10
      · rw [getElem?_set!_ne (by decide)]; exact b11
      · rw [getElem?_set!_ne (by decide)]; exact b13
  have houterInv0 : OuterInv 0 (locs2.set! 14 (.i32 0#32)) m0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hconst0, hfr0_2, ?_⟩
    · simp [locs2, locs1, locs0, args]
    · simp [locs2, locs1, locs0, args]
    · simp [locs2, locs1, locs0, args, stAt]
    · simp [locs2, locs1, locs0, args]
    · simp [locs2, locs1, locs0, args]
    · simp [locs2, locs1, locs0, args]
    · simp [locs2, locs1, locs0, args]
    · simp [locs2, locs1, locs0, args]
    · simp [locs2, locs1, locs0, args]
    · simp [locs2, locs1, locs0, args]
    · simp [locs2, locs1, locs0, args]
    · simp [locs2, locs1, hsz0]
    · simpa [stAt] using hm0Node.trans hbaseBytes
  obtain ⟨locsEnd, mLoop, houterSteps, _, _, houterEnd⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 14) (n := height) (nLocals := 21) (stk := [])
      (by omega) (by decide) outerTr OuterInv houterBound houterStep (by simp [locs2, locs1, hsz0]) houterInv0
  rcases houterEnd with ⟨_, _, _, _, _, _, _, _, _, _, e11, e13, hconstLoop, hfrLoop, hnodeLoop⟩
  have hmLoopSz : mLoop.size = mem.size := hfrLoop.size_eq.symm
  -- Final copy: ADDR_CLIMB_NODE -> outPtr
  obtain ⟨mFinal, hmFCopy, _, hfrF, hmFRes⟩ :=
    memCopy_ok (m := mLoop) (dst := outPtr) (src := ADDR_CLIMB_NODE) (len := p.n)
      (by omega) (by omega)
  have hstepFinal : Steps slhDsaModule { stack := [], locals := locsEnd, mem := mLoop }
      [.localGet 11, u32 ADDR_CLIMB_NODE, .localGet 13, .memoryCopy]
      .normal { stack := [], locals := locsEnd, mem := mFinal }
      [.copy outPtr ADDR_CLIMB_NODE p.n] := by
    apply step_localGet e11
    apply step_u32
    apply step_localGet e13
    have hcn : (BitVec.ofNat 32 ADDR_CLIMB_NODE).toNat = ADDR_CLIMB_NODE := by decide
    have hop : (BitVec.ofNat 32 outPtr).toNat = outPtr := bv32_toNat_lt (by omega)
    have hpn : (BitVec.ofNat 32 p.n).toNat = p.n := bv32_toNat_lt (by omega)
    have hc' : memCopy mLoop (BitVec.ofNat 32 outPtr).toNat
        (BitVec.ofNat 32 ADDR_CLIMB_NODE).toNat (BitVec.ofNat 32 p.n).toNat = .ok mFinal := by
      rw [hop, hcn, hpn]; exact hmFCopy
    have hmc := step_memoryCopy hc' (steps_nil slhDsaModule { stack := [], locals := locsEnd, mem := mFinal })
    rw [hop, hcn, hpn] at hmc
    exact hmc
  have hconstFinal : SlhConstantsOK mFinal := hconstLoop.preserve hfrF houtBase
  have hfrAll : MemEqOutside3 mem mFinal FULL_SCRATCH_BASE WOTS_SCRATCH_END
      ADDR_CLIMB_PAIR CLIMB_SCRATCH_END outPtr (outPtr + p.n) :=
    memEqOutside3_trans (memEqOutside2_to_3_12 hfrLoop) (memEqOutside_to_3_3 hfrF)
  refine ⟨mFinal, ?_, hconstFinal, hfrAll, ?_⟩
  · intro stk locs
    have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        fnClimb.body .normal { stack := [], locals := locsEnd, mem := mFinal }
        (climbTrace H pid nodePtr authPtr height pkSeedPtr outPtr) := by
      unfold fnClimb climbTrace
      dsimp only
      have ha := steps_append hstepPreamble houterSteps
      have hb := steps_append ha hstepFinal
      simpa [List.append_assoc, pBase, outerTr] using hb
    exact steps_call_void hfn rfl rfl rfl (Or.inl rfl) hbody
  · rw [hmFRes, hnodeLoop]; rfl

/-! ## 5. `FN_XMSS_SIGN_AND_ROOT` (`fnXmssSignAndRoot`) -/

/-- Universal constant-time leakage trace of `FN_XMSS_SIGN_AND_ROOT`.
    Depends only on `(H, pid, msgPtr, skSeedPtr, pkSeedPtr, sigOutPtr, rootOutPtr)` —
    completely independent of `leaf`, `layer`, `tree`, `msg`, `skSeed`, and `pkSeed`. -/
def xmssSignAndRootTrace (H : SlhHashContract)
    (pid msgPtr skSeedPtr pkSeedPtr sigOutPtr rootOutPtr : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let authPtr := sigOutPtr + p.len * p.n
  [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4,
   .load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_HP) 4,
   .load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_LEN) 4] ++
  wotsSignAndPkTrace H pid msgPtr skSeedPtr pkSeedPtr sigOutPtr ADDR_CLIMB_NODE ++
  wasmForTrace p.hp (fun j =>
    xmssNodeTrace H pid skSeedPtr pkSeedPtr j (authPtr + j * p.n)) ++
  climbTrace H pid ADDR_CLIMB_NODE authPtr p.hp pkSeedPtr rootOutPtr

/-- Full verification of `FN_XMSS_SIGN_AND_ROOT` (`fnXmssSignAndRoot`).
    Produces both the XMSS signature (`Spec.xmssSign`) at `sigOutPtr` and the XMSS root
    (`Spec.xmssNode ... 0 hp ...`) at `rootOutPtr` with a universal constant-time trace.
    Note: allows `msgPtr = rootOutPtr = ADDR_HT_ROOT` (in-place hypertree loop). -/
theorem fnXmssSignAndRoot_verified (H : SlhHashContract)
    (pid msgPtr skSeedPtr pkSeedPtr layer : Nat) (tree : BitVec 64)
    (leaf sigOutPtr rootOutPtr : Nat)
    (mem : Mem) (msg skSeed pkSeed : Spec.Bytes)
    (hpid : pid < 12)
    (hconst : SlhConstantsOK mem)
    (hlayer : layer < 2 ^ 32)
    (hleaf : leaf < 2 ^ (paramOfId pid).hp)
    (hmsgBase : WOTS_SCRATCH_END ≤ msgPtr)
    (hmsgBound : msgPtr + (paramOfId pid).n ≤ mem.size)
    (hmsg32 : msgPtr + (paramOfId pid).n < 2 ^ 32)
    (hskBase : XMSS_SCRATCH_END ≤ skSeedPtr)
    (hskBound : skSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hsk32 : skSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hpkBase : XMSS_SCRATCH_END ≤ pkSeedPtr)
    (hpkBound : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (hsigBase : XMSS_SCRATCH_END ≤ sigOutPtr)
    (hsigBound : sigOutPtr + (paramOfId pid).xmssSigBytes ≤ mem.size)
    (hsig32 : sigOutPtr + (paramOfId pid).xmssSigBytes < 2 ^ 32)
    (hrootBase : WOTS_SCRATCH_END ≤ rootOutPtr)
    (hrootBound : rootOutPtr + (paramOfId pid).n ≤ mem.size)
    (hroot32 : rootOutPtr + (paramOfId pid).n < 2 ^ 32)
    (hdisjSigSk : sigOutPtr + (paramOfId pid).xmssSigBytes ≤ skSeedPtr ∨
                  skSeedPtr + (paramOfId pid).n ≤ sigOutPtr)
    (hdisjSigPk : sigOutPtr + (paramOfId pid).xmssSigBytes ≤ pkSeedPtr ∨
                  pkSeedPtr + (paramOfId pid).n ≤ sigOutPtr)
    (hdisjSigRoot : sigOutPtr + (paramOfId pid).xmssSigBytes ≤ rootOutPtr ∨
                    rootOutPtr + (paramOfId pid).n ≤ sigOutPtr)
    (hmsgLen : msg.length = (paramOfId pid).n)
    (hmsgBytes : readBytes mem msgPtr (paramOfId pid).n = msg)
    (hskLen : skSeed.length = (paramOfId pid).n)
    (hskBytes : readBytes mem skSeedPtr (paramOfId pid).n = skSeed)
    (hpkLen : pkSeed.length = (paramOfId pid).n)
    (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 rootOutPtr) :: .i32 (BitVec.ofNat 32 sigOutPtr) ::
                   .i32 (BitVec.ofNat 32 leaf) :: .i64 tree ::
                   .i32 (BitVec.ofNat 32 layer) :: .i32 (BitVec.ofNat 32 pkSeedPtr) ::
                   .i32 (BitVec.ofNat 32 skSeedPtr) :: .i32 (BitVec.ofNat 32 msgPtr) ::
                   .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_XMSS_SIGN_AND_ROOT] .normal { stack := stk, locals := locs, mem := mem' }
        (xmssSignAndRootTrace H pid msgPtr skSeedPtr pkSeedPtr sigOutPtr rootOutPtr)) ∧
      SlhConstantsOK mem' ∧
      MemEqOutside3 mem mem' FULL_SCRATCH_BASE XMSS_SCRATCH_END
        sigOutPtr (sigOutPtr + (paramOfId pid).xmssSigBytes)
        rootOutPtr (rootOutPtr + (paramOfId pid).n) ∧
      readBytes mem' sigOutPtr (paramOfId pid).xmssSigBytes =
        Spec.xmssSign (paramOfId pid) msg skSeed leaf pkSeed
          (layerTreeAdrs layer tree.toNat) ∧
      readBytes mem' rootOutPtr (paramOfId pid).n =
        Spec.xmssNode (paramOfId pid) skSeed 0 (paramOfId pid).hp pkSeed
          (layerTreeAdrs layer tree.toNat) := by
  have hfn : slhDsaModule.funcs[FN_XMSS_SIGN_AND_ROOT]? = some fnXmssSignAndRoot := rfl
  have hxp := paramOfId_xmss_props hpid
  let p := paramOfId pid
  have hpn_eq : p.n = (paramOfId pid).n := rfl
  have hphp_eq : p.hp = (paramOfId pid).hp := rfl
  have hplen_eq : p.len = (paramOfId pid).len := rfl
  have hpln_eq : p.len * p.n = (paramOfId pid).len * (paramOfId pid).n := rfl
  have hphn_eq : p.hp * p.n = (paramOfId pid).hp * (paramOfId pid).n := rfl
  have hphn2_eq : p.hp * (paramOfId pid).n = p.hp * p.n := rfl
  have hxsig_eq : p.xmssSigBytes = (paramOfId pid).xmssSigBytes := rfl
  have hlay := xmss_layout_bounds
  have hpv : p.Valid := hxp.1
  have hpn32 : p.n ≤ 32 := hxp.2.2.1
  have hhp9 : p.hp ≤ 9 := hxp.2.2.2.2.2.1
  have hsigEq : p.xmssSigBytes = p.len * p.n + p.hp * p.n := hxp.2.2.2.2.2.2.2.2.1
  have hpow512 : 2 ^ p.hp ≤ 512 := hxp.2.2.2.2.2.2.2.2.2.2
  have hleaf32 : leaf < 2 ^ 32 := by omega
  let adrs := layerTreeAdrs layer tree.toNat
  let authPtr := sigOutPtr + p.len * p.n
  have hauth_eq : authPtr = sigOutPtr + p.len * p.n := rfl
  have hmsz_io : IO_END ≤ mem.size := hconst.2.1
  -- Step 1: FN_WOTS_SIGN_AND_PK (sigOutPtr, ADDR_CLIMB_NODE)
  obtain ⟨m1, hWots, hconst1, hfr1, hwsig1, hwpk1⟩ :=
    fnWotsSignAndPk_verified H pid msgPtr skSeedPtr pkSeedPtr layer tree leaf
      sigOutPtr ADDR_CLIMB_NODE mem msg skSeed pkSeed
      hpid hconst hmsgBase hmsgBound hmsg32
      (by omega) hskBound hsk32
      (by omega) hpkBound hpk32
      (by omega) (by omega) (by omega)
      (by decide) (by omega) (by omega)
      (by rcases hdisjSigSk with h | h; exact Or.inl (by omega); exact Or.inr h)
      (by rcases hdisjSigPk with h | h; exact Or.inl (by omega); exact Or.inr h)
      (Or.inr (by omega))
      hlayer hleaf32 hmsgLen hmsgBytes hskLen hskBytes hpkLen hpkBytes
  have hfr1_xmss : MemEqOutside3 mem m1 FULL_SCRATCH_BASE XMSS_SCRATCH_END
      sigOutPtr (sigOutPtr + p.xmssSigBytes) rootOutPtr (rootOutPtr + p.n) := by
    refine ⟨hfr1.size_eq, fun i o1 o2 _ h1 h2 => ?_⟩
    exact hfr1.eq_out i (by omega) (by omega) (by omega) h1 h2
  have hm1Sz : m1.size = mem.size := hfr1.size_eq.symm
  have hskBytes1 : readBytes m1 skSeedPtr p.n = skSeed := by
    rw [readBytes_frame3 hfr1 (Or.inr (by omega))
      (by rcases hdisjSigSk with h | h; exact Or.inr (by omega); exact Or.inl h)
      (Or.inr (by omega)), hskBytes]
  have hpkBytes1 : readBytes m1 pkSeedPtr p.n = pkSeed := by
    rw [readBytes_frame3 hfr1 (Or.inr (by omega))
      (by rcases hdisjSigPk with h | h; exact Or.inr (by omega); exact Or.inl h)
      (Or.inr (by omega)), hpkBytes]
  -- Preamble setup
  let args : List Val :=
    [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 msgPtr),
     .i32 (BitVec.ofNat 32 skSeedPtr), .i32 (BitVec.ofNat 32 pkSeedPtr),
     .i32 (BitVec.ofNat 32 layer), .i64 tree,
     .i32 (BitVec.ofNat 32 leaf), .i32 (BitVec.ofNat 32 sigOutPtr),
     .i32 (BitVec.ofNat 32 rootOutPtr)]
  let locs0 : Array Val := (args ++ fnXmssSignAndRoot.locals.map defaultVal).toArray
  have hsz0 : locs0.size = 14 := rfl
  let pBase := ADDR_PARAMS + pid * PARAM_STRIDE
  let locs1 := locs0.set! 9 (.i32 (BitVec.ofNat 32 pBase))
  let locs2 := locs1.set! 10 (.i32 (BitVec.ofNat 32 p.n))
  let locs3 := locs2.set! 11 (.i32 (BitVec.ofNat 32 p.hp))
  let locs4 := locs3.set! 12 (.i32 (BitVec.ofNat 32 authPtr))
  have hpb32 : pBase < 2 ^ 32 := by simp [pBase, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hloadN : memLoad32LE mem (pBase + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) :=
    (hconst.2.2 pid hpid).2.1
  have hloadHp : memLoad32LE mem (pBase + P_OFF_HP) = .ok (BitVec.ofNat 32 p.hp) :=
    (hconst.2.2 pid hpid).2.2.2.2.1
  have hloadLen : memLoad32LE mem (pBase + P_OFF_LEN) = .ok (BitVec.ofNat 32 p.len) :=
    (hconst.2.2 pid hpid).2.2.2.2.2.2.2.2.2.1
  have hstepPreamble : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      (setParamBase 0 9 ++
       loadParam32 9 P_OFF_N ++ [.localSet 10] ++
       loadParam32 9 P_OFF_HP ++ [.localSet 11] ++
       ([.localGet 7] ++ loadParam32 9 P_OFF_LEN ++
        [.localGet 10, .i32Mul, .i32Add, .localSet 12,
         .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6,
         .localGet 7, u32 ADDR_CLIMB_NODE, .call FN_WOTS_SIGN_AND_PK]))
      .normal { stack := [], locals := locs4, mem := m1 }
      ([.load (pBase + P_OFF_N) 4, .load (pBase + P_OFF_HP) 4, .load (pBase + P_OFF_LEN) 4] ++
       wotsSignAndPkTrace H pid msgPtr skSeedPtr pkSeedPtr sigOutPtr ADDR_CLIMB_NODE) := by
    have h1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 9) .normal { stack := [], locals := locs1, mem := mem } [] :=
      steps_setParamBase (by rfl) (by rw [hsz0]; decide)
    have h2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
        (loadParam32 9 P_OFF_N ++ [.localSet 10]) .normal
        { stack := [], locals := locs2, mem := mem } [.load (pBase + P_OFF_N) 4] := by
      unfold loadParam32; simp only [List.cons_append, List.nil_append]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pBase)) (by simp [locs1, hsz0])
      apply step_i32Load_off hpb32 hloadN
      exact step_localSet (by simp [locs1, hsz0]) (steps_nil _ _)
    have h3 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
        (loadParam32 9 P_OFF_HP ++ [.localSet 11]) .normal
        { stack := [], locals := locs3, mem := mem } [.load (pBase + P_OFF_HP) 4] := by
      unfold loadParam32; simp only [List.cons_append, List.nil_append]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pBase)) (by simp [locs2, locs1, hsz0])
      apply step_i32Load_off hpb32 hloadHp
      exact step_localSet (by simp [locs2, locs1, hsz0]) (steps_nil _ _)
    have h4 : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        ([.localGet 7] ++ loadParam32 9 P_OFF_LEN ++
         [.localGet 10, .i32Mul, .i32Add, .localSet 12,
          .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6,
          .localGet 7, u32 ADDR_CLIMB_NODE, .call FN_WOTS_SIGN_AND_PK])
        .normal { stack := [], locals := locs4, mem := m1 }
        ([.load (pBase + P_OFF_LEN) 4] ++
         wotsSignAndPkTrace H pid msgPtr skSeedPtr pkSeedPtr sigOutPtr ADDR_CLIMB_NODE) := by
      unfold loadParam32; simp only [List.cons_append, List.nil_append]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 sigOutPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pBase)) (by simp [locs3, locs2, locs1, hsz0])
      apply step_i32Load_off hpb32 hloadLen
      apply step_localGet (v := .i32 (BitVec.ofNat 32 p.n)) (by simp [locs3, locs2, locs1, hsz0])
      apply step_i32Mul
      rw [bv32_mul]
      apply step_i32Add
      rw [bv32_add]
      apply step_localSet (by simp [locs3, locs2, locs1, hsz0])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pid)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 msgPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 skSeedPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pkSeedPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 layer)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i64 tree) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 leaf)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 sigOutPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_u32
      exact hWots [] locs4
    have ha := steps_append0 h1 h2
    have hb := steps_append ha h3
    have hc := steps_append hb h4
    simpa [List.append_assoc] using hc
  -- Step 2: authentication path loop j = 0 .. hp
  let LoopInv (j : Nat) (locs : Array Val) (m : Mem) : Prop :=
    locs[0]? = some (.i32 (BitVec.ofNat 32 pid)) ∧
    locs[2]? = some (.i32 (BitVec.ofNat 32 skSeedPtr)) ∧
    locs[3]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) ∧
    locs[4]? = some (.i32 (BitVec.ofNat 32 layer)) ∧
    locs[5]? = some (.i64 tree) ∧
    locs[6]? = some (.i32 (BitVec.ofNat 32 leaf)) ∧
    locs[8]? = some (.i32 (BitVec.ofNat 32 rootOutPtr)) ∧
    locs[10]? = some (.i32 (BitVec.ofNat 32 p.n)) ∧
    locs[11]? = some (.i32 (BitVec.ofNat 32 p.hp)) ∧
    locs[12]? = some (.i32 (BitVec.ofNat 32 authPtr)) ∧
    SlhConstantsOK m ∧
    MemEqOutside3 m1 m FULL_SCRATCH_BASE WOTS_SCRATCH_END
      ADDR_NODE_STACK XMSS_SCRATCH_END authPtr (authPtr + p.hp * p.n) ∧
    (∀ i, i < j →
      readBytes m (authPtr + i * p.n) p.n =
        Spec.xmssNode p skSeed ((leaf / 2 ^ i) ^^^ 1) i pkSeed adrs)
  have hloopBound : ∀ j ≤ p.hp, ∀ locs m, LoopInv j locs m → locs.size = 14 →
      Steps slhDsaModule { stack := [.i32 (BitVec.ofNat 32 j)], locals := locs, mem := m }
        [.localGet 11] .normal
        { stack := [.i32 (BitVec.ofNat 32 p.hp), .i32 (BitVec.ofNat 32 j)], locals := locs, mem := m } [] := by
    intro j _ locs m hinv _
    exact step_localGet hinv.2.2.2.2.2.2.2.2.1 (steps_nil _ _)
  have hloopStep : ∀ j < p.hp, ∀ locs m,
      LoopInv j locs m → locs.size = 14 → locs[13]? = some (.i32 (BitVec.ofNat 32 j)) →
      ∃ locs' m',
        Steps slhDsaModule { stack := [], locals := locs, mem := m }
          [.localGet 0, .localGet 2, .localGet 3, .localGet 4, .localGet 5,
           .localGet 6, .localGet 13, .i32ShrU, u32 1, .i32Xor,
           .localGet 13,
           .localGet 12, .localGet 13, .localGet 10, .i32Mul, .i32Add,
           .call FN_XMSS_NODE]
          .normal { stack := [], locals := locs', mem := m' }
          (xmssNodeTrace H pid skSeedPtr pkSeedPtr j (authPtr + j * p.n)) ∧
        locs'.size = 14 ∧
        locs'[13]? = some (.i32 (BitVec.ofNat 32 j)) ∧
        LoopInv (j + 1) (locs'.set! 13 (.i32 (BitVec.ofNat 32 (j + 1)))) m' := by
    intro j hj locs m hinv hsz hloc13
    rcases hinv with ⟨l0, l2, l3, l4, l5, l6, l8, l10, l11, l12, hconstM, hfrM, hprev⟩
    have hmSz : m.size = mem.size := by rw [← hfrM.size_eq, hm1Sz]
    have hxb : (((leaf / 2 ^ j) ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ 32 :=
      Nat.le_trans (xor1_div_bound leaf j p.hp hleaf hj) (by omega)
    have hskBytesM : readBytes m skSeedPtr p.n = skSeed := by
      rw [readBytes_frame3 hfrM (Or.inr (by omega)) (Or.inr hskBase)
        (by rcases hdisjSigSk with h | h; exact Or.inr (by omega); exact Or.inl (by omega)),
        hskBytes1]
    have hpkBytesM : readBytes m pkSeedPtr p.n = pkSeed := by
      rw [readBytes_frame3 hfrM (Or.inr (by omega)) (Or.inr hpkBase)
        (by rcases hdisjSigPk with h | h; exact Or.inr (by omega); exact Or.inl (by omega)),
        hpkBytes1]
    have houtEnd : authPtr + j * p.n + p.n ≤ authPtr + p.hp * p.n := by
      have := Nat.mul_le_mul_right p.n (show j + 1 ≤ p.hp by omega)
      rw [Nat.succ_mul] at this; omega
    obtain ⟨m', hNode, hconst', hfrNode, hresNode⟩ :=
      fnXmssNode_verified H pid skSeedPtr pkSeedPtr layer tree
        ((leaf / 2 ^ j) ^^^ 1) j (authPtr + j * p.n) m skSeed pkSeed
        hpid hconstM (by omega) hxb hlayer
        (by omega) (Or.inr (by omega)) (by omega) hsk32
        (by omega) (Or.inr (by omega)) (by omega) hpk32
        (by omega) (by omega) (by omega)
        hskLen hskBytesM hpkLen hpkBytesM
    have hfrNode' : MemEqOutside3 m m' FULL_SCRATCH_BASE WOTS_SCRATCH_END
        ADDR_NODE_STACK XMSS_SCRATCH_END authPtr (authPtr + p.hp * p.n) :=
      memEqOutside3_mono hfrNode (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_refl _) (by omega) (by omega) houtEnd
    have hstepJ : Steps slhDsaModule { stack := [], locals := locs, mem := m }
        [.localGet 0, .localGet 2, .localGet 3, .localGet 4, .localGet 5,
         .localGet 6, .localGet 13, .i32ShrU, u32 1, .i32Xor,
         .localGet 13,
         .localGet 12, .localGet 13, .localGet 10, .i32Mul, .i32Add,
         .call FN_XMSS_NODE]
        .normal { stack := [], locals := locs, mem := m' }
        (xmssNodeTrace H pid skSeedPtr pkSeedPtr j (authPtr + j * p.n)) := by
      apply step_localGet l0
      apply step_localGet l2
      apply step_localGet l3
      apply step_localGet l4
      apply step_localGet l5
      apply step_localGet l6
      apply step_localGet hloc13
      apply step_i32ShrU
      rw [bv32_shrU hleaf32 (by omega)]
      apply step_u32
      apply step_i32Xor
      rw [bv32_xor1 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hleaf32)]
      apply step_localGet hloc13
      apply step_localGet l12
      apply step_localGet hloc13
      apply step_localGet l10
      apply step_i32Mul
      rw [bv32_mul]
      apply step_i32Add
      rw [bv32_add]
      exact hNode [] locs
    refine ⟨locs, m', hstepJ, hsz, hloc13, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hconst', memEqOutside3_trans hfrM hfrNode', ?_⟩
    · rw [getElem?_set!_ne (by decide)]; exact l0
    · rw [getElem?_set!_ne (by decide)]; exact l2
    · rw [getElem?_set!_ne (by decide)]; exact l3
    · rw [getElem?_set!_ne (by decide)]; exact l4
    · rw [getElem?_set!_ne (by decide)]; exact l5
    · rw [getElem?_set!_ne (by decide)]; exact l6
    · rw [getElem?_set!_ne (by decide)]; exact l8
    · rw [getElem?_set!_ne (by decide)]; exact l10
    · rw [getElem?_set!_ne (by decide)]; exact l11
    · rw [getElem?_set!_ne (by decide)]; exact l12
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact hresNode
      · have hilt : i < j := by omega
        have hiEnd : authPtr + i * p.n + p.n ≤ authPtr + j * p.n := by
          have := Nat.mul_le_mul_right p.n (show i + 1 ≤ j by omega)
          rw [Nat.succ_mul] at this; omega
        rw [readBytes_frame3 hfrNode (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl hiEnd),
          hprev i hilt]
  have hloopInv0 : LoopInv 0 (locs4.set! 13 (.i32 0#32)) m1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hconst1, memEqOutside3_refl _ _ _ _ _ _ _,
      fun _ hi => by omega⟩
    · simp [locs4, locs3, locs2, locs1, locs0, args]
    · simp [locs4, locs3, locs2, locs1, locs0, args]
    · simp [locs4, locs3, locs2, locs1, locs0, args]
    · simp [locs4, locs3, locs2, locs1, locs0, args]
    · simp [locs4, locs3, locs2, locs1, locs0, args]
    · simp [locs4, locs3, locs2, locs1, locs0, args]
    · simp [locs4, locs3, locs2, locs1, locs0, args]
    · simp [locs4, locs3, locs2, locs1, hsz0]
    · simp [locs4, locs3, locs2, locs1, hsz0]
    · simp [locs4, locs3, locs2, locs1, hsz0]
  obtain ⟨locs5, m2, hloopSteps, _, _, hloopEnd⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 13) (n := p.hp) (nLocals := 14) (stk := [])
      (by omega) (by decide) _ LoopInv hloopBound hloopStep (by simp [locs4, locs3, locs2, locs1, hsz0]) hloopInv0
  rcases hloopEnd with ⟨e0, _, e3, e4, e5, e6, e8, _, e11, e12, hconst2, hfr12, hauthBlocks⟩
  have hm2Sz : m2.size = mem.size := by rw [← hfr12.size_eq, hm1Sz]
  -- Assemble auth path, XMSS signature, and preserved WOTS PK at ADDR_CLIMB_NODE
  let authBytes := (List.range p.hp).flatMap fun j =>
    Spec.xmssNode p skSeed ((leaf / 2 ^ j) ^^^ 1) j pkSeed adrs
  have hauth2 : readBytes m2 authPtr (p.hp * p.n) = authBytes :=
    readBytes_eq_of_blocks m2 authPtr p.n _ p.hp hauthBlocks
  have hauthLen2 : authBytes.length = p.hp * p.n := by
    rw [← hauth2, readBytes_len]
  have hwsig2 : readBytes m2 sigOutPtr (p.len * p.n) =
      Spec.wotsSign p msg skSeed pkSeed (wotsAdrs layer tree.toNat leaf) := by
    rw [readBytes_frame3 hfr12 (Or.inr (by omega)) (Or.inr hsigBase) (Or.inl (Nat.le_refl _)), hwsig1]
  have hsig2 : readBytes m2 sigOutPtr p.xmssSigBytes =
      Spec.xmssSign p msg skSeed leaf pkSeed adrs := by
    rw [hsigEq, readBytes_append, hwsig2, hauth2]
    rfl
  have hwpk2 : readBytes m2 ADDR_CLIMB_NODE p.n = Spec.xmssNode p skSeed leaf 0 pkSeed adrs := by
    rw [readBytes_frame3 hfr12 (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), hwpk1]
    rfl
  have hpkBytes2 : readBytes m2 pkSeedPtr p.n = pkSeed := by
    rw [readBytes_frame3 hfr12 (Or.inr (by omega)) (Or.inr hpkBase)
      (by rcases hdisjSigPk with h | h; exact Or.inr (by omega); exact Or.inl (by omega)),
      hpkBytes1]
  -- Step 3: FN_CLIMB from ADDR_CLIMB_NODE to rootOutPtr
  obtain ⟨m3, hClimb, hconst3, hfr23, hroot3⟩ :=
    fnClimb_verified H pid ADDR_CLIMB_NODE leaf leaf authPtr p.hp pkSeedPtr layer tree
      Spec.TREE 0 rootOutPtr m2
      (Spec.xmssNode p skSeed leaf 0 pkSeed adrs) authBytes pkSeed
      hpid hconst2 (by omega) hleaf32 hleaf32 (fun _ _ => rfl)
      hlayer (by simp [Spec.TREE]) (by decide)
      (by omega) (by omega)
      (by omega) (Or.inr (by omega)) (by omega) (by omega)
      (by omega) (Or.inr (by omega)) (by omega) hpk32
      (by omega) (by omega) hroot32
      (xmssNode_len hpv _ _ _ _ _) hwpk2 hauthLen2 hauth2 hpkLen hpkBytes2
  have hrootEq : readBytes m3 rootOutPtr p.n = Spec.xmssNode p skSeed 0 p.hp pkSeed adrs := by
    rw [hroot3]
    have hblkAuth : ∀ j, j < p.hp →
        Spec.block p authBytes j = Spec.xmssNode p skSeed ((leaf / 2 ^ j) ^^^ 1) j pkSeed adrs := by
      intro j hj
      rw [← hauth2, readBytes_block p m2 authPtr (p.hp * p.n) j (Nat.mul_le_mul_right p.n (by omega))]
      exact hauthBlocks j hj
    exact climb_xmss_auth_eq_root p skSeed pkSeed authBytes adrs leaf hleaf hblkAuth
  have hsig3 : readBytes m3 sigOutPtr p.xmssSigBytes =
      Spec.xmssSign p msg skSeed leaf pkSeed adrs := by
    rw [readBytes_frame3 hfr23 (Or.inr (by omega)) (Or.inr (by omega))
      (by rcases hdisjSigRoot with h | h; exact Or.inl h; exact Or.inr h),
      hsig2]
  have hfr12_xmss : MemEqOutside3 m1 m2 FULL_SCRATCH_BASE XMSS_SCRATCH_END
      sigOutPtr (sigOutPtr + p.xmssSigBytes) rootOutPtr (rootOutPtr + p.n) := by
    refine ⟨hfr12.size_eq, fun i o1 o2 _ h1 h2 => ?_⟩
    exact hfr12.eq_out i (by omega) (by omega) (by omega) h1 h2
  have hfr23_xmss : MemEqOutside3 m2 m3 FULL_SCRATCH_BASE XMSS_SCRATCH_END
      sigOutPtr (sigOutPtr + p.xmssSigBytes) rootOutPtr (rootOutPtr + p.n) := by
    refine ⟨hfr23.size_eq, fun i o1 _ o3 h1 h2 => ?_⟩
    exact hfr23.eq_out i (by omega) (by omega) o3 h1 h2
  have hfrAll : MemEqOutside3 mem m3 FULL_SCRATCH_BASE XMSS_SCRATCH_END
      sigOutPtr (sigOutPtr + p.xmssSigBytes) rootOutPtr (rootOutPtr + p.n) :=
    memEqOutside3_trans hfr1_xmss (memEqOutside3_trans hfr12_xmss hfr23_xmss)
  have hstepClimb : Steps slhDsaModule { stack := [], locals := locs5, mem := m2 }
      [.localGet 0, u32 ADDR_CLIMB_NODE, .localGet 6, .localGet 6,
       .localGet 12, .localGet 11, .localGet 3, .localGet 4, .localGet 5,
       u32 Spec.TREE, u32 0, .localGet 8, .call FN_CLIMB]
      .normal { stack := [], locals := locs5, mem := m3 }
      (climbTrace H pid ADDR_CLIMB_NODE authPtr p.hp pkSeedPtr rootOutPtr) := by
    apply step_localGet e0
    apply step_u32
    apply step_localGet e6
    apply step_localGet e6
    apply step_localGet e12
    apply step_localGet e11
    apply step_localGet e3
    apply step_localGet e4
    apply step_localGet e5
    apply step_u32
    apply step_u32
    apply step_localGet e8
    exact hClimb [] locs5
  refine ⟨m3, ?_, hconst3, hfrAll, hsig3, hrootEq⟩
  intro stk locs
  have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      fnXmssSignAndRoot.body .normal { stack := [], locals := locs5, mem := m3 }
      (xmssSignAndRootTrace H pid msgPtr skSeedPtr pkSeedPtr sigOutPtr rootOutPtr) := by
    unfold fnXmssSignAndRoot xmssSignAndRootTrace
    dsimp only
    have ha := steps_append hstepPreamble hloopSteps
    have hb := steps_append ha hstepClimb
    simpa [List.append_assoc, pBase, authPtr] using hb
  exact steps_call_void hfn rfl rfl rfl (Or.inl rfl) hbody

/-! ## 6. `FN_XMSS_PK_FROM_SIG` (`fnXmssPkFromSig`) -/

/-- Leakage trace of `FN_XMSS_PK_FROM_SIG`, parameterized by public verification inputs
    `(H, pid, sigPtr, msgPtr, pkSeedPtr, outPtr, msg)`. -/
def xmssPkFromSigTrace (H : SlhHashContract)
    (pid sigPtr msgPtr pkSeedPtr outPtr : Nat) (msg : Spec.Bytes) : List WasmLeak :=
  let p := paramOfId pid
  let authPtr := sigPtr + p.len * p.n
  [.load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_N) 4,
   .load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_HP) 4,
   .load (ADDR_PARAMS + pid * PARAM_STRIDE + P_OFF_LEN) 4] ++
  wotsPkFromSigTrace H pid sigPtr msgPtr pkSeedPtr ADDR_CLIMB_NODE msg ++
  climbTrace H pid ADDR_CLIMB_NODE authPtr p.hp pkSeedPtr outPtr

/-- Full verification of `FN_XMSS_PK_FROM_SIG` (`fnXmssPkFromSig`).
    Note: allows `msgPtr = outPtr = ADDR_HT_ROOT` (in-place hypertree verification loop). -/
theorem fnXmssPkFromSig_verified (H : SlhHashContract)
    (pid leaf sigPtr msgPtr pkSeedPtr layer : Nat) (tree : BitVec 64) (outPtr : Nat)
    (mem : Mem) (sig msg pkSeed : Spec.Bytes)
    (hpid : pid < 12)
    (hconst : SlhConstantsOK mem)
    (hleaf : leaf < 2 ^ 32)
    (hlayer : layer < 2 ^ 32)
    (hsigBase : CLIMB_SCRATCH_END ≤ sigPtr)
    (hsigBound : sigPtr + (paramOfId pid).xmssSigBytes ≤ mem.size)
    (hsig32 : sigPtr + (paramOfId pid).xmssSigBytes < 2 ^ 32)
    (hmsgBase : WOTS_SCRATCH_END ≤ msgPtr)
    (hmsgBound : msgPtr + (paramOfId pid).n ≤ mem.size)
    (hmsg32 : msgPtr + (paramOfId pid).n < 2 ^ 32)
    (hpkBase : CLIMB_SCRATCH_END ≤ pkSeedPtr)
    (hpkBound : pkSeedPtr + (paramOfId pid).n ≤ mem.size)
    (hpk32 : pkSeedPtr + (paramOfId pid).n < 2 ^ 32)
    (houtBase : WOTS_SCRATCH_END ≤ outPtr)
    (houtBound : outPtr + (paramOfId pid).n ≤ mem.size)
    (hout32 : outPtr + (paramOfId pid).n < 2 ^ 32)
    (hsigLen : sig.length = (paramOfId pid).xmssSigBytes)
    (hsigBytes : readBytes mem sigPtr (paramOfId pid).xmssSigBytes = sig)
    (hmsgLen : msg.length = (paramOfId pid).n)
    (hmsgBytes : readBytes mem msgPtr (paramOfId pid).n = msg)
    (hpkLen : pkSeed.length = (paramOfId pid).n)
    (hpkBytes : readBytes mem pkSeedPtr (paramOfId pid).n = pkSeed) :
    ∃ mem',
      (∀ stk locs, Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i64 tree ::
                   .i32 (BitVec.ofNat 32 layer) :: .i32 (BitVec.ofNat 32 pkSeedPtr) ::
                   .i32 (BitVec.ofNat 32 msgPtr) :: .i32 (BitVec.ofNat 32 sigPtr) ::
                   .i32 (BitVec.ofNat 32 leaf) :: .i32 (BitVec.ofNat 32 pid) :: stk,
          locals := locs, mem := mem }
        [.call FN_XMSS_PK_FROM_SIG] .normal { stack := stk, locals := locs, mem := mem' }
        (xmssPkFromSigTrace H pid sigPtr msgPtr pkSeedPtr outPtr msg)) ∧
      SlhConstantsOK mem' ∧
      MemEqOutside2 mem mem' FULL_SCRATCH_BASE XMSS_SCRATCH_END
        outPtr (outPtr + (paramOfId pid).n) ∧
      readBytes mem' outPtr (paramOfId pid).n =
        Spec.xmssPkFromSig (paramOfId pid) leaf sig msg pkSeed
          (layerTreeAdrs layer tree.toNat) := by
  have hfn : slhDsaModule.funcs[FN_XMSS_PK_FROM_SIG]? = some fnXmssPkFromSig := rfl
  have hxp := paramOfId_xmss_props hpid
  let p := paramOfId pid
  have hpn_eq : p.n = (paramOfId pid).n := rfl
  have hphp_eq : p.hp = (paramOfId pid).hp := rfl
  have hplen_eq : p.len = (paramOfId pid).len := rfl
  have hpln_eq : p.len * p.n = (paramOfId pid).len * (paramOfId pid).n := rfl
  have hphn_eq : p.hp * p.n = (paramOfId pid).hp * (paramOfId pid).n := rfl
  have hphn2_eq : p.hp * (paramOfId pid).n = p.hp * p.n := rfl
  have hxsig_eq : p.xmssSigBytes = (paramOfId pid).xmssSigBytes := rfl
  have hlay := xmss_layout_bounds
  have hpv : p.Valid := hxp.1
  have hpn32 : p.n ≤ 32 := hxp.2.2.1
  have hhp9 : p.hp ≤ 9 := hxp.2.2.2.2.2.1
  have hsigEq : p.xmssSigBytes = p.len * p.n + p.hp * p.n := hxp.2.2.2.2.2.2.2.2.1
  let authPtr := sigPtr + p.len * p.n
  have hauth_eq : authPtr = sigPtr + p.len * p.n := rfl
  let wsig := sig.take (p.len * p.n)
  let auth := (sig.drop (p.len * p.n)).take (p.hp * p.n)
  have hwsigLen : wsig.length = p.len * p.n := by
    simp only [wsig, List.length_take, hsigLen]; omega
  have hwsigBytes : readBytes mem sigPtr (p.len * p.n) = wsig := by
    simp only [wsig]
    rw [← hsigBytes, readBytes_take mem sigPtr p.xmssSigBytes (p.len * p.n) (by omega)]
  have hauthLen : auth.length = p.hp * p.n := by
    simp only [auth, List.length_take, List.length_drop, hsigLen]; omega
  have hauthBytes : readBytes mem authPtr (p.hp * p.n) = auth := by
    simp only [auth, authPtr]
    rw [← hsigBytes, readBytes_drop_take mem sigPtr p.xmssSigBytes (p.len * p.n) (p.hp * p.n) (by omega)]
  have hmsz_io : IO_END ≤ mem.size := hconst.2.1
  -- Step 1: FN_WOTS_PK_FROM_SIG -> ADDR_CLIMB_NODE
  obtain ⟨m1, hWots, hconst1, hfr1, hwpk1⟩ :=
    fnWotsPkFromSig_verified H pid sigPtr msgPtr pkSeedPtr layer tree leaf ADDR_CLIMB_NODE
      mem wsig msg pkSeed hpid hconst
      (by omega) (by omega) (by omega)
      hmsgBase hmsgBound hmsg32
      (by omega) hpkBound hpk32
      (by decide) (by omega) (by omega)
      hlayer hleaf hwsigLen hwsigBytes hmsgLen hmsgBytes hpkLen hpkBytes
  have hm1Sz : m1.size = mem.size := hfr1.size_eq.symm
  have hauth1 : readBytes m1 authPtr (p.hp * p.n) = auth := by
    rw [readBytes_frame2 hfr1 (Or.inr (by omega)) (Or.inr (by omega)), hauthBytes]
  have hpk1 : readBytes m1 pkSeedPtr p.n = pkSeed := by
    rw [readBytes_frame2 hfr1 (Or.inr (by omega)) (Or.inr (by omega)), hpkBytes]
  have hwpkLen : (Spec.wotsPkFromSig p wsig msg pkSeed (wotsAdrs layer tree.toNat leaf)).length = p.n := by
    rw [← hwpk1, readBytes_len]
  -- Step 2: FN_CLIMB -> outPtr
  obtain ⟨m2, hClimb, hconst2, hfr2, hres2⟩ :=
    fnClimb_verified H pid ADDR_CLIMB_NODE leaf leaf authPtr p.hp pkSeedPtr layer tree
      Spec.TREE 0 outPtr m1
      (Spec.wotsPkFromSig p wsig msg pkSeed (wotsAdrs layer tree.toNat leaf)) auth pkSeed
      hpid hconst1 (by omega) hleaf hleaf (fun _ _ => rfl)
      hlayer (by simp [Spec.TREE]) (by decide)
      (by omega) (by omega)
      (by omega) (Or.inr (by omega)) (by omega) (by omega)
      (by omega) (Or.inr hpkBase) (by omega) hpk32
      (by omega) (by omega) hout32
      hwpkLen hwpk1 hauthLen hauth1 hpkLen hpk1
  have hfr1_xmss : MemEqOutside2 mem m1 FULL_SCRATCH_BASE XMSS_SCRATCH_END outPtr (outPtr + p.n) := by
    refine ⟨hfr1.size_eq, fun i o1 _ h1 h2 => ?_⟩
    exact hfr1.eq_out i (by omega) (by omega) h1 h2
  have hfr2_xmss : MemEqOutside2 m1 m2 FULL_SCRATCH_BASE XMSS_SCRATCH_END outPtr (outPtr + p.n) :=
    memEqOutside3_collapse_12
      (memEqOutside3_mono hfr2 (Nat.le_refl _) (by omega)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
      (by decide) (by omega)
  have hfrAll : MemEqOutside2 mem m2 FULL_SCRATCH_BASE XMSS_SCRATCH_END outPtr (outPtr + p.n) :=
    memEqOutside2_trans hfr1_xmss hfr2_xmss
  refine ⟨m2, ?_, hconst2, hfrAll, ?_⟩
  · intro stk locs
    let args : List Val :=
      [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 leaf),
       .i32 (BitVec.ofNat 32 sigPtr), .i32 (BitVec.ofNat 32 msgPtr),
       .i32 (BitVec.ofNat 32 pkSeedPtr), .i32 (BitVec.ofNat 32 layer),
       .i64 tree, .i32 (BitVec.ofNat 32 outPtr)]
    let locs0 : Array Val := (args ++ fnXmssPkFromSig.locals.map defaultVal).toArray
    have hsz0 : locs0.size = 12 := rfl
    let pBase := ADDR_PARAMS + pid * PARAM_STRIDE
    let locs1 := locs0.set! 8 (.i32 (BitVec.ofNat 32 pBase))
    let locs2 := locs1.set! 9 (.i32 (BitVec.ofNat 32 p.n))
    let locs3 := locs2.set! 10 (.i32 (BitVec.ofNat 32 p.hp))
    let locs4 := locs3.set! 11 (.i32 (BitVec.ofNat 32 authPtr))
    have hpb32 : pBase < 2 ^ 32 := by simp [pBase, ADDR_PARAMS, PARAM_STRIDE]; omega
    have hloadN : memLoad32LE mem (pBase + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) :=
      (hconst.2.2 pid hpid).2.1
    have hloadHp : memLoad32LE mem (pBase + P_OFF_HP) = .ok (BitVec.ofNat 32 p.hp) :=
      (hconst.2.2 pid hpid).2.2.2.2.1
    have hloadLen : memLoad32LE mem (pBase + P_OFF_LEN) = .ok (BitVec.ofNat 32 p.len) :=
      (hconst.2.2 pid hpid).2.2.2.2.2.2.2.2.2.1
    have h1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 8) .normal { stack := [], locals := locs1, mem := mem } [] :=
      steps_setParamBase (by rfl) (by rw [hsz0]; decide)
    have h2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
        (loadParam32 8 P_OFF_N ++ [.localSet 9]) .normal
        { stack := [], locals := locs2, mem := mem } [.load (pBase + P_OFF_N) 4] := by
      unfold loadParam32; simp only [List.cons_append, List.nil_append]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pBase)) (by simp [locs1, hsz0])
      apply step_i32Load_off hpb32 hloadN
      exact step_localSet (by simp [locs1, hsz0]) (steps_nil _ _)
    have h3 : Steps slhDsaModule { stack := [], locals := locs2, mem := mem }
        (loadParam32 8 P_OFF_HP ++ [.localSet 10]) .normal
        { stack := [], locals := locs3, mem := mem } [.load (pBase + P_OFF_HP) 4] := by
      unfold loadParam32; simp only [List.cons_append, List.nil_append]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pBase)) (by simp [locs2, locs1, hsz0])
      apply step_i32Load_off hpb32 hloadHp
      exact step_localSet (by simp [locs2, locs1, hsz0]) (steps_nil _ _)
    have h4 : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        ([.localGet 2] ++ loadParam32 8 P_OFF_LEN ++
         [.localGet 9, .i32Mul, .i32Add, .localSet 11,
          .localGet 0, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6, .localGet 1,
          u32 ADDR_CLIMB_NODE, .call FN_WOTS_PK_FROM_SIG])
        .normal { stack := [], locals := locs4, mem := m1 }
        ([.load (pBase + P_OFF_LEN) 4] ++
         wotsPkFromSigTrace H pid sigPtr msgPtr pkSeedPtr ADDR_CLIMB_NODE msg) := by
      unfold loadParam32; simp only [List.cons_append, List.nil_append]
      apply step_localGet (v := .i32 (BitVec.ofNat 32 sigPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pBase)) (by simp [locs3, locs2, locs1, hsz0])
      apply step_i32Load_off hpb32 hloadLen
      apply step_localGet (v := .i32 (BitVec.ofNat 32 p.n)) (by simp [locs3, locs2, locs1, hsz0])
      apply step_i32Mul
      rw [bv32_mul]
      apply step_i32Add
      rw [bv32_add]
      apply step_localSet (by simp [locs3, locs2, locs1, hsz0])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pid)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 sigPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 msgPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pkSeedPtr)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 layer)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i64 tree) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 leaf)) (by simp [locs3, locs2, locs1, locs0, args])
      apply step_u32
      exact hWots [] locs4
    have h5 : Steps slhDsaModule { stack := [], locals := locs4, mem := m1 }
        [.localGet 0, u32 ADDR_CLIMB_NODE, .localGet 1, .localGet 1,
         .localGet 11, .localGet 10, .localGet 4, .localGet 5, .localGet 6,
         u32 Spec.TREE, u32 0, .localGet 7, .call FN_CLIMB]
        .normal { stack := [], locals := locs4, mem := m2 }
        (climbTrace H pid ADDR_CLIMB_NODE authPtr p.hp pkSeedPtr outPtr) := by
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pid)) (by simp [locs4, locs3, locs2, locs1, locs0, args])
      apply step_u32
      apply step_localGet (v := .i32 (BitVec.ofNat 32 leaf)) (by simp [locs4, locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 leaf)) (by simp [locs4, locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 authPtr)) (by simp [locs4, locs3, locs2, locs1, hsz0])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 p.hp)) (by simp [locs4, locs3, locs2, locs1, hsz0])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 pkSeedPtr)) (by simp [locs4, locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i32 (BitVec.ofNat 32 layer)) (by simp [locs4, locs3, locs2, locs1, locs0, args])
      apply step_localGet (v := .i64 tree) (by simp [locs4, locs3, locs2, locs1, locs0, args])
      apply step_u32
      apply step_u32
      apply step_localGet (v := .i32 (BitVec.ofNat 32 outPtr)) (by simp [locs4, locs3, locs2, locs1, locs0, args])
      exact hClimb [] locs4
    have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        fnXmssPkFromSig.body .normal { stack := [], locals := locs4, mem := m2 }
        (xmssPkFromSigTrace H pid sigPtr msgPtr pkSeedPtr outPtr msg) := by
      unfold fnXmssPkFromSig xmssPkFromSigTrace
      dsimp only
      have ha := steps_append0 h1 h2
      have hb := steps_append ha h3
      have hc := steps_append hb h4
      have hd := steps_append hc h5
      simpa [List.append_assoc, pBase, authPtr] using hd
    exact steps_call_void hfn rfl rfl rfl (Or.inl rfl) hbody
  · exact hres2

end Wasm.ProofSlhXmss
