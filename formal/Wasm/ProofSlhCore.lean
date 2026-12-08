import Wasm.SlhRules
import Wasm.ProofSlhHash
import Wasm.ProofSlhXmss
import Wasm.ProofSlhFors
import Proofs.SpecRoundTrip

/-!
# Top-Level SLH-DSA Core Export Proofs (`Wasm.ProofSlhCore`)

Verifies functional correctness, constant-time leakage independence (`WasmLeak`),
`SlhConstantsOK` preservation, and `ScratchZeroFull` for the 3 core SLH-DSA exports
of `Wasm.SlhDsaModule.slhDsaModule`:

- `FN_SLH_KEYGEN_INTERNAL` (33, export `"slh_keygen_internal"`)
- `FN_SLH_SIGN_FINISH` (39, export `"slh_sign_finish"`)
- `FN_SLH_VERIFY_FINISH` (40, export `"slh_verify_finish"`)
-/

namespace Wasm.ProofSlhCore

open Wasm
open Wasm.Rules
open Wasm.ProofHelpers
open Wasm.PrimitivesModule
open Wasm.SlhDsaModule
open Wasm.SlhRules
open Wasm.ProofSlhHash

/-! ## 1. Module Lookups, Parameter Bounds & Utility Lemmas -/

private theorem lookupExport_keygen :
    lookupExport slhDsaModule "slh_keygen_internal" = some FN_SLH_KEYGEN_INTERNAL := by decide

private theorem fnSlhKeygenInternal_lookup :
    slhDsaModule.funcs[FN_SLH_KEYGEN_INTERNAL]? = some fnSlhKeygenInternal := rfl

private theorem lookupExport_sign_finish :
    lookupExport slhDsaModule "slh_sign_finish" = some FN_SLH_SIGN_FINISH := by decide

private theorem fnSlhSignFinish_lookup :
    slhDsaModule.funcs[FN_SLH_SIGN_FINISH]? = some fnSlhSignFinish := rfl

private theorem lookupExport_verify_finish :
    lookupExport slhDsaModule "slh_verify_finish" = some FN_SLH_VERIFY_FINISH := by decide

private theorem fnSlhVerifyFinish_lookup :
    slhDsaModule.funcs[FN_SLH_VERIFY_FINISH]? = some fnSlhVerifyFinish := rfl

private theorem lookupExport_bytes_equal_core :
    lookupExport slhDsaModule "bytes_equal_core" = some FN_BYTES_EQUAL_CORE := by decide

private theorem fnBytesEqualCore_lookup :
    slhDsaModule.funcs[FN_BYTES_EQUAL_CORE]? = some fnBytesEqualCore := rfl

private theorem paramOfId_core_props {pid : Nat} (hpid : pid < 12) :
    let p := paramOfId pid
    16 ≤ p.n ∧ p.n ≤ 32 ∧
    2 ≤ p.d ∧ p.d ≤ 22 ∧
    1 ≤ p.hp ∧ p.hp ≤ 9 ∧
    p.h = p.d * p.hp ∧
    p.h / p.d = p.hp ∧
    p.h - p.hp ≤ 64 ∧
    1 ≤ p.a ∧ p.a ≤ 14 ∧
    1 ≤ p.k ∧ p.k ≤ 35 ∧
    p.m ≤ 49 ∧
    p.m = p.mdBytes + p.treeBytes + p.leafBytes ∧
    1 ≤ p.treeBytes ∧ p.treeBytes ≤ 8 ∧
    1 ≤ p.leafBytes ∧ p.leafBytes ≤ 2 ∧
    p.forsSigBytes ≤ 16800 ∧
    p.xmssSigBytes ≤ 2432 ∧
    p.sigBytes = p.n + p.forsSigBytes + p.d * p.xmssSigBytes ∧
    p.sigBytes ≤ 49856 ∧
    2 ^ p.hp ≤ 512 := by
  match pid with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | n + 12 => omega

private theorem readBytes_len (m : Mem) (src len : Nat) :
    (readBytes m src len).length = len := by
  simp [readBytes]

private theorem readBytes_append (m : Mem) (src a b : Nat) :
    readBytes m src (a + b) = readBytes m src a ++ readBytes m (src + a) b := by
  simp only [readBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.add_assoc]

private theorem readBytes_sub {m : Mem} {src total off len : Nat} {bs : Spec.Bytes}
    (h : readBytes m src total = bs) (hle : off + len ≤ total) :
    readBytes m (src + off) len = (bs.drop off).take len := by
  subst h
  have h1 : total = off + (len + (total - (off + len))) := by omega
  rw [h1, readBytes_append, readBytes_append]
  have hlen1 : (readBytes m src off).length = off := readBytes_len m src off
  have hlen2 : (readBytes m (src + off) len).length = len := readBytes_len m (src + off) len
  rw [List.drop_left' hlen1, List.take_left' hlen2]

private theorem readBytes_block {m : Mem} {p : Spec.Params} {src count i : Nat} {bs : Spec.Bytes}
    (h : readBytes m src (count * p.n) = bs) (hi : i < count) :
    readBytes m (src + i * p.n) p.n = Spec.block p bs i := by
  unfold Spec.block
  have hle : i * p.n + p.n ≤ count * p.n := by
    have : (i + 1) * p.n ≤ count * p.n := Nat.mul_le_mul_right p.n (by omega)
    simpa [Nat.add_mul, Nat.one_mul] using this
  exact readBytes_sub h hle

private theorem memLoad8_of_readBytes {m : Mem} {src len i : Nat} {bs : Spec.Bytes}
    (hbound : src + len ≤ m.size) (hrb : readBytes m src len = bs) (hi : i < len) :
    memLoad8 m (src + i) = .ok (bs[i]'(by rw [← hrb, readBytes_len]; exact hi)) := by
  have hlt : src + i < m.size := by omega
  simp only [memLoad8, hlt, ↓reduceDIte]
  congr 1
  have hget : (readBytes m src len)[i]'(by rw [readBytes_len]; exact hi) = m[src + i]'hlt := by
    simp [readBytes, hlt]
  simpa [hrb] using hget.symm

private theorem readBytes_congr {m1 m2 : Mem} {src len : Nat}
    (hsz : m1.size = m2.size)
    (heq : ∀ k, src ≤ k → k < src + len → ∀ (h1 : k < m1.size) (h2 : k < m2.size),
      m1[k]'h1 = m2[k]'h2) :
    readBytes m2 src len = readBytes m1 src len := by
  simp only [readBytes, List.map_inj_left, List.mem_range]
  intro i hi
  by_cases h1 : src + i < m1.size
  · have h2 : src + i < m2.size := hsz ▸ h1
    simp only [h1, h2, ↓reduceDIte]
    exact (heq (src + i) (by omega) (by omega) h1 h2).symm
  · have h2 : ¬(src + i < m2.size) := hsz ▸ h1
    simp only [h1, h2, ↓reduceDIte]

private theorem readBytes_frame2 {m1 m2 : Mem} {l1 h1 l2 h2 src len : Nat}
    (hfr : MemEqOutside2 m1 m2 l1 h1 l2 h2)
    (hd1 : src + len ≤ l1 ∨ h1 ≤ src)
    (hd2 : src + len ≤ l2 ∨ h2 ≤ src) :
    readBytes m2 src len = readBytes m1 src len :=
  readBytes_congr hfr.size_eq (fun k hk1 hk2 p1 p2 =>
    hfr.eq_out k (by omega) (by omega) p1 p2)

private theorem readBytes_frame3 {m1 m2 : Mem} {l1 h1 l2 h2 l3 h3 src len : Nat}
    (hfr : Wasm.ProofSlhWots.MemEqOutside3 m1 m2 l1 h1 l2 h2 l3 h3)
    (hd1 : src + len ≤ l1 ∨ h1 ≤ src)
    (hd2 : src + len ≤ l2 ∨ h2 ≤ src)
    (hd3 : src + len ≤ l3 ∨ h3 ≤ src) :
    readBytes m2 src len = readBytes m1 src len :=
  readBytes_congr hfr.size_eq (fun k hk1 hk2 p1 p2 =>
    hfr.eq_out k (by omega) (by omega) (by omega) p1 p2)

private theorem step_memCopyNat {mod dst src len stk locs mem mem1 is out st' tr}
    (hdst : dst < 2 ^ 32) (hsrc : src < 2 ^ 32) (hlen : len < 2 ^ 32)
    (hcopy : memCopy mem dst src len = .ok mem1)
    (h : Steps mod { stack := stk, locals := locs, mem := mem1 } is out st' tr) :
    Steps mod { stack := .i32 (BitVec.ofNat 32 len) :: .i32 (BitVec.ofNat 32 src) ::
                         .i32 (BitVec.ofNat 32 dst) :: stk,
                locals := locs, mem := mem }
      (.memoryCopy :: is) out st' (.copy dst src len :: tr) := by
  have hcopy' : memCopy mem (BitVec.ofNat 32 dst).toNat (BitVec.ofNat 32 src).toNat
      (BitVec.ofNat 32 len).toNat = .ok mem1 := by
    rw [bv32_toNat_lt hdst, bv32_toNat_lt hsrc, bv32_toNat_lt hlen]; exact hcopy
  simpa [bv32_toNat_lt hdst, bv32_toNat_lt hsrc, bv32_toNat_lt hlen] using step_memoryCopy hcopy' h

private theorem steps_call_of_runsExport {mod : Module} {name : String} {fIdx : Nat} {fn : Func}
    {args resVals stk : List Val} {locs : Array Val} {mem mem' : Mem} {tr : List WasmLeak}
    (hexp : lookupExport mod name = some fIdx)
    (hfn : mod.funcs[fIdx]? = some fn)
    (hlen : args.length = fn.params.length)
    (hrun : RunsExport mod name args mem resVals mem' tr) :
    Steps mod { stack := args.reverse ++ stk, locals := locs, mem := mem }
      [.call fIdx] .normal { stack := resVals.reverse ++ stk, locals := locs, mem := mem' } tr := by
  rcases hrun with ⟨fuel, hfuel⟩
  unfold evalExport at hfuel
  rw [hexp] at hfuel
  dsimp only at hfuel
  rw [hfn] at hfuel
  dsimp only at hfuel
  simp only [bind, Except.bind] at hfuel
  split at hfuel
  · cases hfuel
  · rename_i htypes_false
    have htypes : checkArgTypes args fn.params = true := by
      cases h : checkArgTypes args fn.params <;> simp_all
    cases hbody : evalInstrs mod fuel fn.body
        { stack := [], locals := (args ++ fn.locals.map defaultVal).toArray, mem := mem } with
    | error e => rw [hbody] at hfuel; cases hfuel
    | ok res =>
      rcases res with ⟨out, st, tr'⟩
      rw [hbody] at hfuel
      dsimp only at hfuel
      have hpop_args : popN fn.params.length (args.reverse ++ stk) = .ok (args, stk) := by
        rw [← hlen]; exact popN_append_reverse args stk
      match out with
      | .normal | .returning =>
        dsimp only at hfuel
        cases hpopR : popN fn.results.length st.stack with
        | error e => rw [hpopR] at hfuel; cases hfuel
        | ok pr =>
          rcases pr with ⟨rv, rest⟩
          rw [hpopR] at hfuel
          dsimp only at hfuel
          split at hfuel
          · cases hfuel
          · rename_i hrt_false
            have hrt : checkArgTypes rv fn.results = true := by
              cases h : checkArgTypes rv fn.results <;> simp_all
            injection hfuel with hfuel'
            have hrv : rv = resVals := congrArg Prod.fst hfuel'
            have hmem' : st.mem = mem' := congrArg (fun x => x.2.1) hfuel'
            have htr' : tr' = tr := congrArg (fun x => x.2.2) hfuel'
            subst hrv; subst hmem'; subst htr'
            apply steps_single
            refine ⟨fuel + 1, ?_⟩
            simp only [evalInstr, hfn, bind, Except.bind, hpop_args, htypes,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbody, hpopR, hrt]
      | .branch _ => cases hfuel

private theorem slh_bytes_equal_core
    {mem : Mem} {aPtr bPtr len : Nat} {a b : Spec.Bytes}
    (haLen : a.length = len) (hbLen : b.length = len)
    (haBound : aPtr + len ≤ mem.size) (hbBound : bPtr + len ≤ mem.size)
    (ha32 : aPtr + len < 2 ^ 32) (hb32 : bPtr + len < 2 ^ 32)
    (haBytes : readBytes mem aPtr len = a) (hbBytes : readBytes mem bPtr len = b) :
    ∃ tr, ∀ stk locs,
      Steps slhDsaModule
        { stack := .i32 (BitVec.ofNat 32 len) :: .i32 (BitVec.ofNat 32 bPtr) ::
                   .i32 (BitVec.ofNat 32 len) :: .i32 (BitVec.ofNat 32 aPtr) :: stk,
          locals := locs, mem := mem }
        [.call FN_BYTES_EQUAL_CORE] .normal
        { stack := .i32 (if a == b then 1#32 else 0#32) :: stk, locals := locs, mem := mem } tr := by
  obtain ⟨tr, hforAll⟩ := Wasm.ProofSha256.bytes_equal_core_verified aPtr len bPtr len ha32 hb32
  have hrunPrim := hforAll mem a b haLen hbLen haBytes hbBytes haBound hbBound
  have hrunSlh : RunsExport slhDsaModule "bytes_equal_core"
      [.i32 (BitVec.ofNat 32 aPtr), .i32 (BitVec.ofNat 32 len),
       .i32 (BitVec.ofNat 32 bPtr), .i32 (BitVec.ofNat 32 len)]
      mem [.i32 (if a == b then 1#32 else 0#32)] mem tr := by
    rcases hrunPrim with ⟨fuel, hfuel⟩
    exact ⟨fuel, evalExport_mod_extend slhDsaModule_extends_primitives slhDsaModule_extends_exports hfuel⟩
  refine ⟨tr, fun stk locs => ?_⟩
  have hst := steps_call_of_runsExport (stk := stk) (locs := locs)
    lookupExport_bytes_equal_core fnBytesEqualCore_lookup rfl hrunSlh
  simpa using hst

/-! ## 2. BitVector & `toInt` Lemmas for Digest Parsing -/

private theorem toInt_append_singleton (l : Spec.Bytes) (b : BitVec 8) :
    Spec.toInt (l ++ [b]) = 256 * Spec.toInt l + b.toNat := by
  simp [Spec.toInt, List.foldl_append]

private theorem testBit_256_mul_add (t b j : Nat) (hb : b < 256) :
    Nat.testBit (256 * t + b) j = if j < 8 then Nat.testBit b j else Nat.testBit t (j - 8) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split
  · rename_i hj
    have hpow : 256 = 2 ^ (8 - j) * 2 ^ j := by
      rw [← Nat.pow_add, show 8 - j + j = 8 by omega]
    have heven : 2 ∣ 2 ^ (8 - j) := by
      obtain ⟨k, hk⟩ : ∃ k, 8 - j = k + 1 := ⟨7 - j, by omega⟩
      rw [hk, Nat.pow_succ]; exact ⟨2 ^ k, by omega⟩
    have hdiv : (256 * t + b) / 2 ^ j = 2 ^ (8 - j) * t + b / 2 ^ j := by
      rw [hpow, show 2 ^ (8 - j) * 2 ^ j * t + b = b + 2 ^ j * (2 ^ (8 - j) * t) by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ j) t, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (8 - j) * t) (2 ^ j), Nat.add_comm]]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]; omega
    rw [hdiv]
    obtain ⟨m, hm⟩ := heven
    rw [hm, Nat.mul_assoc, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
        show 2 * (m * t) + b / 2 ^ j = b / 2 ^ j + 2 * (m * t) by omega, Nat.add_mul_mod_self_left]
  · rename_i hj
    have hpow : 2 ^ j = 256 * 2 ^ (j - 8) := by
      calc 2 ^ j = 2 ^ (8 + (j - 8)) := by congr 1; omega
        _ = 2 ^ 8 * 2 ^ (j - 8) := Nat.pow_add 2 8 (j - 8)
        _ = 256 * 2 ^ (j - 8) := rfl
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (256 * t + b) / 256 = t := by
      rw [show 256 * t + b = b + 256 * t by omega, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [hdiv]

private theorem bv64_shl8_or_byte (t : Nat) (b : BitVec 8) :
    (BitVec.ofNat 64 t <<< ((8#64).toNat % 64)) ||| (b.zeroExtend 32).zeroExtend 64 =
      BitVec.ofNat 64 (256 * t + b.toNat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h8 : (8#64).toNat % 64 = 8 := by decide
  rw [h8]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    getLsbD_zeroExtend', hj, decide_true, Bool.true_and, testBit_256_mul_add t b.toNat j b.isLt]
  by_cases hj8 : j < 8
  · have hj32 : j < 32 := by omega
    simp [hj8, hj32, BitVec.getLsbD]
  · have hge8 : 8 ≤ j := by omega
    have hsub : j - 8 < 64 := by omega
    simp [hj8, hge8, hsub]

private theorem bv32_shl8_or_byte (t : Nat) (b : BitVec 8) :
    (BitVec.ofNat 32 t <<< ((8#32).toNat % 32)) ||| b.zeroExtend 32 =
      BitVec.ofNat 32 (256 * t + b.toNat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h8 : (8#32).toNat % 32 = 8 := by decide
  rw [h8]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    getLsbD_zeroExtend', hj, decide_true, Bool.true_and, testBit_256_mul_add t b.toNat j b.isLt]
  by_cases hj8 : j < 8
  · simp [hj8, BitVec.getLsbD]
  · have hge8 : 8 ≤ j := by omega
    have hsub : j - 8 < 32 := by omega
    simp [hj8, hge8, hsub]

private theorem bv_and_two_pow_sub_one (w : Nat) (x bits : Nat) :
    BitVec.ofNat w x &&& BitVec.ofNat w (2 ^ bits - 1) = BitVec.ofNat w (x % 2 ^ bits) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and,
    Nat.testBit_mod_two_pow]
  rw [Nat.testBit_two_pow_sub_one, Bool.and_comm]

private theorem bv64_wrap_and_mask (tree hp : Nat) :
    (BitVec.ofNat 64 tree).truncate 32 &&& BitVec.ofNat 32 (2 ^ hp - 1) =
      BitVec.ofNat 32 (tree % 2 ^ hp) := by
  have htr : (BitVec.ofNat 64 tree).truncate 32 = BitVec.ofNat 32 tree := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [hj]
  rw [htr]
  exact bv_and_two_pow_sub_one 32 tree hp

private theorem bv64_shr_hp (tree hp : Nat) (htree : tree < 2 ^ 64) (hhp : hp < 64) :
    BitVec.ofNat 64 tree >>> (((BitVec.ofNat 32 hp).zeroExtend 64).toNat % 64) =
      BitVec.ofNat 64 (tree >>> hp) := by
  have hhp32 : hp < 2 ^ 32 := by omega
  have hshift : ((BitVec.ofNat 32 hp).zeroExtend 64).toNat % 64 = hp := by
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hhp32, Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt hhp]
  rw [hshift]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htree,
    Nat.shiftRight_eq_div_pow]
  have hdiv : tree / 2 ^ hp < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) htree
  rw [Nat.mod_eq_of_lt hdiv]

/-! ## 3. Shared `parseDigestIndices` Verification -/

def parseDigestIndicesTrace (pid : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  [.load (base + P_OFF_MD_BYTES) 4,
   .load (base + P_OFF_TREE_BYTES) 4,
   .load (base + P_OFF_LEAF_BYTES) 4] ++
  wasmForTrace p.treeBytes (fun k => [.load (ADDR_SLH_DIGEST + p.mdBytes + k) 1]) ++
  [.load (base + P_OFF_TREE_MASK) 8] ++
  wasmForTrace p.leafBytes (fun k => [.load (ADDR_SLH_DIGEST + p.mdBytes + p.treeBytes + k) 1]) ++
  [.load (base + P_OFF_LEAF_MASK) 4]

private theorem steps_parseTreeLoop
    {pid : Nat} (hpid : pid < 12)
    {mem : Mem} {digest : Spec.Bytes}
    (hconst : SlhConstantsOK mem)
    (hdig : readBytes mem ADDR_SLH_DIGEST (paramOfId pid).m = digest)
    {locs : Array Val} (hsz : locs.size = 17)
    (h3 : locs[3]? = some (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE))))
    (h7 : locs[7]? = some (.i32 (BitVec.ofNat 32 (paramOfId pid).mdBytes)))
    (h8 : locs[8]? = some (.i32 (BitVec.ofNat 32 (paramOfId pid).treeBytes)))
    (h9 : locs[9]? = some (.i32 (BitVec.ofNat 32 (paramOfId pid).leafBytes)))
    (h16 : locs[16]? = some (.i64 0#64)) :
    let p := paramOfId pid
    let tmpTree := (digest.drop p.mdBytes).take p.treeBytes
    ∃ locs',
      Steps slhDsaModule { stack := [], locals := locs, mem := mem }
        (wasmFor 10 [.localGet 8] [
          .localGet 16, u64 8, .i64Shl,
          u32 ADDR_SLH_DIGEST, .localGet 7, .i32Add, .localGet 10, .i32Add,
          .i32Load8U 0, .i64ExtendI32U, .i64Or, .localSet 16
        ])
        .normal { stack := [], locals := locs', mem := mem }
        (wasmForTrace p.treeBytes (fun k => [.load (ADDR_SLH_DIGEST + p.mdBytes + k) 1])) ∧
      locs'.size = 17 ∧
      locs'[3]? = some (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE))) ∧
      locs'[7]? = some (.i32 (BitVec.ofNat 32 p.mdBytes)) ∧
      locs'[8]? = some (.i32 (BitVec.ofNat 32 p.treeBytes)) ∧
      locs'[9]? = some (.i32 (BitVec.ofNat 32 p.leafBytes)) ∧
      locs'[16]? = some (.i64 (BitVec.ofNat 64 (Spec.toInt tmpTree))) ∧
      (∀ idx, idx < 17 → idx ≠ 10 → idx ≠ 16 → locs'[idx]? = locs[idx]?) := by
  let p := paramOfId pid
  have hp_eq : paramOfId pid = p := rfl
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hprops := paramOfId_core_props hpid
  simp only [hp_eq] at hprops hdig h7 h8 h9
  rcases hprops with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmHi, hmEq, _, htreeBHi, _, _, _, _, _, _, _⟩
  have hioSz : IO_END ≤ mem.size := hconst.2.1
  have hdigSz : ADDR_SLH_DIGEST + p.m ≤ mem.size := by
    simp only [ADDR_SLH_DIGEST, IO_END] at hioSz ⊢; omega
  let tmpTree := (digest.drop p.mdBytes).take p.treeBytes
  have htmpTree : readBytes mem (ADDR_SLH_DIGEST + p.mdBytes) p.treeBytes = tmpTree :=
    readBytes_sub hdig (by omega)
  have htmpTreeLen : tmpTree.length = p.treeBytes := by rw [← htmpTree, readBytes_len]
  let Inv (k : Nat) (ls : Array Val) (m : Mem) : Prop :=
    m = mem ∧
    ls[3]? = some (.i32 (BitVec.ofNat 32 base)) ∧
    ls[7]? = some (.i32 (BitVec.ofNat 32 p.mdBytes)) ∧
    ls[8]? = some (.i32 (BitVec.ofNat 32 p.treeBytes)) ∧
    ls[9]? = some (.i32 (BitVec.ofNat 32 p.leafBytes)) ∧
    ls[16]? = some (.i64 (BitVec.ofNat 64 (Spec.toInt (tmpTree.take k)))) ∧
    (∀ idx, idx < 17 → idx ≠ 10 → idx ≠ 16 → ls[idx]? = locs[idx]?)
  have hInv0 : Inv 0 (locs.set! 10 (.i32 0#32)) mem := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [getElem?_set!_ne (by decide)]; exact h3
    · rw [getElem?_set!_ne (by decide)]; exact h7
    · rw [getElem?_set!_ne (by decide)]; exact h8
    · rw [getElem?_set!_ne (by decide)]; exact h9
    · rw [getElem?_set!_ne (by decide)]; simpa [Spec.toInt] using h16
    · intro idx _ h10 _; rw [getElem?_set!_ne (by omega)]
  obtain ⟨ls', m', hLoop, hls'Sz, _, hEnd⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 10) (n := p.treeBytes) (nLocals := 17)
      (stk := []) (by omega) (by decide)
      (fun k => [.load (ADDR_SLH_DIGEST + p.mdBytes + k) 1]) Inv
      (fun _ _ ls m hinv _ => step_localGet hinv.2.2.2.1 (steps_nil _ _))
      (fun k hk ls m hinv hlsSz hlk => by
        rcases hinv with ⟨hm, l3, l7, l8, l9, l16, loth⟩
        subst hm
        have haddr32 : ADDR_SLH_DIGEST + p.mdBytes + k < 2 ^ 32 := by
          simp only [ADDR_SLH_DIGEST]; omega
        have hsum :
            BitVec.ofNat 32 ADDR_SLH_DIGEST + BitVec.ofNat 32 p.mdBytes + BitVec.ofNat 32 k =
              BitVec.ofNat 32 (ADDR_SLH_DIGEST + p.mdBytes + k) := by
          rw [bv32_add, bv32_add]
        have hbyte : memLoad8 m (ADDR_SLH_DIGEST + p.mdBytes + k) =
            .ok (tmpTree[k]'(by rw [htmpTreeLen]; exact hk)) := by
          have := memLoad8_of_readBytes (by omega : ADDR_SLH_DIGEST + p.mdBytes + p.treeBytes ≤ m.size)
            htmpTree hk
          simpa [Nat.add_assoc] using this
        let b := tmpTree[k]'(by rw [htmpTreeLen]; exact hk)
        let ls1 := ls.set! 16 (.i64 (BitVec.ofNat 64 (Spec.toInt (tmpTree.take (k + 1)))))
        have htake : tmpTree.take (k + 1) = tmpTree.take k ++ [b] :=
          List.take_succ_eq_append_getElem (by rw [htmpTreeLen]; exact hk)
        have hval :
            (BitVec.ofNat 64 (Spec.toInt (tmpTree.take k)) <<< ((8#64).toNat % 64)) |||
              (b.zeroExtend 32).zeroExtend 64 =
            BitVec.ofNat 64 (Spec.toInt (tmpTree.take (k + 1))) := by
          rw [bv64_shl8_or_byte, htake, toInt_append_singleton]
        refine ⟨ls1, m, ?_, by simp [ls1, hlsSz],
          by simp only [ls1]; rw [getElem?_set!_ne (by decide)]; exact hlk, ?_⟩
        · apply step_localGet l16; apply step_u64; apply step_i64Shl
          apply step_u32; apply step_localGet l7; apply step_i32Add
          apply step_localGet hlk; apply step_i32Add; rw [hsum]
          apply step_i32Load8U0 haddr32 hbyte; apply step_i64ExtendI32U; apply step_i64Or
          rw [hval]; apply step_localSet (idx := 16) (locs := ls) (by omega)
          exact steps_nil slhDsaModule { stack := [], locals := ls1, mem := m }
        · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact l3
          · simp only [ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact l7
          · simp only [ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact l8
          · simp only [ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact l9
          · simp only [ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)]
          · intro idx hlt h10 h16'
            simp only [ls1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]
            exact loth idx hlt h10 h16')
      hsz hInv0
  rcases hEnd with ⟨rfl, e3, e7, e8, e9, e16, eoth⟩
  have htakeAll : tmpTree.take p.treeBytes = tmpTree := List.take_of_length_le (by omega)
  rw [htakeAll] at e16
  exact ⟨ls', hLoop, hls'Sz, e3, e7, e8, e9, e16, eoth⟩

private theorem steps_parseLeafLoop
    {pid : Nat} (hpid : pid < 12)
    {mem : Mem} {digest : Spec.Bytes}
    (hconst : SlhConstantsOK mem)
    (hdig : readBytes mem ADDR_SLH_DIGEST (paramOfId pid).m = digest)
    {locs : Array Val} (hsz : locs.size = 17)
    (h3 : locs[3]? = some (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE))))
    (h7 : locs[7]? = some (.i32 (BitVec.ofNat 32 (paramOfId pid).mdBytes)))
    (h8 : locs[8]? = some (.i32 (BitVec.ofNat 32 (paramOfId pid).treeBytes)))
    (h9 : locs[9]? = some (.i32 (BitVec.ofNat 32 (paramOfId pid).leafBytes)))
    (h11 : locs[11]? = some (.i32 0#32)) :
    let p := paramOfId pid
    let tmpLeaf := (digest.drop (p.mdBytes + p.treeBytes)).take p.leafBytes
    ∃ locs',
      Steps slhDsaModule { stack := [], locals := locs, mem := mem }
        (wasmFor 10 [.localGet 9] [
          .localGet 11, u32 8, .i32Shl,
          u32 ADDR_SLH_DIGEST, .localGet 7, .i32Add, .localGet 8, .i32Add, .localGet 10, .i32Add,
          .i32Load8U 0, .i32Or, .localSet 11
        ])
        .normal { stack := [], locals := locs', mem := mem }
        (wasmForTrace p.leafBytes (fun k => [.load (ADDR_SLH_DIGEST + p.mdBytes + p.treeBytes + k) 1])) ∧
      locs'.size = 17 ∧
      locs'[3]? = some (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE))) ∧
      locs'[11]? = some (.i32 (BitVec.ofNat 32 (Spec.toInt tmpLeaf))) ∧
      (∀ idx, idx < 17 → idx ≠ 10 → idx ≠ 11 → locs'[idx]? = locs[idx]?) := by
  let p := paramOfId pid
  have hp_eq : paramOfId pid = p := rfl
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hprops := paramOfId_core_props hpid
  simp only [hp_eq] at hprops hdig h7 h8 h9
  rcases hprops with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmHi, hmEq, _, _, _, hleafBHi, _, _, _, _, _⟩
  have hioSz : IO_END ≤ mem.size := hconst.2.1
  have hdigSz : ADDR_SLH_DIGEST + p.m ≤ mem.size := by
    simp only [ADDR_SLH_DIGEST, IO_END] at hioSz ⊢; omega
  let tmpLeaf := (digest.drop (p.mdBytes + p.treeBytes)).take p.leafBytes
  have htmpLeaf : readBytes mem (ADDR_SLH_DIGEST + p.mdBytes + p.treeBytes) p.leafBytes = tmpLeaf := by
    have := readBytes_sub (off := p.mdBytes + p.treeBytes) (len := p.leafBytes) hdig (by omega)
    simpa [Nat.add_assoc] using this
  have htmpLeafLen : tmpLeaf.length = p.leafBytes := by rw [← htmpLeaf, readBytes_len]
  let Inv (k : Nat) (ls : Array Val) (m : Mem) : Prop :=
    m = mem ∧
    ls[3]? = some (.i32 (BitVec.ofNat 32 base)) ∧
    ls[7]? = some (.i32 (BitVec.ofNat 32 p.mdBytes)) ∧
    ls[8]? = some (.i32 (BitVec.ofNat 32 p.treeBytes)) ∧
    ls[9]? = some (.i32 (BitVec.ofNat 32 p.leafBytes)) ∧
    ls[11]? = some (.i32 (BitVec.ofNat 32 (Spec.toInt (tmpLeaf.take k)))) ∧
    (∀ idx, idx < 17 → idx ≠ 10 → idx ≠ 11 → ls[idx]? = locs[idx]?)
  have hInv0 : Inv 0 (locs.set! 10 (.i32 0#32)) mem := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [getElem?_set!_ne (by decide)]; exact h3
    · rw [getElem?_set!_ne (by decide)]; exact h7
    · rw [getElem?_set!_ne (by decide)]; exact h8
    · rw [getElem?_set!_ne (by decide)]; exact h9
    · rw [getElem?_set!_ne (by decide)]; simpa [Spec.toInt] using h11
    · intro idx _ h10 _; rw [getElem?_set!_ne (by omega)]
  obtain ⟨ls', m', hLoop, hls'Sz, _, hEnd⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 10) (n := p.leafBytes) (nLocals := 17)
      (stk := []) (by omega) (by decide)
      (fun k => [.load (ADDR_SLH_DIGEST + p.mdBytes + p.treeBytes + k) 1]) Inv
      (fun _ _ ls m hinv _ => step_localGet hinv.2.2.2.2.1 (steps_nil _ _))
      (fun k hk ls m hinv hlsSz hlk => by
        rcases hinv with ⟨hm, l3, l7, l8, l9, l11, loth⟩
        subst hm
        have haddr32 : ADDR_SLH_DIGEST + p.mdBytes + p.treeBytes + k < 2 ^ 32 := by
          simp only [ADDR_SLH_DIGEST]; omega
        have hsum :
            BitVec.ofNat 32 ADDR_SLH_DIGEST + BitVec.ofNat 32 p.mdBytes +
              BitVec.ofNat 32 p.treeBytes + BitVec.ofNat 32 k =
            BitVec.ofNat 32 (ADDR_SLH_DIGEST + p.mdBytes + p.treeBytes + k) := by
          rw [bv32_add, bv32_add, bv32_add]
        have hbyte : memLoad8 m (ADDR_SLH_DIGEST + p.mdBytes + p.treeBytes + k) =
            .ok (tmpLeaf[k]'(by rw [htmpLeafLen]; exact hk)) := by
          have := memLoad8_of_readBytes
            (by omega : ADDR_SLH_DIGEST + p.mdBytes + p.treeBytes + p.leafBytes ≤ m.size)
            htmpLeaf hk
          simpa [Nat.add_assoc] using this
        let b := tmpLeaf[k]'(by rw [htmpLeafLen]; exact hk)
        let ls1 := ls.set! 11 (.i32 (BitVec.ofNat 32 (Spec.toInt (tmpLeaf.take (k + 1)))))
        have htake : tmpLeaf.take (k + 1) = tmpLeaf.take k ++ [b] :=
          List.take_succ_eq_append_getElem (by rw [htmpLeafLen]; exact hk)
        have hval :
            (BitVec.ofNat 32 (Spec.toInt (tmpLeaf.take k)) <<< ((8#32).toNat % 32)) ||| b.zeroExtend 32 =
            BitVec.ofNat 32 (Spec.toInt (tmpLeaf.take (k + 1))) := by
          rw [bv32_shl8_or_byte, htake, toInt_append_singleton]
        refine ⟨ls1, m, ?_, by simp [ls1, hlsSz],
          by simp only [ls1]; rw [getElem?_set!_ne (by decide)]; exact hlk, ?_⟩
        · apply step_localGet l11; apply step_u32; apply step_i32Shl
          apply step_u32; apply step_localGet l7; apply step_i32Add
          apply step_localGet l8; apply step_i32Add
          apply step_localGet hlk; apply step_i32Add; rw [hsum]
          apply step_i32Load8U0 haddr32 hbyte; apply step_i32Or
          rw [hval]; apply step_localSet (idx := 11) (locs := ls) (by omega)
          exact steps_nil slhDsaModule { stack := [], locals := ls1, mem := m }
        · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact l3
          · simp only [ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact l7
          · simp only [ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact l8
          · simp only [ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact l9
          · simp only [ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)]
          · intro idx hlt h10 h11'
            simp only [ls1]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]
            exact loth idx hlt h10 h11')
      hsz hInv0
  rcases hEnd with ⟨rfl, e3, _, _, _, e11, eoth⟩
  have htakeAll : tmpLeaf.take p.leafBytes = tmpLeaf := List.take_of_length_le (by omega)
  rw [htakeAll] at e11
  exact ⟨ls', hLoop, hls'Sz, e3, e11, eoth⟩

private theorem steps_parseDigestIndices
    {pid : Nat} (hpid : pid < 12)
    {mem : Mem} {digest : Spec.Bytes}
    (hconst : SlhConstantsOK mem)
    (hdig : readBytes mem ADDR_SLH_DIGEST (paramOfId pid).m = digest)
    {locs : Array Val} (hsz : locs.size = 17)
    (hl3 : locs[3]? = some (.i32 (BitVec.ofNat 32 (ADDR_PARAMS + pid * PARAM_STRIDE)))) :
    let p := paramOfId pid
    ∃ locs',
      Steps slhDsaModule { stack := [], locals := locs, mem := mem }
        (parseDigestIndices 3 7 8 9 10 11 16)
        .normal { stack := [], locals := locs', mem := mem }
        (parseDigestIndicesTrace pid) ∧
      locs'.size = 17 ∧
      locs'[16]? = some (.i64 (BitVec.ofNat 64 (Spec.digestTree p digest))) ∧
      locs'[11]? = some (.i32 (BitVec.ofNat 32 (Spec.digestLeaf p digest))) ∧
      (∀ idx, idx < 17 → idx ≠ 7 → idx ≠ 8 → idx ≠ 9 → idx ≠ 10 → idx ≠ 11 → idx ≠ 16 →
        locs'[idx]? = locs[idx]?) := by
  let p := paramOfId pid
  have hp_eq : paramOfId pid = p := rfl
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hprops := paramOfId_core_props hpid
  simp only [hp_eq] at hprops
  rcases hprops with ⟨_, _, _, _, _, _, _, hhDiv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hrow := hconst.2.2 pid hpid
  have hbase32 : base < 2 ^ 32 := by simp only [base, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hmdLoad : memLoad32LE mem (base + P_OFF_MD_BYTES) = .ok (BitVec.ofNat 32 p.mdBytes) :=
    hrow.2.2.2.2.2.2.2.2.2.2.1
  have htreeBLoad : memLoad32LE mem (base + P_OFF_TREE_BYTES) = .ok (BitVec.ofNat 32 p.treeBytes) :=
    hrow.2.2.2.2.2.2.2.2.2.2.2.1
  have hleafBLoad : memLoad32LE mem (base + P_OFF_LEAF_BYTES) = .ok (BitVec.ofNat 32 p.leafBytes) :=
    hrow.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htreeMaskLoad : memLoad64LE mem (base + P_OFF_TREE_MASK) =
      .ok (BitVec.ofNat 64 (2 ^ (p.h - p.hp) - 1)) :=
    hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hleafMaskLoad : memLoad32LE mem (base + P_OFF_LEAF_MASK) =
      .ok (BitVec.ofNat 32 (2 ^ p.hp - 1)) :=
    hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let l1 := locs.set! 7 (.i32 (BitVec.ofNat 32 p.mdBytes))
  have hl1Sz : l1.size = 17 := by simp [l1, hsz]
  let l2 := l1.set! 8 (.i32 (BitVec.ofNat 32 p.treeBytes))
  have hl2Sz : l2.size = 17 := by simp [l2, hl1Sz]
  let l3 := l2.set! 9 (.i32 (BitVec.ofNat 32 p.leafBytes))
  have hl3Sz : l3.size = 17 := by simp [l3, hl2Sz]
  let l4 := l3.set! 16 (.i64 0#64)
  have hl4Sz : l4.size = 17 := by simp [l4, hl3Sz]
  have hpre : Steps slhDsaModule { stack := [], locals := locs, mem := mem }
      (loadParam32 3 P_OFF_MD_BYTES ++ [.localSet 7] ++
       loadParam32 3 P_OFF_TREE_BYTES ++ [.localSet 8] ++
       loadParam32 3 P_OFF_LEAF_BYTES ++ [.localSet 9] ++
       [u64 0, .localSet 16])
      .normal { stack := [], locals := l4, mem := mem }
      [.load (base + P_OFF_MD_BYTES) 4, .load (base + P_OFF_TREE_BYTES) 4,
       .load (base + P_OFF_LEAF_BYTES) 4] := by
    simp only [loadParam32, List.cons_append, List.nil_append]
    apply step_localGet hl3
    apply step_i32Load_off hbase32 hmdLoad
    apply step_localSet (by omega)
    have hl3_1 : l1[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l1]; rw [getElem?_set!_ne (by decide)]; exact hl3
    apply step_localGet hl3_1
    apply step_i32Load_off hbase32 htreeBLoad
    apply step_localSet (by omega)
    have hl3_2 : l2[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l2]; rw [getElem?_set!_ne (by decide)]; exact hl3_1
    apply step_localGet hl3_2
    apply step_i32Load_off hbase32 hleafBLoad
    apply step_localSet (by omega)
    apply step_u64
    apply step_localSet (by simp [hl2Sz])
    exact steps_nil slhDsaModule { stack := [], locals := l4, mem := mem }
  have h3_4 : l4[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
    simp only [l4, l3, l2, l1]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl3
  have h7_4 : l4[7]? = some (.i32 (BitVec.ofNat 32 p.mdBytes)) := by
    simp only [l4, l3, l2, l1]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)]
  have h8_4 : l4[8]? = some (.i32 (BitVec.ofNat 32 p.treeBytes)) := by
    simp only [l4, l3, l2]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_eq (by omega)]
  have h9_4 : l4[9]? = some (.i32 (BitVec.ofNat 32 p.leafBytes)) := by
    simp only [l4, l3]
    rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)]
  have h16_4 : l4[16]? = some (.i64 0#64) := by
    simp only [l4]; rw [getElem?_set!_eq (by omega)]
  obtain ⟨l5, hLoop1, hl5Sz, h3_5, h7_5, h8_5, h9_5, h16_5, hoth_5⟩ :=
    steps_parseTreeLoop hpid hconst hdig hl4Sz h3_4 h7_4 h8_4 h9_4 h16_4
  let tmpTree := (digest.drop p.mdBytes).take p.treeBytes
  have htreeMaskVal :
      BitVec.ofNat 64 (Spec.toInt tmpTree) &&& BitVec.ofNat 64 (2 ^ (p.h - p.hp) - 1) =
        BitVec.ofNat 64 (Spec.digestTree p digest) := by
    rw [bv_and_two_pow_sub_one 64 _ (p.h - p.hp)]
    simp only [Spec.digestTree, hhDiv, tmpTree]
  let l6 := l5.set! 16 (.i64 (BitVec.ofNat 64 (Spec.digestTree p digest)))
  have hl6Sz : l6.size = 17 := by simp [l6, hl5Sz]
  let l7 := l6.set! 11 (.i32 0#32)
  have hl7Sz : l7.size = 17 := by simp [l7, hl6Sz]
  have hmid : Steps slhDsaModule { stack := [], locals := l5, mem := mem }
      ([.localGet 16] ++ loadParam64 3 P_OFF_TREE_MASK ++ [.i64And, .localSet 16, u32 0, .localSet 11])
      .normal { stack := [], locals := l7, mem := mem }
      [.load (base + P_OFF_TREE_MASK) 8] := by
    simp only [loadParam64, List.cons_append, List.nil_append]
    apply step_localGet h16_5
    apply step_localGet h3_5
    apply step_i64Load_off hbase32 htreeMaskLoad
    apply step_i64And
    rw [htreeMaskVal]
    apply step_localSet (by omega)
    apply step_u32
    apply step_localSet (by simp [hl5Sz])
    exact steps_nil slhDsaModule { stack := [], locals := l7, mem := mem }
  have h3_7 : l7[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
    simp only [l7, l6]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact h3_5
  have h7_7 : l7[7]? = some (.i32 (BitVec.ofNat 32 p.mdBytes)) := by
    simp only [l7, l6]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact h7_5
  have h8_7 : l7[8]? = some (.i32 (BitVec.ofNat 32 p.treeBytes)) := by
    simp only [l7, l6]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact h8_5
  have h9_7 : l7[9]? = some (.i32 (BitVec.ofNat 32 p.leafBytes)) := by
    simp only [l7, l6]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact h9_5
  have h11_7 : l7[11]? = some (.i32 0#32) := by
    simp only [l7]; rw [getElem?_set!_eq (by omega)]
  have h16_7 : l7[16]? = some (.i64 (BitVec.ofNat 64 (Spec.digestTree p digest))) := by
    simp only [l7, l6]; rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)]
  obtain ⟨l8, hLoop2, hl8Sz, h3_8, h11_8, hoth_8⟩ :=
    steps_parseLeafLoop hpid hconst hdig hl7Sz h3_7 h7_7 h8_7 h9_7 h11_7
  let tmpLeaf := (digest.drop (p.mdBytes + p.treeBytes)).take p.leafBytes
  have hleafMaskVal :
      BitVec.ofNat 32 (Spec.toInt tmpLeaf) &&& BitVec.ofNat 32 (2 ^ p.hp - 1) =
        BitVec.ofNat 32 (Spec.digestLeaf p digest) := by
    rw [bv_and_two_pow_sub_one 32 _ p.hp]
    simp only [Spec.digestLeaf, hhDiv, tmpLeaf]
  let l9 := l8.set! 11 (.i32 (BitVec.ofNat 32 (Spec.digestLeaf p digest)))
  have hpost : Steps slhDsaModule { stack := [], locals := l8, mem := mem }
      ([.localGet 11] ++ loadParam32 3 P_OFF_LEAF_MASK ++ [.i32And, .localSet 11])
      .normal { stack := [], locals := l9, mem := mem }
      [.load (base + P_OFF_LEAF_MASK) 4] := by
    simp only [loadParam32, List.cons_append, List.nil_append]
    apply step_localGet h11_8
    apply step_localGet h3_8
    apply step_i32Load_off hbase32 hleafMaskLoad
    apply step_i32And
    rw [hleafMaskVal]
    apply step_localSet (by omega)
    exact steps_nil slhDsaModule { stack := [], locals := l9, mem := mem }
  have htotal : Steps slhDsaModule { stack := [], locals := locs, mem := mem }
      (parseDigestIndices 3 7 8 9 10 11 16)
      .normal { stack := [], locals := l9, mem := mem }
      (parseDigestIndicesTrace pid) := by
    unfold parseDigestIndices parseDigestIndicesTrace
    have h12 := steps_append hpre hLoop1
    have h123 := steps_append h12 hmid
    have h1234 := steps_append h123 hLoop2
    have h12345 := steps_append h1234 hpost
    simpa [p, base, List.append_assoc] using h12345
  refine ⟨l9, htotal, by simp [l9, hl8Sz], ?_, ?_, ?_⟩
  · simp only [l9]; rw [getElem?_set!_ne (by decide)]
    rw [hoth_8 16 (by decide) (by decide) (by decide)]; exact h16_7
  · simp only [l9]; rw [getElem?_set!_eq (by omega)]
  · intro idx hlt h7' h8' h9' h10' h11' h16'
    simp only [l9]; rw [getElem?_set!_ne (by omega)]
    rw [hoth_8 idx hlt h10' h11']
    simp only [l7, l6]; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]
    rw [hoth_5 idx hlt h10' h16']
    simp only [l4, l3, l2, l1]
    rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega),
        getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]

/-! ## 4. `FN_SLH_KEYGEN_INTERNAL` (`"slh_keygen_internal"`) -/

def keygenTrace (pid : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  [.load (base + P_OFF_N) 4, .load (base + P_OFF_D) 4, .load (base + P_OFF_HP) 4] ++
  Wasm.ProofSlhXmss.xmssNodeTrace slhHashContract pid IO_CHUNK (IO_CHUNK + 2 * p.n) p.hp ADDR_HT_ROOT ++
  [.copy IO_SK IO_CHUNK p.n,
   .copy (IO_SK + p.n) (IO_CHUNK + p.n) p.n,
   .copy (IO_SK + 2 * p.n) (IO_CHUNK + 2 * p.n) p.n,
   .copy (IO_SK + 3 * p.n) ADDR_HT_ROOT p.n,
   .copy IO_PK (IO_CHUNK + 2 * p.n) p.n,
   .copy (IO_PK + p.n) ADDR_HT_ROOT p.n,
   .fill FULL_SCRATCH_BASE FULL_SCRATCH_LEN]

theorem fnSlhKeygenInternal_verified
    (pid : Nat) (hpid : pid < 12) (mem : Mem) (skSeed skPrf pkSeed : Spec.Bytes) :
    let p := paramOfId pid
    SlhConstantsOK mem →
    mem.size = 4 * 65536 →
    skSeed.length = p.n → skPrf.length = p.n → pkSeed.length = p.n →
    readBytes mem IO_CHUNK p.n = skSeed →
    readBytes mem (IO_CHUNK + p.n) p.n = skPrf →
    readBytes mem (IO_CHUNK + 2 * p.n) p.n = pkSeed →
    ∃ mem',
      RunsExport slhDsaModule "slh_keygen_internal"
        ([pid, IO_CHUNK, IO_CHUNK + p.n, IO_CHUNK + 2 * p.n, IO_SK, IO_PK].map
          (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (keygenTrace pid) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      ScratchZeroFull mem' ∧
      readBytes mem' IO_SK (4 * p.n) = (Spec.slhKeygenInternal p skSeed skPrf pkSeed).1 ∧
      readBytes mem' IO_PK (2 * p.n) = (Spec.slhKeygenInternal p skSeed skPrf pkSeed).2 := by
  intro p hconst hmsz hskSeedLen hskPrfLen hpkSeedLen hskSeedBytes hskPrfBytes hpkSeedBytes
  have hp_eq : paramOfId pid = p := rfl
  have hprops := paramOfId_core_props hpid
  simp only [hp_eq] at hprops
  rcases hprops with ⟨hnLo, hnHi, hdLo, hdHi, hhpLo, hhpHi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2hp⟩
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hbase32 : base < 2 ^ 32 := by simp only [base, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hrow := hconst.2.2 pid hpid
  have hNLoad : memLoad32LE mem (base + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) := hrow.2.1
  have hDLoad : memLoad32LE mem (base + P_OFF_D) = .ok (BitVec.ofNat 32 p.d) := hrow.2.2.2.1
  have hHpLoad : memLoad32LE mem (base + P_OFF_HP) = .ok (BitVec.ofNat 32 p.hp) := hrow.2.2.2.2.1
  let args : List Val :=
    ([pid, IO_CHUNK, IO_CHUNK + p.n, IO_CHUNK + 2 * p.n, IO_SK, IO_PK].map
      (fun n => .i32 (BitVec.ofNat 32 n)))
  let locs0 : Array Val := (args ++ fnSlhKeygenInternal.locals.map defaultVal).toArray
  have hsz0 : locs0.size = 10 := by simp [locs0, args, fnSlhKeygenInternal]
  have hl0 : locs0[0]? = some (.i32 (BitVec.ofNat 32 pid)) := by simp [locs0, args]
  have hstepBase := steps_setParamBase (mod := slhDsaModule) (paramIdLoc := 0) (pBaseLoc := 6)
    (pid := pid) (stk := []) (locs := locs0) (mem := mem) hl0 (by omega)
  let locs1 := locs0.set! 6 (.i32 (BitVec.ofNat 32 base))
  let locs2 := locs1.set! 7 (.i32 (BitVec.ofNat 32 p.n))
  let locs3 := locs2.set! 8 (.i32 (BitVec.ofNat 32 p.d))
  let locs4 := locs3.set! 9 (.i32 (BitVec.ofNat 32 p.hp))
  have hpreLoad : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
      (loadParam32 6 P_OFF_N ++ [.localSet 7] ++
       loadParam32 6 P_OFF_D ++ [.localSet 8] ++
       loadParam32 6 P_OFF_HP ++ [.localSet 9])
      .normal { stack := [], locals := locs4, mem := mem }
      [.load (base + P_OFF_N) 4, .load (base + P_OFF_D) 4, .load (base + P_OFF_HP) 4] := by
    simp only [loadParam32, List.cons_append, List.nil_append]
    have hl6_1 : locs1[6]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [locs1]; rw [getElem?_set!_eq (by omega)]
    apply step_localGet hl6_1
    apply step_i32Load_off hbase32 hNLoad
    apply step_localSet (by simp [locs1, hsz0])
    have hl6_2 : locs2[6]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [locs2]; rw [getElem?_set!_ne (by decide)]; exact hl6_1
    apply step_localGet hl6_2
    apply step_i32Load_off hbase32 hDLoad
    apply step_localSet (by simp [locs2, locs1, hsz0])
    have hl6_3 : locs3[6]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [locs3]; rw [getElem?_set!_ne (by decide)]; exact hl6_2
    apply step_localGet hl6_3
    apply step_i32Load_off hbase32 hHpLoad
    apply step_localSet (by simp [locs3, locs2, locs1, hsz0])
    exact steps_nil slhDsaModule { stack := [], locals := locs4, mem := mem }
  have hpre : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      (setParamBase 0 6 ++
       loadParam32 6 P_OFF_N ++ [.localSet 7] ++
       loadParam32 6 P_OFF_D ++ [.localSet 8] ++
       loadParam32 6 P_OFF_HP ++ [.localSet 9])
      .normal { stack := [], locals := locs4, mem := mem }
      [.load (base + P_OFF_N) 4, .load (base + P_OFF_D) 4, .load (base + P_OFF_HP) 4] := by
    simpa [List.append_assoc] using steps_append0 hstepBase hpreLoad
  -- Call FN_XMSS_NODE to compute pkRoot at ADDR_HT_ROOT
  obtain ⟨m1, hxmssCall, hconst1, hfr1, hpkRootBytes⟩ :=
    Wasm.ProofSlhXmss.fnXmssNode_verified slhHashContract
      pid IO_CHUNK (IO_CHUNK + 2 * p.n) (p.d - 1) 0#64 0 p.hp ADDR_HT_ROOT
      mem skSeed pkSeed hpid hconst (by omega) (by omega) (by omega)
      (by simp [Wasm.ProofSlhWots.WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, IO_CHUNK])
      (Or.inr (by simp [ADDR_NODE_STACK, IO_CHUNK]; omega))
      (by simp [hp_eq, IO_CHUNK]; omega) (by simp [hp_eq, IO_CHUNK]; omega)
      (by simp [Wasm.ProofSlhWots.WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, IO_CHUNK]; omega)
      (Or.inr (by simp [ADDR_NODE_STACK, IO_CHUNK]; omega))
      (by simp [hp_eq, IO_CHUNK]; omega) (by simp [hp_eq, IO_CHUNK]; omega)
      (by simp [Wasm.ProofSlhWots.WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HT_ROOT])
      (by simp [hp_eq, ADDR_HT_ROOT]; omega) (by simp [hp_eq, ADDR_HT_ROOT]; omega)
      hskSeedLen hskSeedBytes hpkSeedLen hpkSeedBytes
  have hm1Sz : m1.size = 4 * 65536 := by rw [← hfr1.size_eq, hmsz]
  let pkRoot := Spec.xmssNode p skSeed 0 p.hp pkSeed (Wasm.ProofSlhXmss.layerTreeAdrs (p.d - 1) 0)
  have hpkRoot1 : readBytes m1 ADDR_HT_ROOT p.n = pkRoot := by
    simpa [hp_eq, pkRoot] using hpkRootBytes
  have hpkRootEq : pkRoot = Spec.xmssNode p skSeed 0 p.hp pkSeed { Spec.Adrs.zero with layer := p.d - 1 } := rfl
  have hskSeed1 : readBytes m1 IO_CHUNK p.n = skSeed := by
    rw [readBytes_frame3 hfr1
      (Or.inr (by simp [Wasm.ProofSlhWots.WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, IO_CHUNK]))
      (Or.inr (by simp [ADDR_NODE_STACK, IO_CHUNK]; omega))
      (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, IO_CHUNK]; omega)), hskSeedBytes]
  have hskPrf1 : readBytes m1 (IO_CHUNK + p.n) p.n = skPrf := by
    rw [readBytes_frame3 hfr1
      (Or.inr (by simp [Wasm.ProofSlhWots.WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, IO_CHUNK]; omega))
      (Or.inr (by simp [ADDR_NODE_STACK, IO_CHUNK]; omega))
      (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, IO_CHUNK])), hskPrfBytes]
  have hpkSeed1 : readBytes m1 (IO_CHUNK + 2 * p.n) p.n = pkSeed := by
    rw [readBytes_frame3 hfr1
      (Or.inr (by simp [Wasm.ProofSlhWots.WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, IO_CHUNK]; omega))
      (Or.inr (by simp [ADDR_NODE_STACK, IO_CHUNK]; omega))
      (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, IO_CHUNK]; omega)), hpkSeedBytes]
  -- Six memory copies: sk = skSeed || skPrf || pkSeed || pkRoot, pk = pkSeed || pkRoot
  obtain ⟨m2, hc2, hsz2, hfr2, hrb2⟩ := memCopy_ok (m := m1) (dst := IO_SK) (src := IO_CHUNK) (len := p.n)
    (by simp [IO_CHUNK]; omega) (by simp [IO_SK]; omega)
  obtain ⟨m3, hc3, hsz3, hfr3, hrb3⟩ := memCopy_ok (m := m2) (dst := IO_SK + p.n) (src := IO_CHUNK + p.n) (len := p.n)
    (by simp [IO_CHUNK]; omega) (by simp [IO_SK]; omega)
  obtain ⟨m4, hc4, hsz4, hfr4, hrb4⟩ := memCopy_ok (m := m3) (dst := IO_SK + 2 * p.n) (src := IO_CHUNK + 2 * p.n) (len := p.n)
    (by simp [IO_CHUNK]; omega) (by simp [IO_SK]; omega)
  obtain ⟨m5, hc5, hsz5, hfr5, hrb5⟩ := memCopy_ok (m := m4) (dst := IO_SK + 3 * p.n) (src := ADDR_HT_ROOT) (len := p.n)
    (by simp [ADDR_HT_ROOT]; omega) (by simp [IO_SK]; omega)
  obtain ⟨m6, hc6, hsz6, hfr6, hrb6⟩ := memCopy_ok (m := m5) (dst := IO_PK) (src := IO_CHUNK + 2 * p.n) (len := p.n)
    (by simp [IO_CHUNK]; omega) (by simp [IO_PK]; omega)
  obtain ⟨m7, hc7, hsz7, hfr7, hrb7⟩ := memCopy_ok (m := m6) (dst := IO_PK + p.n) (src := ADDR_HT_ROOT) (len := p.n)
    (by simp [ADDR_HT_ROOT]; omega) (by simp [IO_PK]; omega)
  have hconst7 : SlhConstantsOK m7 :=
    (((((hconst1.preserve hfr2 (by simp [FULL_SCRATCH_BASE, IO_SK])).preserve
        hfr3 (by simp [FULL_SCRATCH_BASE, IO_SK]; omega)).preserve
        hfr4 (by simp [FULL_SCRATCH_BASE, IO_SK]; omega)).preserve
        hfr5 (by simp [FULL_SCRATCH_BASE, IO_SK]; omega)).preserve
        hfr6 (by simp [FULL_SCRATCH_BASE, IO_PK])).preserve
        hfr7 (by simp [FULL_SCRATCH_BASE, IO_PK]; omega)
  have hsk0_7 : readBytes m7 IO_SK p.n = skSeed := by
    rw [readBytes_frame hfr7 (Or.inl (by simp [IO_SK, IO_PK])),
        readBytes_frame hfr6 (Or.inl (by simp [IO_SK, IO_PK]; omega)),
        readBytes_frame hfr5 (Or.inl (by omega)),
        readBytes_frame hfr4 (Or.inl (by omega)),
        readBytes_frame hfr3 (Or.inl (by omega)), hrb2, hskSeed1]
  have hsk1_7 : readBytes m7 (IO_SK + p.n) p.n = skPrf := by
    rw [readBytes_frame hfr7 (Or.inl (by simp [IO_SK, IO_PK]; omega)),
        readBytes_frame hfr6 (Or.inl (by simp [IO_SK, IO_PK]; omega)),
        readBytes_frame hfr5 (Or.inl (by omega)),
        readBytes_frame hfr4 (Or.inl (by omega)), hrb3,
        readBytes_frame hfr2 (Or.inl (by simp [IO_CHUNK, IO_SK]; omega)), hskPrf1]
  have hsk2_7 : readBytes m7 (IO_SK + 2 * p.n) p.n = pkSeed := by
    rw [readBytes_frame hfr7 (Or.inl (by simp [IO_SK, IO_PK]; omega)),
        readBytes_frame hfr6 (Or.inl (by simp [IO_SK, IO_PK]; omega)),
        readBytes_frame hfr5 (Or.inl (by omega)), hrb4,
        readBytes_frame hfr3 (Or.inl (by simp [IO_CHUNK, IO_SK]; omega)),
        readBytes_frame hfr2 (Or.inl (by simp [IO_CHUNK, IO_SK]; omega)), hpkSeed1]
  have hsk3_7 : readBytes m7 (IO_SK + 3 * p.n) p.n = pkRoot := by
    rw [readBytes_frame hfr7 (Or.inl (by simp [IO_SK, IO_PK]; omega)),
        readBytes_frame hfr6 (Or.inl (by simp [IO_SK, IO_PK]; omega)), hrb5,
        readBytes_frame hfr4 (Or.inl (by simp [ADDR_HT_ROOT, IO_SK]; omega)),
        readBytes_frame hfr3 (Or.inl (by simp [ADDR_HT_ROOT, IO_SK])),
        readBytes_frame hfr2 (Or.inl (by simp [ADDR_HT_ROOT, IO_SK]; omega)), hpkRoot1]
  have hpk0_7 : readBytes m7 IO_PK p.n = pkSeed := by
    rw [readBytes_frame hfr7 (Or.inl (by omega)), hrb6,
        readBytes_frame hfr5 (Or.inl (by simp [IO_CHUNK, IO_SK]; omega)),
        readBytes_frame hfr4 (Or.inl (by simp [IO_CHUNK, IO_SK]; omega)),
        readBytes_frame hfr3 (Or.inl (by simp [IO_CHUNK, IO_SK]; omega)),
        readBytes_frame hfr2 (Or.inl (by simp [IO_CHUNK, IO_SK]; omega)), hpkSeed1]
  have hpk1_7 : readBytes m7 (IO_PK + p.n) p.n = pkRoot := by
    rw [hrb7,
        readBytes_frame hfr6 (Or.inl (by simp [ADDR_HT_ROOT, IO_PK]; omega)),
        readBytes_frame hfr5 (Or.inl (by simp [ADDR_HT_ROOT, IO_SK]; omega)),
        readBytes_frame hfr4 (Or.inl (by simp [ADDR_HT_ROOT, IO_SK]; omega)),
        readBytes_frame hfr3 (Or.inl (by simp [ADDR_HT_ROOT, IO_SK])),
        readBytes_frame hfr2 (Or.inl (by simp [ADDR_HT_ROOT, IO_SK]; omega)), hpkRoot1]
  -- Zero scratch
  obtain ⟨m8, hzero, hsz8, hfr8, hscratch8⟩ :=
    steps_zeroScratchFull (mod := slhDsaModule) (stk := []) (locs := locs4) (mem := m7)
      (by simp [IO_BASE]; omega)
  have hconst8 : SlhConstantsOK m8 := hconst7.preserve hfr8 (Nat.le_refl _)
  have hm8Sz : m8.size = 4 * 65536 := by omega
  -- Assemble body steps
  have hl4_0 : locs4[0]? = some (.i32 (BitVec.ofNat 32 pid)) := by simp [locs4, locs3, locs2, locs1, locs0, args]
  have hl4_1 : locs4[1]? = some (.i32 (BitVec.ofNat 32 IO_CHUNK)) := by simp [locs4, locs3, locs2, locs1, locs0, args]
  have hl4_2 : locs4[2]? = some (.i32 (BitVec.ofNat 32 (IO_CHUNK + p.n))) := by simp [locs4, locs3, locs2, locs1, locs0, args]
  have hl4_3 : locs4[3]? = some (.i32 (BitVec.ofNat 32 (IO_CHUNK + 2 * p.n))) := by simp [locs4, locs3, locs2, locs1, locs0, args]
  have hl4_4 : locs4[4]? = some (.i32 (BitVec.ofNat 32 IO_SK)) := by simp [locs4, locs3, locs2, locs1, locs0, args]
  have hl4_5 : locs4[5]? = some (.i32 (BitVec.ofNat 32 IO_PK)) := by simp [locs4, locs3, locs2, locs1, locs0, args]
  have hl4_7 : locs4[7]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
    simp only [locs4, locs3, locs2]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [locs1, hsz0])]
  have hl4_8 : locs4[8]? = some (.i32 (BitVec.ofNat 32 p.d)) := by
    simp only [locs4, locs3]
    rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [locs2, locs1, hsz0])]
  have hl4_9 : locs4[9]? = some (.i32 (BitVec.ofNat 32 p.hp)) := by
    simp only [locs4]; rw [getElem?_set!_eq (by simp [locs3, locs2, locs1, hsz0])]
  have hdSub : BitVec.ofNat 32 p.d - BitVec.ofNat 32 1 = BitVec.ofNat 32 (p.d - 1) :=
    bv32_sub (by omega) (by omega)
  have haSk1 : BitVec.ofNat 32 IO_SK + BitVec.ofNat 32 p.n = BitVec.ofNat 32 (IO_SK + p.n) := bv32_add _ _
  have haSk2 : BitVec.ofNat 32 IO_SK + BitVec.ofNat 32 p.n * BitVec.ofNat 32 2 = BitVec.ofNat 32 (IO_SK + 2 * p.n) := by
    rw [bv32_mul, bv32_add, Nat.mul_comm p.n 2]
  have haSk3 : BitVec.ofNat 32 IO_SK + BitVec.ofNat 32 p.n * BitVec.ofNat 32 3 = BitVec.ofNat 32 (IO_SK + 3 * p.n) := by
    rw [bv32_mul, bv32_add, Nat.mul_comm p.n 3]
  have haPk1 : BitVec.ofNat 32 IO_PK + BitVec.ofNat 32 p.n = BitVec.ofNat 32 (IO_PK + p.n) := bv32_add _ _
  have hmid : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
      [.localGet 0, .localGet 1, .localGet 3,
       .localGet 8, u32 1, .i32Sub, u64 0, u32 0, .localGet 9, u32 ADDR_HT_ROOT,
       .call FN_XMSS_NODE,
       .localGet 4, .localGet 1, .localGet 7, .memoryCopy,
       .localGet 4, .localGet 7, .i32Add, .localGet 2, .localGet 7, .memoryCopy,
       .localGet 4, .localGet 7, u32 2, .i32Mul, .i32Add, .localGet 3, .localGet 7, .memoryCopy,
       .localGet 4, .localGet 7, u32 3, .i32Mul, .i32Add, u32 ADDR_HT_ROOT, .localGet 7, .memoryCopy,
       .localGet 5, .localGet 3, .localGet 7, .memoryCopy,
       .localGet 5, .localGet 7, .i32Add, u32 ADDR_HT_ROOT, .localGet 7, .memoryCopy]
      .normal { stack := [], locals := locs4, mem := m7 }
      (Wasm.ProofSlhXmss.xmssNodeTrace slhHashContract pid IO_CHUNK (IO_CHUNK + 2 * p.n) p.hp ADDR_HT_ROOT ++
       [.copy IO_SK IO_CHUNK p.n,
        .copy (IO_SK + p.n) (IO_CHUNK + p.n) p.n,
        .copy (IO_SK + 2 * p.n) (IO_CHUNK + 2 * p.n) p.n,
        .copy (IO_SK + 3 * p.n) ADDR_HT_ROOT p.n,
        .copy IO_PK (IO_CHUNK + 2 * p.n) p.n,
        .copy (IO_PK + p.n) ADDR_HT_ROOT p.n]) := by
    have hcallPart : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
        [.localGet 0, .localGet 1, .localGet 3,
         .localGet 8, u32 1, .i32Sub, u64 0, u32 0, .localGet 9, u32 ADDR_HT_ROOT,
         .call FN_XMSS_NODE]
        .normal { stack := [], locals := locs4, mem := m1 }
        (Wasm.ProofSlhXmss.xmssNodeTrace slhHashContract pid IO_CHUNK (IO_CHUNK + 2 * p.n) p.hp ADDR_HT_ROOT) := by
      apply step_localGet hl4_0
      apply step_localGet hl4_1
      apply step_localGet hl4_3
      apply step_localGet hl4_8
      apply step_u32
      apply step_i32Sub
      apply step_u64
      apply step_u32
      apply step_localGet hl4_9
      apply step_u32
      rw [hdSub]
      exact hxmssCall [] locs4
    have hcopyPart : Steps slhDsaModule { stack := [], locals := locs4, mem := m1 }
        [.localGet 4, .localGet 1, .localGet 7, .memoryCopy,
         .localGet 4, .localGet 7, .i32Add, .localGet 2, .localGet 7, .memoryCopy,
         .localGet 4, .localGet 7, u32 2, .i32Mul, .i32Add, .localGet 3, .localGet 7, .memoryCopy,
         .localGet 4, .localGet 7, u32 3, .i32Mul, .i32Add, u32 ADDR_HT_ROOT, .localGet 7, .memoryCopy,
         .localGet 5, .localGet 3, .localGet 7, .memoryCopy,
         .localGet 5, .localGet 7, .i32Add, u32 ADDR_HT_ROOT, .localGet 7, .memoryCopy]
        .normal { stack := [], locals := locs4, mem := m7 }
        [.copy IO_SK IO_CHUNK p.n,
         .copy (IO_SK + p.n) (IO_CHUNK + p.n) p.n,
         .copy (IO_SK + 2 * p.n) (IO_CHUNK + 2 * p.n) p.n,
         .copy (IO_SK + 3 * p.n) ADDR_HT_ROOT p.n,
         .copy IO_PK (IO_CHUNK + 2 * p.n) p.n,
         .copy (IO_PK + p.n) ADDR_HT_ROOT p.n] := by
      apply step_localGet hl4_4; apply step_localGet hl4_1; apply step_localGet hl4_7
      apply step_memCopyNat (by simp [IO_SK]) (by simp [IO_CHUNK]) (by omega) hc2
      apply step_localGet hl4_4; apply step_localGet hl4_7; apply step_i32Add; rw [haSk1]
      apply step_localGet hl4_2; apply step_localGet hl4_7
      apply step_memCopyNat (by simp [IO_SK]; omega) (by simp [IO_CHUNK]; omega) (by omega) hc3
      apply step_localGet hl4_4; apply step_localGet hl4_7; apply step_u32; apply step_i32Mul; apply step_i32Add; rw [haSk2]
      apply step_localGet hl4_3; apply step_localGet hl4_7
      apply step_memCopyNat (by simp [IO_SK]; omega) (by simp [IO_CHUNK]; omega) (by omega) hc4
      apply step_localGet hl4_4; apply step_localGet hl4_7; apply step_u32; apply step_i32Mul; apply step_i32Add; rw [haSk3]
      apply step_u32; apply step_localGet hl4_7
      apply step_memCopyNat (by simp [IO_SK]; omega) (by simp [ADDR_HT_ROOT]) (by omega) hc5
      apply step_localGet hl4_5; apply step_localGet hl4_3; apply step_localGet hl4_7
      apply step_memCopyNat (by simp [IO_PK]) (by simp [IO_CHUNK]; omega) (by omega) hc6
      apply step_localGet hl4_5; apply step_localGet hl4_7; apply step_i32Add; rw [haPk1]
      apply step_u32; apply step_localGet hl4_7
      apply step_memCopyNat (by simp [IO_PK]; omega) (by simp [ADDR_HT_ROOT]) (by omega) hc7
      exact steps_nil slhDsaModule { stack := [], locals := locs4, mem := m7 }
    exact steps_append hcallPart hcopyPart
  have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      fnSlhKeygenInternal.body .normal { stack := [], locals := locs4, mem := m8 }
      (keygenTrace pid) := by
    have h1 := steps_append (steps_append hpre hmid) hzero
    simpa [fnSlhKeygenInternal, keygenTrace, p, base, List.append_assoc] using h1
  have hrun : RunsExport slhDsaModule "slh_keygen_internal" args mem [] m8 (keygenTrace pid) :=
    runsExport_of_steps lookupExport_keygen fnSlhKeygenInternal_lookup
      (by simp [args, fnSlhKeygenInternal, checkArgTypes, checkValType]) (Or.inl rfl) hbody rfl rfl
  -- Output bytes
  have hskOut : readBytes m8 IO_SK (4 * p.n) = (Spec.slhKeygenInternal p skSeed skPrf pkSeed).1 := by
    have h4n : 4 * p.n = ((p.n + p.n) + p.n) + p.n := by omega
    rw [h4n, readBytes_append, readBytes_append, readBytes_append]
    rw [readBytes_frame hfr8 (Or.inr (by simp [IO_BASE, IO_SK])),
        readBytes_frame hfr8 (Or.inr (by simp [IO_BASE, IO_SK]; omega)),
        readBytes_frame hfr8 (Or.inr (by simp [IO_BASE, IO_SK]; omega)),
        readBytes_frame hfr8 (Or.inr (by simp [IO_BASE, IO_SK]; omega))]
    rw [show IO_SK + (p.n + p.n) = IO_SK + 2 * p.n by omega,
        show IO_SK + (p.n + p.n + p.n) = IO_SK + 3 * p.n by omega]
    rw [hsk0_7, hsk1_7, hsk2_7, hsk3_7, hpkRootEq]
    simp [Spec.slhKeygenInternal, List.append_assoc]
  have hpkOut : readBytes m8 IO_PK (2 * p.n) = (Spec.slhKeygenInternal p skSeed skPrf pkSeed).2 := by
    have h2n : 2 * p.n = p.n + p.n := by omega
    rw [h2n, readBytes_append]
    rw [readBytes_frame hfr8 (Or.inr (by simp [IO_BASE, IO_PK])),
        readBytes_frame hfr8 (Or.inr (by simp [IO_BASE, IO_PK]; omega))]
    rw [hpk0_7, hpk1_7, hpkRootEq]
    simp [Spec.slhKeygenInternal]
  exact ⟨m8, hrun, hconst8, hm8Sz, hscratch8, hskOut, hpkOut⟩

/-! ## 5. `FN_SLH_SIGN_FINISH` (`"slh_sign_finish"`) -/

def signFinishTrace (pid : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  let pkSeedPtr := IO_SK + 2 * p.n
  [.load (base + P_OFF_N) 4, .load (base + P_OFF_D) 4, .load (base + P_OFF_HP) 4,
   .load (base + P_OFF_FORS_SIG_BYTES) 4, .load (base + P_OFF_XMSS_SIG_BYTES) 4,
   .load (base + P_OFF_LEAF_MASK) 4] ++
  parseDigestIndicesTrace pid ++
  [.copy IO_SIG ADDR_SLH_R p.n] ++
  Wasm.ProofSlhFors.forsSignTrace slhHashContract pid ADDR_SLH_DIGEST IO_SK pkSeedPtr (IO_SIG + p.n) ++
  Wasm.ProofSlhFors.forsPkFromSigTrace slhHashContract pid (IO_SIG + p.n) ADDR_SLH_DIGEST pkSeedPtr ADDR_HT_ROOT ++
  wasmForTrace p.d (fun j =>
    Wasm.ProofSlhXmss.xmssSignAndRootTrace slhHashContract pid ADDR_HT_ROOT IO_SK pkSeedPtr
      (IO_SIG + p.n + p.forsSigBytes + j * p.xmssSigBytes) ADDR_HT_ROOT) ++
  [.fill FULL_SCRATCH_BASE FULL_SCRATCH_LEN]

theorem fnSlhSignFinish_verified
    (pid : Nat) (hpid : pid < 12) (mem : Mem) (sk rand fullMsg : Spec.Bytes) :
    let p := paramOfId pid
    let r := Spec.PRFmsg p (Spec.block p sk 1) rand fullMsg
    let digest := Spec.Hmsg p r (Spec.block p sk 2) (Spec.block p sk 3) fullMsg
    SlhConstantsOK mem →
    mem.size = 4 * 65536 →
    sk.length = 4 * p.n →
    rand.length = p.n →
    readBytes mem ADDR_SLH_R p.n = r →
    readBytes mem ADDR_SLH_DIGEST p.m = digest →
    readBytes mem IO_SK (4 * p.n) = sk →
    ∃ mem',
      RunsExport slhDsaModule "slh_sign_finish"
        ([pid, IO_SK, IO_SIG].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (signFinishTrace pid) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      ScratchZeroFull mem' ∧
      readBytes mem' IO_SIG p.sigBytes = Spec.slhSignInternal p fullMsg sk rand := by
  intro p r digest hconst hmsz hskLen hrandLen hrBytes hdigBytes hskBytes
  let _ := hrandLen
  have hp_eq : paramOfId pid = p := rfl
  have hvalid : p.Valid := paramOfId_valid hpid
  have hprops := paramOfId_core_props hpid
  simp only [hp_eq] at hprops
  rcases hprops with ⟨hnLo, hnHi, hdLo, hdHi, hhpLo, hhpHi, hhEq, hhDiv, htreeBits,
    haLo, haHi, hkLo, hkHi, hmHi, hmEq, htreeBLo, htreeBHi, hleafBLo, hleafBHi,
    hforsHi, hxmssHi, hsigEq, hsigHi, h2hp⟩
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  let pkSeedPtr := IO_SK + 2 * p.n
  have hbase32 : base < 2 ^ 32 := by simp only [base, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hrow := hconst.2.2 pid hpid
  have hNLoad : memLoad32LE mem (base + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) := hrow.2.1
  have hDLoad : memLoad32LE mem (base + P_OFF_D) = .ok (BitVec.ofNat 32 p.d) := hrow.2.2.2.1
  have hHpLoad : memLoad32LE mem (base + P_OFF_HP) = .ok (BitVec.ofNat 32 p.hp) := hrow.2.2.2.2.1
  have hForsLoad : memLoad32LE mem (base + P_OFF_FORS_SIG_BYTES) = .ok (BitVec.ofNat 32 p.forsSigBytes) :=
    hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXmssLoad : memLoad32LE mem (base + P_OFF_XMSS_SIG_BYTES) = .ok (BitVec.ofNat 32 p.xmssSigBytes) :=
    hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLeafMaskLoad : memLoad32LE mem (base + P_OFF_LEAF_MASK) = .ok (BitVec.ofNat 32 (2 ^ p.hp - 1)) :=
    hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let args : List Val := ([pid, IO_SK, IO_SIG].map (fun n => .i32 (BitVec.ofNat 32 n)))
  let locs0 : Array Val := (args ++ fnSlhSignFinish.locals.map defaultVal).toArray
  have hsz0 : locs0.size = 17 := by simp [locs0, args, fnSlhSignFinish]
  have hl0 : locs0[0]? = some (.i32 (BitVec.ofNat 32 pid)) := by simp [locs0, args]
  have hstepBase := steps_setParamBase (mod := slhDsaModule) (paramIdLoc := 0) (pBaseLoc := 3)
    (pid := pid) (stk := []) (locs := locs0) (mem := mem) hl0 (by omega)
  let l1 := locs0.set! 3 (.i32 (BitVec.ofNat 32 base))
  let l2 := l1.set! 4 (.i32 (BitVec.ofNat 32 p.n))
  let l3 := l2.set! 5 (.i32 (BitVec.ofNat 32 p.d))
  let l4 := l3.set! 6 (.i32 (BitVec.ofNat 32 p.hp))
  let l5 := l4.set! 13 (.i32 (BitVec.ofNat 32 p.forsSigBytes))
  let l6 := l5.set! 14 (.i32 (BitVec.ofNat 32 p.xmssSigBytes))
  let l7 := l6.set! 15 (.i32 (BitVec.ofNat 32 (2 ^ p.hp - 1)))
  let l8 := l7.set! 12 (.i32 (BitVec.ofNat 32 pkSeedPtr))
  have hl8Sz : l8.size = 17 := by simp [l8, l7, l6, l5, l4, l3, l2, l1, hsz0]
  have hpkSeedAddr : BitVec.ofNat 32 IO_SK + BitVec.ofNat 32 p.n * BitVec.ofNat 32 2 =
      BitVec.ofNat 32 pkSeedPtr := by
    rw [bv32_mul, bv32_add, Nat.mul_comm p.n 2]
  have hpreLoad : Steps slhDsaModule { stack := [], locals := l1, mem := mem }
      (loadParam32 3 P_OFF_N ++ [.localSet 4] ++
       loadParam32 3 P_OFF_D ++ [.localSet 5] ++
       loadParam32 3 P_OFF_HP ++ [.localSet 6] ++
       loadParam32 3 P_OFF_FORS_SIG_BYTES ++ [.localSet 13] ++
       loadParam32 3 P_OFF_XMSS_SIG_BYTES ++ [.localSet 14] ++
       loadParam32 3 P_OFF_LEAF_MASK ++ [.localSet 15] ++
       [.localGet 1, .localGet 4, u32 2, .i32Mul, .i32Add, .localSet 12])
      .normal { stack := [], locals := l8, mem := mem }
      [.load (base + P_OFF_N) 4, .load (base + P_OFF_D) 4, .load (base + P_OFF_HP) 4,
       .load (base + P_OFF_FORS_SIG_BYTES) 4, .load (base + P_OFF_XMSS_SIG_BYTES) 4,
       .load (base + P_OFF_LEAF_MASK) 4] := by
    simp only [loadParam32, List.cons_append, List.nil_append]
    have hl3_1 : l1[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l1]; rw [getElem?_set!_eq (by omega)]
    apply step_localGet hl3_1; apply step_i32Load_off hbase32 hNLoad; apply step_localSet (by simp [l1, hsz0])
    have hl3_2 : l2[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l2]; rw [getElem?_set!_ne (by decide)]; exact hl3_1
    apply step_localGet hl3_2; apply step_i32Load_off hbase32 hDLoad; apply step_localSet (by simp [l2, l1, hsz0])
    have hl3_3 : l3[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l3]; rw [getElem?_set!_ne (by decide)]; exact hl3_2
    apply step_localGet hl3_3; apply step_i32Load_off hbase32 hHpLoad; apply step_localSet (by simp [l3, l2, l1, hsz0])
    have hl3_4 : l4[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l4]; rw [getElem?_set!_ne (by decide)]; exact hl3_3
    apply step_localGet hl3_4; apply step_i32Load_off hbase32 hForsLoad; apply step_localSet (by simp [l4, l3, l2, l1, hsz0])
    have hl3_5 : l5[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l5]; rw [getElem?_set!_ne (by decide)]; exact hl3_4
    apply step_localGet hl3_5; apply step_i32Load_off hbase32 hXmssLoad; apply step_localSet (by simp [l5, l4, l3, l2, l1, hsz0])
    have hl3_6 : l6[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l6]; rw [getElem?_set!_ne (by decide)]; exact hl3_5
    apply step_localGet hl3_6; apply step_i32Load_off hbase32 hLeafMaskLoad; apply step_localSet (by simp [l6, l5, l4, l3, l2, l1, hsz0])
    have hl1_7 : l7[1]? = some (.i32 (BitVec.ofNat 32 IO_SK)) := by
      simp [l7, l6, l5, l4, l3, l2, l1, locs0, args]
    have hl4_7 : l7[4]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
      simp only [l7, l6, l5, l4, l3, l2]
      rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
          getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
          getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [l1, hsz0])]
    apply step_localGet hl1_7; apply step_localGet hl4_7; apply step_u32
    apply step_i32Mul; apply step_i32Add; rw [hpkSeedAddr]; apply step_localSet (by simp [l7, l6, l5, l4, l3, l2, l1, hsz0])
    exact steps_nil slhDsaModule { stack := [], locals := l8, mem := mem }
  have hpre : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      (setParamBase 0 3 ++
       loadParam32 3 P_OFF_N ++ [.localSet 4] ++
       loadParam32 3 P_OFF_D ++ [.localSet 5] ++
       loadParam32 3 P_OFF_HP ++ [.localSet 6] ++
       loadParam32 3 P_OFF_FORS_SIG_BYTES ++ [.localSet 13] ++
       loadParam32 3 P_OFF_XMSS_SIG_BYTES ++ [.localSet 14] ++
       loadParam32 3 P_OFF_LEAF_MASK ++ [.localSet 15] ++
       [.localGet 1, .localGet 4, u32 2, .i32Mul, .i32Add, .localSet 12])
      .normal { stack := [], locals := l8, mem := mem }
      [.load (base + P_OFF_N) 4, .load (base + P_OFF_D) 4, .load (base + P_OFF_HP) 4,
       .load (base + P_OFF_FORS_SIG_BYTES) 4, .load (base + P_OFF_XMSS_SIG_BYTES) 4,
       .load (base + P_OFF_LEAF_MASK) 4] := by
    simpa [List.append_assoc] using steps_append0 hstepBase hpreLoad
  -- Parse digest indices
  have hl3_8 : l8[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
    simp only [l8, l7, l6, l5, l4, l3, l2, l1]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)]
  obtain ⟨l9, hparse, hl9Sz, h16_9, h11_9, hoth_9⟩ :=
    steps_parseDigestIndices hpid hconst hdigBytes hl8Sz hl3_8
  have h0_9 : l9[0]? = some (.i32 (BitVec.ofNat 32 pid)) := by
    rw [hoth_9 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [l8, l7, l6, l5, l4, l3, l2, l1, locs0, args]
  have h1_9 : l9[1]? = some (.i32 (BitVec.ofNat 32 IO_SK)) := by
    rw [hoth_9 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [l8, l7, l6, l5, l4, l3, l2, l1, locs0, args]
  have h2_9 : l9[2]? = some (.i32 (BitVec.ofNat 32 IO_SIG)) := by
    rw [hoth_9 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [l8, l7, l6, l5, l4, l3, l2, l1, locs0, args]
  have h4_9 : l9[4]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
    rw [hoth_9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l8, l7, l6, l5, l4, l3, l2]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_eq (by simp [l1, hsz0])]
  have h5_9 : l9[5]? = some (.i32 (BitVec.ofNat 32 p.d)) := by
    rw [hoth_9 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l8, l7, l6, l5, l4, l3]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [l2, l1, hsz0])]
  have h6_9 : l9[6]? = some (.i32 (BitVec.ofNat 32 p.hp)) := by
    rw [hoth_9 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l8, l7, l6, l5, l4]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_eq (by simp [l3, l2, l1, hsz0])]
  have h12_9 : l9[12]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) := by
    rw [hoth_9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l8]; rw [getElem?_set!_eq (by simp [l7, l6, l5, l4, l3, l2, l1, hsz0])]
  have h13_9 : l9[13]? = some (.i32 (BitVec.ofNat 32 p.forsSigBytes)) := by
    rw [hoth_9 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l8, l7, l6, l5]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [l4, l3, l2, l1, hsz0])]
  have h14_9 : l9[14]? = some (.i32 (BitVec.ofNat 32 p.xmssSigBytes)) := by
    rw [hoth_9 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l8, l7, l6]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_eq (by simp [l5, l4, l3, l2, l1, hsz0])]
  have h15_9 : l9[15]? = some (.i32 (BitVec.ofNat 32 (2 ^ p.hp - 1))) := by
    rw [hoth_9 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l8, l7]
    rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [l6, l5, l4, l3, l2, l1, hsz0])]
  -- Step: copy R to IO_SIG
  let idxTree0 := Spec.digestTree p digest
  let idxLeaf0 := Spec.digestLeaf p digest
  have hidxTree0_lt : idxTree0 < 2 ^ 64 := by
    have h1 : idxTree0 < 2 ^ (p.h - p.hp) := by
      simpa [idxTree0, Spec.digestTree, hhDiv] using Nat.mod_lt _ (Nat.two_pow_pos (p.h - p.hp))
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) htreeBits)
  have hidxLeaf0_lt : idxLeaf0 < 2 ^ p.hp := by
    simpa [idxLeaf0, Spec.digestLeaf, hhDiv] using Nat.mod_lt _ (Nat.two_pow_pos p.hp)
  let skSeed := Spec.block p sk 0
  let pkSeed := Spec.block p sk 2
  let md := digest.take p.mdBytes
  have hskSeed0 : readBytes mem IO_SK p.n = skSeed := by
    have := readBytes_block (count := 4) (i := 0) hskBytes (by decide)
    simpa using this
  have hpkSeed0 : readBytes mem pkSeedPtr p.n = pkSeed := by
    have := readBytes_block (count := 4) (i := 2) hskBytes (by decide)
    simpa [pkSeedPtr] using this
  have hskSeedLen : skSeed.length = p.n := by rw [← hskSeed0, readBytes_len]
  have hpkSeedLen : pkSeed.length = p.n := by rw [← hpkSeed0, readBytes_len]
  have hmd0 : readBytes mem ADDR_SLH_DIGEST p.mdBytes = md := by
    have := readBytes_sub (off := 0) (len := p.mdBytes) hdigBytes (by omega)
    simpa [md] using this
  have hmdLen : md.length = p.mdBytes := by rw [← hmd0, readBytes_len]
  obtain ⟨m1, hc1, hsz1, hfr1, hrb1⟩ := memCopy_ok (m := mem) (dst := IO_SIG) (src := ADDR_SLH_R) (len := p.n)
    (by simp [ADDR_SLH_R]; omega) (by simp [IO_SIG]; omega)
  have hconst1 : SlhConstantsOK m1 := hconst.preserve hfr1 (by simp [FULL_SCRATCH_BASE, IO_SIG])
  have hm1Sz : m1.size = 4 * 65536 := by omega
  have hr1 : readBytes m1 IO_SIG p.n = r := hrb1.trans hrBytes
  have hmd1 : readBytes m1 ADDR_SLH_DIGEST p.mdBytes = md := by
    rw [readBytes_frame hfr1 (Or.inl (by simp [ADDR_SLH_DIGEST, IO_SIG]; omega)), hmd0]
  have hskSeed1 : readBytes m1 IO_SK p.n = skSeed := by
    rw [readBytes_frame hfr1 (Or.inr (by simp [IO_SIG, IO_SK]; omega)), hskSeed0]
  have hpkSeed1 : readBytes m1 pkSeedPtr p.n = pkSeed := by
    rw [readBytes_frame hfr1 (Or.inr (by simp [IO_SIG, IO_SK, pkSeedPtr]; omega)), hpkSeed0]
  -- Step: FN_FORS_SIGN
  obtain ⟨m2, hforsSignCall, hconst2, hfr2, hsigFors2⟩ :=
    Wasm.ProofSlhFors.fnForsSign_verified slhHashContract
      pid ADDR_SLH_DIGEST IO_SK pkSeedPtr 0 (BitVec.ofNat 64 idxTree0) idxLeaf0 (IO_SIG + p.n)
      hpid (by decide) (by omega)
      m1 md skSeed pkSeed hconst1
      hmdLen hmd1 (by simp [hp_eq, ADDR_SLH_DIGEST]; omega) (by simp [hp_eq, ADDR_SLH_DIGEST]; omega)
      (Or.inl (by simp [hp_eq, ADDR_SLH_DIGEST, ADDR_FORS_IDX]; omega))
      hskSeedLen hskSeed1 (by simp [ADDR_HASH_OUT, IO_SK])
      (by simp [hp_eq, IO_SK]; omega) (by simp [hp_eq, IO_SK]; omega)
      (Or.inr (by simp [ADDR_FORS_IDX, IO_SK]))
      (Or.inr (by simp [ADDR_FORS_SK, IO_SK]))
      (Or.inr (by simp [ADDR_NODE_STACK, IO_SK]))
      (Or.inr (by simp [hp_eq, IO_SIG, IO_SK]; omega))
      hpkSeedLen hpkSeed1 (by simp [ADDR_HASH_OUT, IO_SK, pkSeedPtr]; omega)
      (by simp [hp_eq, IO_SK, pkSeedPtr]; omega) (by simp [hp_eq, IO_SK, pkSeedPtr]; omega)
      (Or.inr (by simp [ADDR_FORS_IDX, IO_SK, pkSeedPtr]; omega))
      (Or.inr (by simp [ADDR_FORS_SK, IO_SK, pkSeedPtr]; omega))
      (Or.inr (by simp [ADDR_NODE_STACK, IO_SK, pkSeedPtr]; omega))
      (Or.inr (by simp [hp_eq, IO_SIG, IO_SK, pkSeedPtr]; omega))
      (by simp [ADDR_HASH_OUT, IO_SIG]; omega)
      (by simp [hp_eq, IO_SIG]; omega) (by simp [hp_eq, IO_SIG]; omega)
      (Or.inr (by simp [ADDR_FORS_IDX, IO_SIG]; omega))
      (Or.inr (by simp [ADDR_FORS_SK, IO_SIG]; omega))
      (Or.inr (by simp [ADDR_NODE_STACK, IO_SIG]; omega))
  have hm2Sz : m2.size = 4 * 65536 := by rw [← hfr2.1, hm1Sz]
  let forsAdrs : Spec.Adrs :=
    { { Spec.Adrs.zero with tree := idxTree0 }.setTypeAndClear Spec.FORS_TREE with keypair := idxLeaf0 }
  have hforsAdrsEq :
      ({ layer := 0, tree := (BitVec.ofNat 64 idxTree0).toNat, typ := Spec.FORS_TREE,
         keypair := idxLeaf0, word2 := 0, word3 := 0 } : Spec.Adrs) = forsAdrs := by
    simp only [forsAdrs, Spec.Adrs.zero, Spec.Adrs.setTypeAndClear,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidxTree0_lt]
  rw [hp_eq, hforsAdrsEq] at hsigFors2
  let sigFors := Spec.forsSign p md skSeed pkSeed forsAdrs
  have hsigForsLen : sigFors.length = p.forsSigBytes := by
    dsimp only [sigFors]; rw [← hsigFors2, readBytes_len]
  -- Preserve r, md, skSeed, pkSeed across ForsSignFrame
  have hr2 : readBytes m2 IO_SIG p.n = r := by
    rw [← hr1]
    apply readBytes_congr hfr2.1
    intro k hk1 hk2 p1 p2
    exact hfr2.2 k (Or.inr (Or.inr (Or.inr (by simp [ADDR_HASH_OUT, IO_SIG] at hk1 ⊢; omega))))
      (Or.inr (by simp [ADDR_FORS_IDX, IO_SIG] at hk1 ⊢; omega))
      (Or.inr (by simp [ADDR_FORS_SK, IO_SIG] at hk1 ⊢; omega))
      (Or.inr (by simp [ADDR_NODE_STACK, IO_SIG] at hk1 ⊢; omega))
      (Or.inl (by omega)) p1 p2
  have hmd2 : readBytes m2 ADDR_SLH_DIGEST p.mdBytes = md := by
    rw [← hmd1]
    apply readBytes_congr hfr2.1
    intro k hk1 hk2 p1 p2
    exact hfr2.2 k
      (Or.inr (Or.inr (Or.inl ⟨by simp [ADDR_STR_KECCAK_POS, ADDR_SLH_DIGEST] at hk1 ⊢; omega,
        by simp [ADDR_HASH_IN, ADDR_SLH_DIGEST] at hk2 ⊢; omega⟩)))
      (Or.inl (by simp [ADDR_SLH_DIGEST, ADDR_FORS_IDX] at hk2 ⊢; omega))
      (Or.inl (by simp [ADDR_SLH_DIGEST, ADDR_FORS_SK] at hk2 ⊢; omega))
      (Or.inl (by simp [ADDR_SLH_DIGEST, ADDR_NODE_STACK] at hk2 ⊢; omega))
      (Or.inl (by simp [ADDR_SLH_DIGEST, IO_SIG] at hk2 ⊢; omega)) p1 p2
  have hskSeed2 : readBytes m2 IO_SK p.n = skSeed := by
    rw [← hskSeed1]
    apply readBytes_congr hfr2.1
    intro k hk1 hk2 p1 p2
    exact hfr2.2 k (Or.inr (Or.inr (Or.inr (by simp [ADDR_HASH_OUT, IO_SK] at hk1 ⊢; omega))))
      (Or.inr (by simp [ADDR_FORS_IDX, IO_SK] at hk1 ⊢; omega))
      (Or.inr (by simp [ADDR_FORS_SK, IO_SK] at hk1 ⊢; omega))
      (Or.inr (by simp [ADDR_NODE_STACK, IO_SK] at hk1 ⊢; omega))
      (Or.inr (by simp [hp_eq, IO_SIG, IO_SK] at hk1 ⊢; omega)) p1 p2
  have hpkSeed2 : readBytes m2 pkSeedPtr p.n = pkSeed := by
    rw [← hpkSeed1]
    apply readBytes_congr hfr2.1
    intro k hk1 hk2 p1 p2
    exact hfr2.2 k (Or.inr (Or.inr (Or.inr (by simp [ADDR_HASH_OUT, IO_SK, pkSeedPtr] at hk1 ⊢; omega))))
      (Or.inr (by simp [ADDR_FORS_IDX, IO_SK, pkSeedPtr] at hk1 ⊢; omega))
      (Or.inr (by simp [ADDR_FORS_SK, IO_SK, pkSeedPtr] at hk1 ⊢; omega))
      (Or.inr (by simp [ADDR_NODE_STACK, IO_SK, pkSeedPtr] at hk1 ⊢; omega))
      (Or.inr (by simp [hp_eq, IO_SIG, IO_SK, pkSeedPtr] at hk1 ⊢; omega)) p1 p2
  -- Step: FN_FORS_PK_FROM_SIG
  obtain ⟨m3, hforsPkCall, hconst3, hfr3, hpkFors3⟩ :=
    Wasm.ProofSlhFors.fnForsPkFromSig_verified slhHashContract
      pid (IO_SIG + p.n) ADDR_SLH_DIGEST pkSeedPtr 0 (BitVec.ofNat 64 idxTree0) idxLeaf0 ADDR_HT_ROOT
      hpid (by decide) (by omega)
      m2 sigFors md pkSeed hconst2
      hsigForsLen hsigFors2
      (by simp [ADDR_HASH_OUT, IO_SIG]; omega)
      (by simp [hp_eq, IO_SIG]; omega) (by simp [hp_eq, IO_SIG]; omega)
      (Or.inr (by simp [ADDR_FORS_IDX, IO_SIG]; omega))
      (Or.inr (by simp [ADDR_FORS_ROOTS, IO_SIG]; omega))
      (Or.inr (by simp [ADDR_CLIMB_NODE, IO_SIG]; omega))
      hmdLen hmd2 (by simp [hp_eq, ADDR_SLH_DIGEST]; omega) (by simp [hp_eq, ADDR_SLH_DIGEST]; omega)
      (Or.inl (by simp [hp_eq, ADDR_SLH_DIGEST, ADDR_FORS_IDX]; omega))
      hpkSeedLen hpkSeed2
      (by simp [ADDR_HASH_OUT, IO_SK, pkSeedPtr]; omega)
      (by simp [hp_eq, IO_SK, pkSeedPtr]; omega) (by simp [hp_eq, IO_SK, pkSeedPtr]; omega)
      (Or.inr (by simp [ADDR_FORS_IDX, IO_SK, pkSeedPtr]; omega))
      (Or.inr (by simp [ADDR_FORS_ROOTS, IO_SK, pkSeedPtr]; omega))
      (Or.inr (by simp [ADDR_CLIMB_NODE, IO_SK, pkSeedPtr]; omega))
      (by simp [ADDR_HASH_OUT, ADDR_HT_ROOT])
      (by simp [hp_eq, ADDR_HT_ROOT]; omega) (by simp [hp_eq, ADDR_HT_ROOT]; omega)
  have hm3Sz : m3.size = 4 * 65536 := by rw [← hfr3.1, hm2Sz]
  rw [hp_eq, hforsAdrsEq] at hpkFors3
  let pkFors := Spec.forsPkFromSig p sigFors md pkSeed forsAdrs
  have hpkForsLen : pkFors.length = p.n := by
    dsimp only [pkFors]; rw [← hpkFors3, readBytes_len]
  have hpres_fpf : ∀ {ptr len}, IO_SIG ≤ ptr → readBytes m3 ptr len = readBytes m2 ptr len := by
    intro ptr len hge
    apply readBytes_congr hfr3.1
    intro k hk1 _ p1 p2
    exact hfr3.2 k (Or.inr (Or.inr (Or.inr (by simp [ADDR_HASH_OUT, IO_SIG] at hge hk1 ⊢; omega))))
      (Or.inr (by simp [ADDR_FORS_IDX, IO_SIG] at hge hk1 ⊢; omega))
      (Or.inr (by simp [ADDR_FORS_ROOTS, IO_SIG] at hge hk1 ⊢; omega))
      (Or.inr (by simp [ADDR_CLIMB_NODE, IO_SIG] at hge hk1 ⊢; omega))
      (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, IO_SIG] at hge hk1 ⊢; omega)) p1 p2
  have hr3 : readBytes m3 IO_SIG p.n = r := (hpres_fpf (Nat.le_refl _)).trans hr2
  have hsigFors3 : readBytes m3 (IO_SIG + p.n) p.forsSigBytes = sigFors :=
    (hpres_fpf (by omega)).trans hsigFors2
  have hskSeed3 : readBytes m3 IO_SK p.n = skSeed :=
    (hpres_fpf (by simp [IO_SIG, IO_SK])).trans hskSeed2
  have hpkSeed3 : readBytes m3 pkSeedPtr p.n = pkSeed :=
    (hpres_fpf (by simp [IO_SIG, IO_SK, pkSeedPtr]; omega)).trans hpkSeed2
  -- Combine copy R + FORS_SIGN + FORS_PK_FROM_SIG steps
  have hsigAdd : BitVec.ofNat 32 IO_SIG + BitVec.ofNat 32 p.n = BitVec.ofNat 32 (IO_SIG + p.n) := bv32_add _ _
  have hforsPart : Steps slhDsaModule { stack := [], locals := l9, mem := mem }
      [.localGet 2, u32 ADDR_SLH_R, .localGet 4, .memoryCopy,
       .localGet 0, u32 ADDR_SLH_DIGEST, .localGet 1, .localGet 12,
       u32 0, .localGet 16, .localGet 11,
       .localGet 2, .localGet 4, .i32Add,
       .call FN_FORS_SIGN,
       .localGet 0, .localGet 2, .localGet 4, .i32Add,
       u32 ADDR_SLH_DIGEST, .localGet 12,
       u32 0, .localGet 16, .localGet 11, u32 ADDR_HT_ROOT,
       .call FN_FORS_PK_FROM_SIG]
      .normal { stack := [], locals := l9, mem := m3 }
      ([.copy IO_SIG ADDR_SLH_R p.n] ++
       Wasm.ProofSlhFors.forsSignTrace slhHashContract pid ADDR_SLH_DIGEST IO_SK pkSeedPtr (IO_SIG + p.n) ++
       Wasm.ProofSlhFors.forsPkFromSigTrace slhHashContract pid (IO_SIG + p.n) ADDR_SLH_DIGEST pkSeedPtr ADDR_HT_ROOT) := by
    have hcopyR : Steps slhDsaModule { stack := [], locals := l9, mem := mem }
        [.localGet 2, u32 ADDR_SLH_R, .localGet 4, .memoryCopy]
        .normal { stack := [], locals := l9, mem := m1 }
        [.copy IO_SIG ADDR_SLH_R p.n] := by
      apply step_localGet h2_9; apply step_u32; apply step_localGet h4_9
      apply step_memCopyNat (by simp [IO_SIG]) (by simp [ADDR_SLH_R]) (by omega) hc1
      exact steps_nil slhDsaModule { stack := [], locals := l9, mem := m1 }
    have hfs : Steps slhDsaModule { stack := [], locals := l9, mem := m1 }
        [.localGet 0, u32 ADDR_SLH_DIGEST, .localGet 1, .localGet 12,
         u32 0, .localGet 16, .localGet 11,
         .localGet 2, .localGet 4, .i32Add,
         .call FN_FORS_SIGN]
        .normal { stack := [], locals := l9, mem := m2 }
        (Wasm.ProofSlhFors.forsSignTrace slhHashContract pid ADDR_SLH_DIGEST IO_SK pkSeedPtr (IO_SIG + p.n)) := by
      apply step_localGet h0_9; apply step_u32; apply step_localGet h1_9; apply step_localGet h12_9
      apply step_u32; apply step_localGet h16_9; apply step_localGet h11_9
      apply step_localGet h2_9; apply step_localGet h4_9; apply step_i32Add; rw [hsigAdd]
      exact hforsSignCall [] l9
    have hfpf : Steps slhDsaModule { stack := [], locals := l9, mem := m2 }
        [.localGet 0, .localGet 2, .localGet 4, .i32Add,
         u32 ADDR_SLH_DIGEST, .localGet 12,
         u32 0, .localGet 16, .localGet 11, u32 ADDR_HT_ROOT,
         .call FN_FORS_PK_FROM_SIG]
        .normal { stack := [], locals := l9, mem := m3 }
        (Wasm.ProofSlhFors.forsPkFromSigTrace slhHashContract pid (IO_SIG + p.n) ADDR_SLH_DIGEST pkSeedPtr ADDR_HT_ROOT) := by
      apply step_localGet h0_9; apply step_localGet h2_9; apply step_localGet h4_9; apply step_i32Add; rw [hsigAdd]
      apply step_u32; apply step_localGet h12_9; apply step_u32
      apply step_localGet h16_9; apply step_localGet h11_9; apply step_u32
      exact hforsPkCall [] l9
    exact steps_append (steps_append hcopyR hfs) hfpf
  -- Hypertree signing loop over j = 0 .. p.d - 1
  let htStep (st : Spec.Bytes × Spec.Bytes × Nat × Nat) (j : Nat) :
      Spec.Bytes × Spec.Bytes × Nat × Nat :=
    let (sig, root, tree, leaf) := st
    let adrs := { Spec.Adrs.zero with layer := j, tree := tree }
    let s := Spec.xmssSign p root skSeed leaf pkSeed adrs
    (sig ++ s, Spec.xmssPkFromSig p leaf s root pkSeed adrs, tree >>> p.hp, tree % 2 ^ p.hp)
  let htState (k : Nat) := (List.range k).foldl htStep ([], pkFors, idxTree0, idxLeaf0)
  let htBase := IO_SIG + p.n + p.forsSigBytes
  let HtInv (k : Nat) (ls : Array Val) (m : Mem) : Prop :=
    let st := htState k
    ls[0]? = some (.i32 (BitVec.ofNat 32 pid)) ∧
    ls[1]? = some (.i32 (BitVec.ofNat 32 IO_SK)) ∧
    ls[2]? = some (.i32 (BitVec.ofNat 32 IO_SIG)) ∧
    ls[4]? = some (.i32 (BitVec.ofNat 32 p.n)) ∧
    ls[5]? = some (.i32 (BitVec.ofNat 32 p.d)) ∧
    ls[6]? = some (.i32 (BitVec.ofNat 32 p.hp)) ∧
    ls[11]? = some (.i32 (BitVec.ofNat 32 st.2.2.2)) ∧
    ls[12]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) ∧
    ls[13]? = some (.i32 (BitVec.ofNat 32 p.forsSigBytes)) ∧
    ls[14]? = some (.i32 (BitVec.ofNat 32 p.xmssSigBytes)) ∧
    ls[15]? = some (.i32 (BitVec.ofNat 32 (2 ^ p.hp - 1))) ∧
    ls[16]? = some (.i64 (BitVec.ofNat 64 st.2.2.1)) ∧
    SlhConstantsOK m ∧
    m.size = 4 * 65536 ∧
    st.2.2.1 < 2 ^ 64 ∧
    st.2.2.2 < 2 ^ p.hp ∧
    st.2.1.length = p.n ∧
    readBytes m ADDR_HT_ROOT p.n = st.2.1 ∧
    readBytes m IO_SK p.n = skSeed ∧
    readBytes m pkSeedPtr p.n = pkSeed ∧
    readBytes m IO_SIG p.n = r ∧
    readBytes m (IO_SIG + p.n) p.forsSigBytes = sigFors ∧
    readBytes m htBase (k * p.xmssSigBytes) = st.1
  have hHtInv0 : HtInv 0 (l9.set! 10 (.i32 0#32)) m3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hconst3, hm3Sz, hidxTree0_lt, hidxLeaf0_lt, hpkForsLen, hpkFors3, hskSeed3, hpkSeed3,
      hr3, hsigFors3, ?_⟩
    · rw [getElem?_set!_ne (by decide)]; exact h0_9
    · rw [getElem?_set!_ne (by decide)]; exact h1_9
    · rw [getElem?_set!_ne (by decide)]; exact h2_9
    · rw [getElem?_set!_ne (by decide)]; exact h4_9
    · rw [getElem?_set!_ne (by decide)]; exact h5_9
    · rw [getElem?_set!_ne (by decide)]; exact h6_9
    · rw [getElem?_set!_ne (by decide)]; exact h11_9
    · rw [getElem?_set!_ne (by decide)]; exact h12_9
    · rw [getElem?_set!_ne (by decide)]; exact h13_9
    · rw [getElem?_set!_ne (by decide)]; exact h14_9
    · rw [getElem?_set!_ne (by decide)]; exact h15_9
    · rw [getElem?_set!_ne (by decide)]; exact h16_9
    · simp [htState, readBytes]
  obtain ⟨l10, m4, hhtLoop, _, _, hhtEnd⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 10) (n := p.d) (nLocals := 17)
      (stk := []) (by omega) (by decide)
      (fun j => Wasm.ProofSlhXmss.xmssSignAndRootTrace slhHashContract pid ADDR_HT_ROOT IO_SK pkSeedPtr
        (htBase + j * p.xmssSigBytes) ADDR_HT_ROOT)
      HtInv
      (fun _ _ ls m hinv _ => step_localGet hinv.2.2.2.2.1 (steps_nil _ _))
      (fun j hj ls m hinv hlsSz hlj => by
        rcases hinv with ⟨i0, i1, i2, i4, i5, i6, i11, i12, i13, i14, i15, i16,
          hconstM, hmSzM, htreeLt, hleafLt, hrootLen, hrootBytes, hskM, hpkM, hrM, hforsM, hhtM⟩
        let st := htState j
        let sigPos := htBase + j * p.xmssSigBytes
        have hsigPosHi : sigPos + p.xmssSigBytes ≤ IO_SIG + p.sigBytes := by
          have h1 : (j + 1) * p.xmssSigBytes ≤ p.d * p.xmssSigBytes :=
            Nat.mul_le_mul_right p.xmssSigBytes (by omega)
          simp only [sigPos, htBase, hsigEq]
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have hxmssEnd : Wasm.ProofSlhXmss.XMSS_SCRATCH_END = 30208 := by decide
        obtain ⟨m', hxmssCall, hconstM', hfrM', hsigXM, hrootXM⟩ :=
          Wasm.ProofSlhXmss.fnXmssSignAndRoot_verified slhHashContract
            pid ADDR_HT_ROOT IO_SK pkSeedPtr j (BitVec.ofNat 64 st.2.2.1) st.2.2.2 sigPos ADDR_HT_ROOT
            m st.2.1 skSeed pkSeed hpid hconstM (by omega) hleafLt
            (by simp [Wasm.ProofSlhWots.WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HT_ROOT])
            (by simp [hp_eq, ADDR_HT_ROOT]; omega) (by simp [hp_eq, ADDR_HT_ROOT]; omega)
            (by rw [hxmssEnd]; simp [IO_SK])
            (by simp [hp_eq, IO_SK]; omega) (by simp [hp_eq, IO_SK]; omega)
            (by rw [hxmssEnd]; simp [IO_SK, pkSeedPtr]; omega)
            (by simp [hp_eq, IO_SK, pkSeedPtr]; omega) (by simp [hp_eq, IO_SK, pkSeedPtr]; omega)
            (by rw [hxmssEnd]; simp [sigPos, htBase, IO_SIG]; omega)
            (by simp [hp_eq, IO_SIG] at hsigPosHi ⊢; omega) (by simp [hp_eq, IO_SIG] at hsigPosHi ⊢; omega)
            (by simp [Wasm.ProofSlhWots.WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HT_ROOT])
            (by simp [hp_eq, ADDR_HT_ROOT]; omega) (by simp [hp_eq, ADDR_HT_ROOT]; omega)
            (Or.inl (by simp [hp_eq, IO_SIG, IO_SK] at hsigPosHi ⊢; omega))
            (Or.inl (by simp [hp_eq, IO_SIG, IO_SK, pkSeedPtr] at hsigPosHi ⊢; omega))
            (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, sigPos, htBase, IO_SIG]; omega))
            hrootLen hrootBytes hskSeedLen hskM hpkSeedLen hpkM
        have hmSzM' : m'.size = 4 * 65536 := by rw [← hfrM'.size_eq, hmSzM]
        have htreeToNat : (BitVec.ofNat 64 st.2.2.1).toNat = st.2.2.1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htreeLt]
        have hadrsEq : Wasm.ProofSlhXmss.layerTreeAdrs j (BitVec.ofNat 64 st.2.2.1).toNat =
            { Spec.Adrs.zero with layer := j, tree := st.2.2.1 } := by
          simp [Wasm.ProofSlhXmss.layerTreeAdrs, htreeToNat]
        rw [hp_eq, hadrsEq] at hsigXM hrootXM
        have hrootComplete :
            Spec.xmssNode p skSeed 0 p.hp pkSeed { Spec.Adrs.zero with layer := j, tree := st.2.2.1 } =
            Spec.xmssPkFromSig p st.2.2.2
              (Spec.xmssSign p st.2.1 skSeed st.2.2.2 pkSeed { Spec.Adrs.zero with layer := j, tree := st.2.2.1 })
              st.2.1 pkSeed { Spec.Adrs.zero with layer := j, tree := st.2.2.1 } :=
          (Proofs.SpecRoundTrip.xmss_complete p hvalid st.2.1 skSeed pkSeed st.2.2.2 hleafLt _).symm
        rw [hrootComplete] at hrootXM
        have hstNext : htState (j + 1) = htStep st j := by
          simp [htState, st, List.range_succ, List.foldl_append]
        have hnextTreeLt : st.2.2.1 >>> p.hp < 2 ^ 64 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) htreeLt
        have hnextLeafLt : st.2.2.1 % 2 ^ p.hp < 2 ^ p.hp := Nat.mod_lt _ (Nat.two_pow_pos p.hp)
        have hsigPosBV :
            BitVec.ofNat 32 IO_SIG + BitVec.ofNat 32 p.n + BitVec.ofNat 32 p.forsSigBytes +
              BitVec.ofNat 32 j * BitVec.ofNat 32 p.xmssSigBytes = BitVec.ofNat 32 sigPos := by
          rw [bv32_add, bv32_add, bv32_mul, bv32_add]
        let ls1 := ls.set! 11 (.i32 (BitVec.ofNat 32 (st.2.2.1 % 2 ^ p.hp)))
        let ls2 := ls1.set! 16 (.i64 (BitVec.ofNat 64 (st.2.2.1 >>> p.hp)))
        have hstepBody : Steps slhDsaModule { stack := [], locals := ls, mem := m }
            [.localGet 0, u32 ADDR_HT_ROOT, .localGet 1, .localGet 12,
             .localGet 10, .localGet 16, .localGet 11,
             .localGet 2, .localGet 4, .i32Add, .localGet 13, .i32Add,
             .localGet 10, .localGet 14, .i32Mul, .i32Add,
             u32 ADDR_HT_ROOT,
             .call FN_XMSS_SIGN_AND_ROOT,
             .localGet 16, .i32WrapI64, .localGet 15, .i32And, .localSet 11,
             .localGet 16, .localGet 6, .i64ExtendI32U, .i64ShrU, .localSet 16]
            .normal { stack := [], locals := ls2, mem := m' }
            (Wasm.ProofSlhXmss.xmssSignAndRootTrace slhHashContract pid ADDR_HT_ROOT IO_SK pkSeedPtr
              sigPos ADDR_HT_ROOT) := by
          have hc : Steps slhDsaModule { stack := [], locals := ls, mem := m }
              [.localGet 0, u32 ADDR_HT_ROOT, .localGet 1, .localGet 12,
               .localGet 10, .localGet 16, .localGet 11,
               .localGet 2, .localGet 4, .i32Add, .localGet 13, .i32Add,
               .localGet 10, .localGet 14, .i32Mul, .i32Add,
               u32 ADDR_HT_ROOT,
               .call FN_XMSS_SIGN_AND_ROOT]
              .normal { stack := [], locals := ls, mem := m' }
              (Wasm.ProofSlhXmss.xmssSignAndRootTrace slhHashContract pid ADDR_HT_ROOT IO_SK pkSeedPtr
                sigPos ADDR_HT_ROOT) := by
            apply step_localGet i0; apply step_u32; apply step_localGet i1; apply step_localGet i12
            apply step_localGet hlj; apply step_localGet i16; apply step_localGet i11
            apply step_localGet i2; apply step_localGet i4; apply step_i32Add
            apply step_localGet i13; apply step_i32Add
            apply step_localGet hlj; apply step_localGet i14; apply step_i32Mul; apply step_i32Add
            rw [hsigPosBV]; apply step_u32
            exact hxmssCall [] ls
          have hupd : Steps slhDsaModule { stack := [], locals := ls, mem := m' }
              [.localGet 16, .i32WrapI64, .localGet 15, .i32And, .localSet 11,
               .localGet 16, .localGet 6, .i64ExtendI32U, .i64ShrU, .localSet 16]
              .normal { stack := [], locals := ls2, mem := m' } [] := by
            apply step_localGet i16; apply step_i32WrapI64; apply step_localGet i15; apply step_i32And
            rw [bv64_wrap_and_mask st.2.2.1 p.hp]; apply step_localSet (by omega)
            have i16' : ls1[16]? = some (.i64 (BitVec.ofNat 64 st.2.2.1)) := by
              simp only [ls1]; rw [getElem?_set!_ne (by decide)]; exact i16
            have i6' : ls1[6]? = some (.i32 (BitVec.ofNat 32 p.hp)) := by
              simp only [ls1]; rw [getElem?_set!_ne (by decide)]; exact i6
            apply step_localGet i16'; apply step_localGet i6'; apply step_i64ExtendI32U; apply step_i64ShrU
            rw [bv64_shr_hp st.2.2.1 p.hp htreeLt (by omega)]; apply step_localSet (by simp [ls1, hlsSz])
            exact steps_nil _ _
          exact steps_append_right0 hc hupd
        refine ⟨ls2, m', hstepBody, by simp [ls2, ls1, hlsSz],
          by simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hlj, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hconstM', hmSzM', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i0
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i1
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i2
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i4
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i5
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i6
        · rw [hstNext]; simp only [htStep, ls2, ls1]
          rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)]
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i12
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i13
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i14
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i15
        · rw [hstNext]; simp only [htStep, ls2, ls1]
          rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [hlsSz])]
        · rw [hstNext]; exact hnextTreeLt
        · rw [hstNext]; exact hnextLeafLt
        · rw [hstNext]; dsimp only [htStep]; rw [← hrootXM, readBytes_len]
        · rw [hstNext]; exact hrootXM
        · rw [readBytes_frame3 hfrM'
            (Or.inr (by rw [hxmssEnd]; simp [IO_SK]))
            (Or.inr (by simp [hp_eq, IO_SIG, IO_SK] at hsigPosHi ⊢; omega))
            (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, IO_SK]; omega)), hskM]
        · rw [readBytes_frame3 hfrM'
            (Or.inr (by rw [hxmssEnd]; simp [IO_SK, pkSeedPtr]; omega))
            (Or.inr (by simp [hp_eq, IO_SIG, IO_SK, pkSeedPtr] at hsigPosHi ⊢; omega))
            (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, IO_SK, pkSeedPtr]; omega)), hpkM]
        · rw [readBytes_frame3 hfrM'
            (Or.inr (by rw [hxmssEnd]; simp [IO_SIG]))
            (Or.inl (by simp [sigPos, htBase]; omega))
            (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, IO_SIG]; omega)), hrM]
        · rw [readBytes_frame3 hfrM'
            (Or.inr (by rw [hxmssEnd]; simp [IO_SIG]; omega))
            (Or.inl (by simp [sigPos, htBase]))
            (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, IO_SIG])), hforsM]
        · rw [hstNext]; dsimp only [htStep]
          rw [Nat.add_mul, Nat.one_mul, readBytes_append]
          rw [readBytes_frame3 hfrM'
            (Or.inr (by rw [hxmssEnd]; simp [htBase, IO_SIG]; omega))
            (Or.inl (by simp [sigPos]))
            (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, htBase, IO_SIG]; omega)), hhtM, hsigXM])
      hl9Sz hHtInv0
  rcases hhtEnd with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hconst4, hm4Sz, _, _, _, _, _, _, hr4, hfors4, hht4⟩
  -- Zero scratch
  obtain ⟨m5, hzero, hsz5, hfr5, hscratch5⟩ :=
    steps_zeroScratchFull (mod := slhDsaModule) (stk := []) (locs := l10) (mem := m4)
      (by simp [IO_BASE]; omega)
  have hconst5 : SlhConstantsOK m5 := hconst4.preserve hfr5 (Nat.le_refl _)
  have hm5Sz : m5.size = 4 * 65536 := by omega
  have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      fnSlhSignFinish.body .normal { stack := [], locals := l10, mem := m5 }
      (signFinishTrace pid) := by
    have h1 := steps_append (steps_append (steps_append (steps_append hpre hparse) hforsPart) hhtLoop) hzero
    simpa [fnSlhSignFinish, signFinishTrace, p, base, pkSeedPtr, htBase, List.append_assoc] using h1
  have hrun : RunsExport slhDsaModule "slh_sign_finish" args mem [] m5 (signFinishTrace pid) :=
    runsExport_of_steps lookupExport_sign_finish fnSlhSignFinish_lookup
      (by simp [args, fnSlhSignFinish, checkArgTypes, checkValType]) (Or.inl rfl) hbody rfl rfl
  have hsigOut : readBytes m5 IO_SIG p.sigBytes = Spec.slhSignInternal p fullMsg sk rand := by
    rw [hsigEq, readBytes_append, readBytes_append]
    rw [readBytes_frame hfr5 (Or.inr (by simp [IO_BASE, IO_SIG])),
        readBytes_frame hfr5 (Or.inr (by simp [IO_BASE, IO_SIG]; omega)),
        readBytes_frame hfr5 (Or.inr (by simp [IO_BASE, IO_SIG]; omega))]
    rw [hr4, hfors4, show IO_SIG + (p.n + p.forsSigBytes) = htBase by simp [htBase, Nat.add_assoc], hht4]
    simp only [Spec.slhSignInternal, Spec.htSign, htState, htStep,
      skSeed, pkSeed, r, digest, md, idxTree0, idxLeaf0, forsAdrs, sigFors, pkFors, List.append_assoc]
  exact ⟨m5, hrun, hconst5, hm5Sz, hscratch5, hsigOut⟩

/-! ## 6. `FN_SLH_VERIFY_FINISH` (`"slh_verify_finish"`) -/

theorem fnSlhVerifyFinish_verified
    (pid : Nat) (hpid : pid < 12) (mem : Mem) (sig pk fullMsg : Spec.Bytes) :
    let p := paramOfId pid
    let digest := Spec.Hmsg p (sig.take p.n) (Spec.block p pk 0) (Spec.block p pk 1) fullMsg
    SlhConstantsOK mem →
    mem.size = 4 * 65536 →
    sig.length = p.sigBytes →
    pk.length = 2 * p.n →
    readBytes mem ADDR_SLH_R p.n = sig.take p.n →
    readBytes mem ADDR_SLH_DIGEST p.m = digest →
    readBytes mem IO_SIG p.sigBytes = sig →
    readBytes mem IO_PK (2 * p.n) = pk →
    ∃ mem' tr,
      RunsExport slhDsaModule "slh_verify_finish"
        ([pid, IO_SIG, IO_PK].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [.i32 (if Spec.slhVerifyInternal p fullMsg sig pk then 1#32 else 0#32)] mem' tr ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      ScratchZeroFull mem' := by
  intro p digest hconst hmsz hsigLen hpkLen hrBytes hdigBytes hsigBytes hpkBytes
  let _ := hrBytes
  have hp_eq : paramOfId pid = p := rfl
  have hprops := paramOfId_core_props hpid
  simp only [hp_eq] at hprops
  rcases hprops with ⟨hnLo, hnHi, hdLo, hdHi, hhpLo, hhpHi, hhEq, hhDiv, htreeBits,
    haLo, haHi, hkLo, hkHi, hmHi, hmEq, htreeBLo, htreeBHi, hleafBLo, hleafBHi,
    hforsHi, hxmssHi, hsigEq, hsigHi, h2hp⟩
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hbase32 : base < 2 ^ 32 := by simp only [base, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hrow := hconst.2.2 pid hpid
  have hNLoad : memLoad32LE mem (base + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) := hrow.2.1
  have hDLoad : memLoad32LE mem (base + P_OFF_D) = .ok (BitVec.ofNat 32 p.d) := hrow.2.2.2.1
  have hHpLoad : memLoad32LE mem (base + P_OFF_HP) = .ok (BitVec.ofNat 32 p.hp) := hrow.2.2.2.2.1
  have hForsLoad : memLoad32LE mem (base + P_OFF_FORS_SIG_BYTES) = .ok (BitVec.ofNat 32 p.forsSigBytes) :=
    hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXmssLoad : memLoad32LE mem (base + P_OFF_XMSS_SIG_BYTES) = .ok (BitVec.ofNat 32 p.xmssSigBytes) :=
    hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLeafMaskLoad : memLoad32LE mem (base + P_OFF_LEAF_MASK) = .ok (BitVec.ofNat 32 (2 ^ p.hp - 1)) :=
    hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let args : List Val := ([pid, IO_SIG, IO_PK].map (fun n => .i32 (BitVec.ofNat 32 n)))
  let locs0 : Array Val := (args ++ fnSlhVerifyFinish.locals.map defaultVal).toArray
  have hsz0 : locs0.size = 17 := by simp [locs0, args, fnSlhVerifyFinish]
  have hl0 : locs0[0]? = some (.i32 (BitVec.ofNat 32 pid)) := by simp [locs0, args]
  have hstepBase := steps_setParamBase (mod := slhDsaModule) (paramIdLoc := 0) (pBaseLoc := 3)
    (pid := pid) (stk := []) (locs := locs0) (mem := mem) hl0 (by omega)
  let l1 := locs0.set! 3 (.i32 (BitVec.ofNat 32 base))
  let l2 := l1.set! 4 (.i32 (BitVec.ofNat 32 p.n))
  let l3 := l2.set! 5 (.i32 (BitVec.ofNat 32 p.d))
  let l4 := l3.set! 6 (.i32 (BitVec.ofNat 32 p.hp))
  let l5 := l4.set! 12 (.i32 (BitVec.ofNat 32 p.forsSigBytes))
  let l6 := l5.set! 13 (.i32 (BitVec.ofNat 32 p.xmssSigBytes))
  let l7 := l6.set! 14 (.i32 (BitVec.ofNat 32 (2 ^ p.hp - 1)))
  have hl7Sz : l7.size = 17 := by simp [l7, l6, l5, l4, l3, l2, l1, hsz0]
  have hpreLoad : Steps slhDsaModule { stack := [], locals := l1, mem := mem }
      (loadParam32 3 P_OFF_N ++ [.localSet 4] ++
       loadParam32 3 P_OFF_D ++ [.localSet 5] ++
       loadParam32 3 P_OFF_HP ++ [.localSet 6] ++
       loadParam32 3 P_OFF_FORS_SIG_BYTES ++ [.localSet 12] ++
       loadParam32 3 P_OFF_XMSS_SIG_BYTES ++ [.localSet 13] ++
       loadParam32 3 P_OFF_LEAF_MASK ++ [.localSet 14])
      .normal { stack := [], locals := l7, mem := mem }
      [.load (base + P_OFF_N) 4, .load (base + P_OFF_D) 4, .load (base + P_OFF_HP) 4,
       .load (base + P_OFF_FORS_SIG_BYTES) 4, .load (base + P_OFF_XMSS_SIG_BYTES) 4,
       .load (base + P_OFF_LEAF_MASK) 4] := by
    simp only [loadParam32, List.cons_append, List.nil_append]
    have hl3_1 : l1[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l1]; rw [getElem?_set!_eq (by omega)]
    apply step_localGet hl3_1; apply step_i32Load_off hbase32 hNLoad; apply step_localSet (by simp [l1, hsz0])
    have hl3_2 : l2[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l2]; rw [getElem?_set!_ne (by decide)]; exact hl3_1
    apply step_localGet hl3_2; apply step_i32Load_off hbase32 hDLoad; apply step_localSet (by simp [l2, l1, hsz0])
    have hl3_3 : l3[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l3]; rw [getElem?_set!_ne (by decide)]; exact hl3_2
    apply step_localGet hl3_3; apply step_i32Load_off hbase32 hHpLoad; apply step_localSet (by simp [l3, l2, l1, hsz0])
    have hl3_4 : l4[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l4]; rw [getElem?_set!_ne (by decide)]; exact hl3_3
    apply step_localGet hl3_4; apply step_i32Load_off hbase32 hForsLoad; apply step_localSet (by simp [l4, l3, l2, l1, hsz0])
    have hl3_5 : l5[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l5]; rw [getElem?_set!_ne (by decide)]; exact hl3_4
    apply step_localGet hl3_5; apply step_i32Load_off hbase32 hXmssLoad; apply step_localSet (by simp [l5, l4, l3, l2, l1, hsz0])
    have hl3_6 : l6[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
      simp only [l6]; rw [getElem?_set!_ne (by decide)]; exact hl3_5
    apply step_localGet hl3_6; apply step_i32Load_off hbase32 hLeafMaskLoad; apply step_localSet (by simp [l6, l5, l4, l3, l2, l1, hsz0])
    exact steps_nil slhDsaModule { stack := [], locals := l7, mem := mem }
  have hpre : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      (setParamBase 0 3 ++
       loadParam32 3 P_OFF_N ++ [.localSet 4] ++
       loadParam32 3 P_OFF_D ++ [.localSet 5] ++
       loadParam32 3 P_OFF_HP ++ [.localSet 6] ++
       loadParam32 3 P_OFF_FORS_SIG_BYTES ++ [.localSet 12] ++
       loadParam32 3 P_OFF_XMSS_SIG_BYTES ++ [.localSet 13] ++
       loadParam32 3 P_OFF_LEAF_MASK ++ [.localSet 14])
      .normal { stack := [], locals := l7, mem := mem }
      [.load (base + P_OFF_N) 4, .load (base + P_OFF_D) 4, .load (base + P_OFF_HP) 4,
       .load (base + P_OFF_FORS_SIG_BYTES) 4, .load (base + P_OFF_XMSS_SIG_BYTES) 4,
       .load (base + P_OFF_LEAF_MASK) 4] := by
    simpa [List.append_assoc] using steps_append0 hstepBase hpreLoad
  -- Parse digest indices
  have hl3_7 : l7[3]? = some (.i32 (BitVec.ofNat 32 base)) := by
    simp only [l7, l6, l5, l4, l3, l2, l1]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_eq (by omega)]
  obtain ⟨l8, hparse, hl8Sz, h16_8, h11_8, hoth_8⟩ :=
    steps_parseDigestIndices hpid hconst hdigBytes hl7Sz hl3_7
  have h0_8 : l8[0]? = some (.i32 (BitVec.ofNat 32 pid)) := by
    rw [hoth_8 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [l7, l6, l5, l4, l3, l2, l1, locs0, args]
  have h1_8 : l8[1]? = some (.i32 (BitVec.ofNat 32 IO_SIG)) := by
    rw [hoth_8 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [l7, l6, l5, l4, l3, l2, l1, locs0, args]
  have h2_8 : l8[2]? = some (.i32 (BitVec.ofNat 32 IO_PK)) := by
    rw [hoth_8 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [l7, l6, l5, l4, l3, l2, l1, locs0, args]
  have h4_8 : l8[4]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
    rw [hoth_8 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l7, l6, l5, l4, l3, l2]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [l1, hsz0])]
  have h5_8 : l8[5]? = some (.i32 (BitVec.ofNat 32 p.d)) := by
    rw [hoth_8 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l7, l6, l5, l4, l3]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_eq (by simp [l2, l1, hsz0])]
  have h6_8 : l8[6]? = some (.i32 (BitVec.ofNat 32 p.hp)) := by
    rw [hoth_8 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l7, l6, l5, l4]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [l3, l2, l1, hsz0])]
  have h12_8 : l8[12]? = some (.i32 (BitVec.ofNat 32 p.forsSigBytes)) := by
    rw [hoth_8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l7, l6, l5]
    rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
        getElem?_set!_eq (by simp [l4, l3, l2, l1, hsz0])]
  have h13_8 : l8[13]? = some (.i32 (BitVec.ofNat 32 p.xmssSigBytes)) := by
    rw [hoth_8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l7, l6]
    rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [l5, l4, l3, l2, l1, hsz0])]
  have h14_8 : l8[14]? = some (.i32 (BitVec.ofNat 32 (2 ^ p.hp - 1))) := by
    rw [hoth_8 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [l7]; rw [getElem?_set!_eq (by simp [l6, l5, l4, l3, l2, l1, hsz0])]
  -- Slice sig and pk
  let idxTree0 := Spec.digestTree p digest
  let idxLeaf0 := Spec.digestLeaf p digest
  have hidxTree0_lt : idxTree0 < 2 ^ 64 := by
    have h1 : idxTree0 < 2 ^ (p.h - p.hp) := by
      simpa [idxTree0, Spec.digestTree, hhDiv] using Nat.mod_lt _ (Nat.two_pow_pos (p.h - p.hp))
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) htreeBits)
  have hidxLeaf0_lt : idxLeaf0 < 2 ^ p.hp := by
    simpa [idxLeaf0, Spec.digestLeaf, hhDiv] using Nat.mod_lt _ (Nat.two_pow_pos p.hp)
  let pkSeed := Spec.block p pk 0
  let pkRoot := Spec.block p pk 1
  let sigFors := (sig.drop p.n).take p.forsSigBytes
  let sigHt := sig.drop (p.n + p.forsSigBytes)
  let md := digest.take p.mdBytes
  have hpkSeed0 : readBytes mem IO_PK p.n = pkSeed := by
    have := readBytes_block (count := 2) (i := 0) hpkBytes (by decide)
    simpa using this
  have hpkRoot0 : readBytes mem (IO_PK + p.n) p.n = pkRoot := by
    have := readBytes_block (count := 2) (i := 1) hpkBytes (by decide)
    simpa using this
  have hpkSeedLen : pkSeed.length = p.n := by rw [← hpkSeed0, readBytes_len]
  have hpkRootLen : pkRoot.length = p.n := by rw [← hpkRoot0, readBytes_len]
  have hsigFors0 : readBytes mem (IO_SIG + p.n) p.forsSigBytes = sigFors :=
    readBytes_sub hsigBytes (by omega)
  have hsigForsLen : sigFors.length = p.forsSigBytes := by rw [← hsigFors0, readBytes_len]
  have hmd0 : readBytes mem ADDR_SLH_DIGEST p.mdBytes = md := by
    have := readBytes_sub (off := 0) (len := p.mdBytes) hdigBytes (by omega)
    simpa [md] using this
  have hmdLen : md.length = p.mdBytes := by rw [← hmd0, readBytes_len]
  -- Step: FN_FORS_PK_FROM_SIG
  obtain ⟨m1, hforsPkCall, hconst1, hfr1, hpkFors1⟩ :=
    Wasm.ProofSlhFors.fnForsPkFromSig_verified slhHashContract
      pid (IO_SIG + p.n) ADDR_SLH_DIGEST IO_PK 0 (BitVec.ofNat 64 idxTree0) idxLeaf0 ADDR_HT_ROOT
      hpid (by decide) (by omega)
      mem sigFors md pkSeed hconst
      hsigForsLen hsigFors0
      (by simp [ADDR_HASH_OUT, IO_SIG]; omega)
      (by simp [hp_eq, IO_SIG]; omega) (by simp [hp_eq, IO_SIG]; omega)
      (Or.inr (by simp [ADDR_FORS_IDX, IO_SIG]; omega))
      (Or.inr (by simp [ADDR_FORS_ROOTS, IO_SIG]; omega))
      (Or.inr (by simp [ADDR_CLIMB_NODE, IO_SIG]; omega))
      hmdLen hmd0 (by simp [hp_eq, ADDR_SLH_DIGEST]; omega) (by simp [hp_eq, ADDR_SLH_DIGEST]; omega)
      (Or.inl (by simp [hp_eq, ADDR_SLH_DIGEST, ADDR_FORS_IDX]; omega))
      hpkSeedLen hpkSeed0
      (by simp [ADDR_HASH_OUT, IO_PK])
      (by simp [hp_eq, IO_PK]; omega) (by simp [hp_eq, IO_PK]; omega)
      (Or.inr (by simp [ADDR_FORS_IDX, IO_PK]))
      (Or.inr (by simp [ADDR_FORS_ROOTS, IO_PK]))
      (Or.inr (by simp [ADDR_CLIMB_NODE, IO_PK]))
      (by simp [ADDR_HASH_OUT, ADDR_HT_ROOT])
      (by simp [hp_eq, ADDR_HT_ROOT]; omega) (by simp [hp_eq, ADDR_HT_ROOT]; omega)
  have hm1Sz : m1.size = 4 * 65536 := by rw [← hfr1.1, hmsz]
  let forsAdrs : Spec.Adrs :=
    { { Spec.Adrs.zero with tree := idxTree0 }.setTypeAndClear Spec.FORS_TREE with keypair := idxLeaf0 }
  have hforsAdrsEq :
      ({ layer := 0, tree := (BitVec.ofNat 64 idxTree0).toNat, typ := Spec.FORS_TREE,
         keypair := idxLeaf0, word2 := 0, word3 := 0 } : Spec.Adrs) = forsAdrs := by
    simp only [forsAdrs, Spec.Adrs.zero, Spec.Adrs.setTypeAndClear,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidxTree0_lt]
  rw [hp_eq, hforsAdrsEq] at hpkFors1
  let pkFors := Spec.forsPkFromSig p sigFors md pkSeed forsAdrs
  have hpkForsLen : pkFors.length = p.n := by
    dsimp only [pkFors]; rw [← hpkFors1, readBytes_len]
  have hpres_fpf : ∀ {ptr len}, IO_SIG ≤ ptr → readBytes m1 ptr len = readBytes mem ptr len := by
    intro ptr len hge
    apply readBytes_congr hfr1.1
    intro k hk1 _ p1 p2
    exact hfr1.2 k (Or.inr (Or.inr (Or.inr (by simp [ADDR_HASH_OUT, IO_SIG] at hge hk1 ⊢; omega))))
      (Or.inr (by simp [ADDR_FORS_IDX, IO_SIG] at hge hk1 ⊢; omega))
      (Or.inr (by simp [ADDR_FORS_ROOTS, IO_SIG] at hge hk1 ⊢; omega))
      (Or.inr (by simp [ADDR_CLIMB_NODE, IO_SIG] at hge hk1 ⊢; omega))
      (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, IO_SIG] at hge hk1 ⊢; omega)) p1 p2
  have hsig1 : readBytes m1 IO_SIG p.sigBytes = sig := (hpres_fpf (Nat.le_refl _)).trans hsigBytes
  have hpk1 : readBytes m1 IO_PK (2 * p.n) = pk := (hpres_fpf (by simp [IO_SIG, IO_PK])).trans hpkBytes
  have hsigAdd : BitVec.ofNat 32 IO_SIG + BitVec.ofNat 32 p.n = BitVec.ofNat 32 (IO_SIG + p.n) := bv32_add _ _
  have hfpfStep : Steps slhDsaModule { stack := [], locals := l8, mem := mem }
      [.localGet 0, .localGet 1, .localGet 4, .i32Add,
       u32 ADDR_SLH_DIGEST, .localGet 2,
       u32 0, .localGet 16, .localGet 11, u32 ADDR_HT_ROOT,
       .call FN_FORS_PK_FROM_SIG]
      .normal { stack := [], locals := l8, mem := m1 }
      (Wasm.ProofSlhFors.forsPkFromSigTrace slhHashContract pid (IO_SIG + p.n) ADDR_SLH_DIGEST IO_PK ADDR_HT_ROOT) := by
    apply step_localGet h0_8; apply step_localGet h1_8; apply step_localGet h4_8; apply step_i32Add; rw [hsigAdd]
    apply step_u32; apply step_localGet h2_8; apply step_u32
    apply step_localGet h16_8; apply step_localGet h11_8; apply step_u32
    exact hforsPkCall [] l8
  -- Hypertree verification loop over j = 0 .. p.d - 1
  let htVStep (st : Spec.Bytes × Nat × Nat) (j : Nat) : Spec.Bytes × Nat × Nat :=
    let (node, tree, leaf) := st
    let adrs := { Spec.Adrs.zero with layer := j, tree := tree }
    let s := (sigHt.drop (j * p.xmssSigBytes)).take p.xmssSigBytes
    (Spec.xmssPkFromSig p leaf s node pkSeed adrs, tree >>> p.hp, tree % 2 ^ p.hp)
  let htVState (k : Nat) := (List.range k).foldl htVStep (pkFors, idxTree0, idxLeaf0)
  let htBase := IO_SIG + p.n + p.forsSigBytes
  let HtVInv (k : Nat) (ls : Array Val) (m : Mem) : Prop :=
    let st := htVState k
    ls[0]? = some (.i32 (BitVec.ofNat 32 pid)) ∧
    ls[1]? = some (.i32 (BitVec.ofNat 32 IO_SIG)) ∧
    ls[2]? = some (.i32 (BitVec.ofNat 32 IO_PK)) ∧
    ls[4]? = some (.i32 (BitVec.ofNat 32 p.n)) ∧
    ls[5]? = some (.i32 (BitVec.ofNat 32 p.d)) ∧
    ls[6]? = some (.i32 (BitVec.ofNat 32 p.hp)) ∧
    ls[11]? = some (.i32 (BitVec.ofNat 32 st.2.2)) ∧
    ls[12]? = some (.i32 (BitVec.ofNat 32 p.forsSigBytes)) ∧
    ls[13]? = some (.i32 (BitVec.ofNat 32 p.xmssSigBytes)) ∧
    ls[14]? = some (.i32 (BitVec.ofNat 32 (2 ^ p.hp - 1))) ∧
    ls[16]? = some (.i64 (BitVec.ofNat 64 st.2.1)) ∧
    SlhConstantsOK m ∧
    m.size = 4 * 65536 ∧
    st.2.1 < 2 ^ 64 ∧
    st.2.2 < 2 ^ p.hp ∧
    st.1.length = p.n ∧
    readBytes m ADDR_HT_ROOT p.n = st.1 ∧
    readBytes m IO_SIG p.sigBytes = sig ∧
    readBytes m IO_PK (2 * p.n) = pk
  have hHtVInv0 : HtVInv 0 (l8.set! 10 (.i32 0#32)) m1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hconst1, hm1Sz, hidxTree0_lt, hidxLeaf0_lt, hpkForsLen, hpkFors1, hsig1, hpk1⟩
    · rw [getElem?_set!_ne (by decide)]; exact h0_8
    · rw [getElem?_set!_ne (by decide)]; exact h1_8
    · rw [getElem?_set!_ne (by decide)]; exact h2_8
    · rw [getElem?_set!_ne (by decide)]; exact h4_8
    · rw [getElem?_set!_ne (by decide)]; exact h5_8
    · rw [getElem?_set!_ne (by decide)]; exact h6_8
    · rw [getElem?_set!_ne (by decide)]; exact h11_8
    · rw [getElem?_set!_ne (by decide)]; exact h12_8
    · rw [getElem?_set!_ne (by decide)]; exact h13_8
    · rw [getElem?_set!_ne (by decide)]; exact h14_8
    · rw [getElem?_set!_ne (by decide)]; exact h16_8
  obtain ⟨l9, m2, hhtLoop, hl9Sz, _, hhtEnd⟩ :=
    steps_wasmFor_explicit (mod := slhDsaModule) (idx := 10) (n := p.d) (nLocals := 17)
      (stk := []) (by omega) (by decide)
      (fun j => Wasm.ProofSlhXmss.xmssPkFromSigTrace slhHashContract pid
        (htBase + j * p.xmssSigBytes) ADDR_HT_ROOT IO_PK ADDR_HT_ROOT (htVState j).1)
      HtVInv
      (fun _ _ ls m hinv _ => step_localGet hinv.2.2.2.2.1 (steps_nil _ _))
      (fun j hj ls m hinv hlsSz hlj => by
        rcases hinv with ⟨i0, i1, i2, i4, i5, i6, i11, i12, i13, i14, i16,
          hconstM, hmSzM, htreeLt, hleafLt, hnodeLen, hnodeBytes, hsigM, hpkM⟩
        let st := htVState j
        let sigPos := htBase + j * p.xmssSigBytes
        let s_j := (sigHt.drop (j * p.xmssSigBytes)).take p.xmssSigBytes
        have hsigPosHi : sigPos + p.xmssSigBytes ≤ IO_SIG + p.sigBytes := by
          have h1 : (j + 1) * p.xmssSigBytes ≤ p.d * p.xmssSigBytes :=
            Nat.mul_le_mul_right p.xmssSigBytes (by omega)
          simp only [sigPos, htBase, hsigEq]
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have hsjBytes : readBytes m sigPos p.xmssSigBytes = s_j := by
          have hsub := readBytes_sub (off := p.n + p.forsSigBytes + j * p.xmssSigBytes)
            (len := p.xmssSigBytes) hsigM (by
              have : (j + 1) * p.xmssSigBytes ≤ p.d * p.xmssSigBytes :=
                Nat.mul_le_mul_right p.xmssSigBytes (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this
              omega)
          simpa [sigPos, htBase, s_j, sigHt, List.drop_drop, Nat.add_assoc] using hsub
        have hsjLen : s_j.length = p.xmssSigBytes := by rw [← hsjBytes, readBytes_len]
        have hpkSeedM : readBytes m IO_PK p.n = pkSeed := by
          have := readBytes_block (count := 2) (i := 0) hpkM (by decide)
          simpa using this
        have hxmssEnd : Wasm.ProofSlhXmss.XMSS_SCRATCH_END = 30208 := by decide
        have hclimbEnd : Wasm.ProofSlhXmss.CLIMB_SCRATCH_END = 28960 := by decide
        have hleaf32 : st.2.2 < 2 ^ 32 := by
          have : st.2.2 < 2 ^ p.hp := hleafLt; omega
        obtain ⟨m', hxmssCall, hconstM', hfrM', hnodeNext⟩ :=
          Wasm.ProofSlhXmss.fnXmssPkFromSig_verified slhHashContract
            pid st.2.2 sigPos ADDR_HT_ROOT IO_PK j (BitVec.ofNat 64 st.2.1) ADDR_HT_ROOT
            m s_j st.1 pkSeed hpid hconstM hleaf32 (by omega)
            (by rw [hclimbEnd]; simp [sigPos, htBase, IO_SIG]; omega)
            (by simp [hp_eq, IO_SIG] at hsigPosHi ⊢; omega) (by simp [hp_eq, IO_SIG] at hsigPosHi ⊢; omega)
            (by simp [Wasm.ProofSlhWots.WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HT_ROOT])
            (by simp [hp_eq, ADDR_HT_ROOT]; omega) (by simp [hp_eq, ADDR_HT_ROOT]; omega)
            (by rw [hclimbEnd]; simp [IO_PK])
            (by simp [hp_eq, IO_PK]; omega) (by simp [hp_eq, IO_PK]; omega)
            (by simp [Wasm.ProofSlhWots.WOTS_SCRATCH_END, ADDR_WOTS_CHAIN, ADDR_HT_ROOT])
            (by simp [hp_eq, ADDR_HT_ROOT]; omega) (by simp [hp_eq, ADDR_HT_ROOT]; omega)
            hsjLen hsjBytes hnodeLen hnodeBytes hpkSeedLen hpkSeedM
        have hmSzM' : m'.size = 4 * 65536 := by rw [← hfrM'.size_eq, hmSzM]
        have htreeToNat : (BitVec.ofNat 64 st.2.1).toNat = st.2.1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htreeLt]
        have hadrsEq : Wasm.ProofSlhXmss.layerTreeAdrs j (BitVec.ofNat 64 st.2.1).toNat =
            { Spec.Adrs.zero with layer := j, tree := st.2.1 } := by
          simp [Wasm.ProofSlhXmss.layerTreeAdrs, htreeToNat]
        rw [hp_eq, hadrsEq] at hnodeNext
        have hstNext : htVState (j + 1) = htVStep st j := by
          simp [htVState, st, List.range_succ, List.foldl_append]
        have hnextTreeLt : st.2.1 >>> p.hp < 2 ^ 64 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) htreeLt
        have hnextLeafLt : st.2.1 % 2 ^ p.hp < 2 ^ p.hp := Nat.mod_lt _ (Nat.two_pow_pos p.hp)
        have hsigPosBV :
            BitVec.ofNat 32 IO_SIG + BitVec.ofNat 32 p.n + BitVec.ofNat 32 p.forsSigBytes +
              BitVec.ofNat 32 j * BitVec.ofNat 32 p.xmssSigBytes = BitVec.ofNat 32 sigPos := by
          rw [bv32_add, bv32_add, bv32_mul, bv32_add]
        let ls1 := ls.set! 11 (.i32 (BitVec.ofNat 32 (st.2.1 % 2 ^ p.hp)))
        let ls2 := ls1.set! 16 (.i64 (BitVec.ofNat 64 (st.2.1 >>> p.hp)))
        have hstepBody : Steps slhDsaModule { stack := [], locals := ls, mem := m }
            [.localGet 0, .localGet 11,
             .localGet 1, .localGet 4, .i32Add, .localGet 12, .i32Add,
             .localGet 10, .localGet 13, .i32Mul, .i32Add,
             u32 ADDR_HT_ROOT, .localGet 2,
             .localGet 10, .localGet 16, u32 ADDR_HT_ROOT,
             .call FN_XMSS_PK_FROM_SIG,
             .localGet 16, .i32WrapI64, .localGet 14, .i32And, .localSet 11,
             .localGet 16, .localGet 6, .i64ExtendI32U, .i64ShrU, .localSet 16]
            .normal { stack := [], locals := ls2, mem := m' }
            (Wasm.ProofSlhXmss.xmssPkFromSigTrace slhHashContract pid sigPos ADDR_HT_ROOT IO_PK ADDR_HT_ROOT st.1) := by
          have hc : Steps slhDsaModule { stack := [], locals := ls, mem := m }
              [.localGet 0, .localGet 11,
               .localGet 1, .localGet 4, .i32Add, .localGet 12, .i32Add,
               .localGet 10, .localGet 13, .i32Mul, .i32Add,
               u32 ADDR_HT_ROOT, .localGet 2,
               .localGet 10, .localGet 16, u32 ADDR_HT_ROOT,
               .call FN_XMSS_PK_FROM_SIG]
              .normal { stack := [], locals := ls, mem := m' }
              (Wasm.ProofSlhXmss.xmssPkFromSigTrace slhHashContract pid sigPos ADDR_HT_ROOT IO_PK ADDR_HT_ROOT st.1) := by
            apply step_localGet i0; apply step_localGet i11
            apply step_localGet i1; apply step_localGet i4; apply step_i32Add
            apply step_localGet i12; apply step_i32Add
            apply step_localGet hlj; apply step_localGet i13; apply step_i32Mul; apply step_i32Add
            rw [hsigPosBV]
            apply step_u32; apply step_localGet i2; apply step_localGet hlj
            apply step_localGet i16; apply step_u32
            exact hxmssCall [] ls
          have hupd : Steps slhDsaModule { stack := [], locals := ls, mem := m' }
              [.localGet 16, .i32WrapI64, .localGet 14, .i32And, .localSet 11,
               .localGet 16, .localGet 6, .i64ExtendI32U, .i64ShrU, .localSet 16]
              .normal { stack := [], locals := ls2, mem := m' } [] := by
            apply step_localGet i16; apply step_i32WrapI64; apply step_localGet i14; apply step_i32And
            rw [bv64_wrap_and_mask st.2.1 p.hp]; apply step_localSet (by omega)
            have i16' : ls1[16]? = some (.i64 (BitVec.ofNat 64 st.2.1)) := by
              simp only [ls1]; rw [getElem?_set!_ne (by decide)]; exact i16
            have i6' : ls1[6]? = some (.i32 (BitVec.ofNat 32 p.hp)) := by
              simp only [ls1]; rw [getElem?_set!_ne (by decide)]; exact i6
            apply step_localGet i16'; apply step_localGet i6'; apply step_i64ExtendI32U; apply step_i64ShrU
            rw [bv64_shr_hp st.2.1 p.hp htreeLt (by omega)]; apply step_localSet (by simp [ls1, hlsSz])
            exact steps_nil _ _
          exact steps_append_right0 hc hupd
        refine ⟨ls2, m', hstepBody, by simp [ls2, ls1, hlsSz],
          by simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hlj, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hconstM', hmSzM', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i0
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i1
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i2
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i4
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i5
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i6
        · rw [hstNext]; simp only [htVStep, ls2, ls1]
          rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_eq (by omega)]
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i12
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i13
        · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact i14
        · rw [hstNext]; simp only [htVStep, ls2, ls1]
          rw [getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [hlsSz])]
        · rw [hstNext]; exact hnextTreeLt
        · rw [hstNext]; exact hnextLeafLt
        · rw [hstNext]; dsimp only [htVStep]; rw [← hnodeNext, readBytes_len]
        · rw [hstNext]; exact hnodeNext
        · rw [readBytes_frame2 hfrM'
            (Or.inr (by rw [hxmssEnd]; simp [IO_SIG]))
            (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, IO_SIG]; omega)), hsigM]
        · rw [readBytes_frame2 hfrM'
            (Or.inr (by rw [hxmssEnd]; simp [IO_PK]))
            (Or.inr (by simp [hp_eq, ADDR_HT_ROOT, IO_PK]; omega)), hpkM])
      hl8Sz hHtVInv0
  rcases hhtEnd with ⟨_, _, e2, e4, _, _, _, _, _, _, _, hconst2, hm2Sz, _, _, hfinalNodeLen, hfinalNodeBytes, _, hpk2⟩
  -- Call FN_BYTES_EQUAL_CORE to compare final node against pkRoot
  have hpkRoot2 : readBytes m2 (IO_PK + p.n) p.n = pkRoot := by
    have := readBytes_block (count := 2) (i := 1) hpk2 (by decide)
    simpa using this
  let finalNode := (htVState p.d).1
  obtain ⟨trEq, hbeCall⟩ := slh_bytes_equal_core hfinalNodeLen hpkRootLen
    (by simp [ADDR_HT_ROOT]; omega) (by simp [IO_PK]; omega)
    (by simp [ADDR_HT_ROOT]; omega) (by simp [IO_PK]; omega)
    hfinalNodeBytes hpkRoot2
  have hspecEq : (finalNode == pkRoot) = Spec.slhVerifyInternal p fullMsg sig pk := by
    simp only [Spec.slhVerifyInternal, hsigLen, ne_eq, not_true_eq_false, ↓reduceIte,
      Spec.htVerify, finalNode, htVState, htVStep,
      pkSeed, pkRoot, sigFors, sigHt, digest, md, idxTree0, idxLeaf0, forsAdrs, pkFors]
  let resVal : BitVec 32 := if Spec.slhVerifyInternal p fullMsg sig pk then 1#32 else 0#32
  have hpkAdd : BitVec.ofNat 32 IO_PK + BitVec.ofNat 32 p.n = BitVec.ofNat 32 (IO_PK + p.n) := bv32_add _ _
  let l10 := l9.set! 15 (.i32 resVal)
  have hbeStep : Steps slhDsaModule { stack := [], locals := l9, mem := m2 }
      [u32 ADDR_HT_ROOT, .localGet 4,
       .localGet 2, .localGet 4, .i32Add, .localGet 4,
       .call FN_BYTES_EQUAL_CORE, .localSet 15]
      .normal { stack := [], locals := l10, mem := m2 } trEq := by
    have hc : Steps slhDsaModule { stack := [], locals := l9, mem := m2 }
        [u32 ADDR_HT_ROOT, .localGet 4,
         .localGet 2, .localGet 4, .i32Add, .localGet 4,
         .call FN_BYTES_EQUAL_CORE]
        .normal { stack := [.i32 resVal], locals := l9, mem := m2 } trEq := by
      apply step_u32; apply step_localGet e4; apply step_localGet e2; apply step_localGet e4
      apply step_i32Add; rw [hpkAdd]; apply step_localGet e4
      have hbe := hbeCall [] l9
      rw [hspecEq] at hbe
      exact hbe
    have hs : Steps slhDsaModule { stack := [.i32 resVal], locals := l9, mem := m2 }
        [.localSet 15] .normal { stack := [], locals := l10, mem := m2 } [] := by
      apply step_localSet (by omega); exact steps_nil _ _
    exact steps_append_right0 hc hs
  -- Zero scratch & return eq
  obtain ⟨m3, hzero, hsz3, hfr3, hscratch3⟩ :=
    steps_zeroScratchFull (mod := slhDsaModule) (stk := []) (locs := l10) (mem := m2)
      (by simp [IO_BASE]; omega)
  have hconst3 : SlhConstantsOK m3 := hconst2.preserve hfr3 (Nat.le_refl _)
  have hm3Sz : m3.size = 4 * 65536 := by omega
  have hl10_15 : l10[15]? = some (.i32 resVal) := by
    simp only [l10]; rw [getElem?_set!_eq (by omega)]
  have hretStep : Steps slhDsaModule { stack := [], locals := l10, mem := m3 }
      [.localGet 15] .normal { stack := [.i32 resVal], locals := l10, mem := m3 } [] :=
    step_localGet hl10_15 (steps_nil _ _)
  let trTotal : List WasmLeak :=
    ([.load (base + P_OFF_N) 4, .load (base + P_OFF_D) 4, .load (base + P_OFF_HP) 4,
      .load (base + P_OFF_FORS_SIG_BYTES) 4, .load (base + P_OFF_XMSS_SIG_BYTES) 4,
      .load (base + P_OFF_LEAF_MASK) 4] ++
     parseDigestIndicesTrace pid ++
     Wasm.ProofSlhFors.forsPkFromSigTrace slhHashContract pid (IO_SIG + p.n) ADDR_SLH_DIGEST IO_PK ADDR_HT_ROOT ++
     wasmForTrace p.d (fun j =>
       Wasm.ProofSlhXmss.xmssPkFromSigTrace slhHashContract pid
         (htBase + j * p.xmssSigBytes) ADDR_HT_ROOT IO_PK ADDR_HT_ROOT (htVState j).1) ++
     trEq ++ [.fill FULL_SCRATCH_BASE FULL_SCRATCH_LEN])
  have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      fnSlhVerifyFinish.body .normal { stack := [.i32 resVal], locals := l10, mem := m3 } trTotal := by
    have h1 := steps_append_right0
      (steps_append (steps_append (steps_append (steps_append (steps_append hpre hparse) hfpfStep) hhtLoop) hbeStep) hzero)
      hretStep
    simpa [fnSlhVerifyFinish, trTotal, List.append_assoc] using h1
  have hrun : RunsExport slhDsaModule "slh_verify_finish" args mem [.i32 resVal] m3 trTotal :=
    runsExport_of_steps lookupExport_verify_finish fnSlhVerifyFinish_lookup
      (by simp [args, fnSlhVerifyFinish, checkArgTypes, checkValType]) (Or.inl rfl)
      hbody rfl (by simp [fnSlhVerifyFinish, checkArgTypes, checkValType])
  exact ⟨m3, trTotal, hrun, hconst3, hm3Sz, hscratch3⟩

end Wasm.ProofSlhCore
