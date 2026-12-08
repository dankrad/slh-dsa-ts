import Wasm.SlhRules
import Wasm.ProofStreamSha256
import Wasm.ProofStreamSha512
import Wasm.ProofStreamShake
import Wasm.ProofSlhBase

/-!
# Verification of SLH-DSA Streaming & Scratch-Wipe Wasm Functions

Proves functional correctness, constant-time `WasmLeak` traces, `SlhConstantsOK`
preservation, and memory framing for the 6 streaming and scratch-wipe Wasm exports
in `Wasm.SlhDsaModule`:

- `slh_prfmsg_init`   (FN 34)
- `slh_stream_update` (FN 35)
- `slh_prfmsg_final`  (FN 36)
- `slh_hmsg_init`     (FN 37)
- `slh_hmsg_final`    (FN 38)
- `slh_zero_scratch`  (FN 41)

Zero `sorry`, zero custom axioms.
-/

namespace Wasm.ProofSlhStream

open Wasm Wasm.Rules Wasm.ProofHelpers Wasm.PrimitivesModule Wasm.SlhDsaModule Wasm.SlhRules
open Wasm.ProofStreamSha256 Wasm.ProofStreamSha512 Wasm.ProofStreamShake

/-! ## 1. Memory, Framing, List & Parameter Helpers -/

theorem memEqOutside_widen {m1 m2 : Mem} {lo hi lo' hi' : Nat}
    (h : MemEqOutside m1 m2 lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    MemEqOutside m1 m2 lo' hi' :=
  ⟨h.1, fun i hi => h.2 i (by omega)⟩

theorem memEqOutside2_widen {m1 m2 : Mem} {lo1 hi1 lo2 hi2 lo' hi' : Nat}
    (h : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (h1 : lo' ≤ lo1) (h2 : hi1 ≤ hi') (h3 : lo' ≤ lo2) (h4 : hi2 ≤ hi') :
    MemEqOutside m1 m2 lo' hi' :=
  ⟨h.1, fun i hi => h.2 i (by omega) (by omega)⟩

theorem memEqOutside_trans_same {m1 m2 m3 : Mem} {lo hi : Nat}
    (h1 : MemEqOutside m1 m2 lo hi) (h2 : MemEqOutside m2 m3 lo hi) :
    MemEqOutside m1 m3 lo hi :=
  ⟨h1.1.trans h2.1, fun i hi hm1 hm3 =>
    (h1.2 i hi hm1 (h1.1 ▸ hm1)).trans (h2.2 i hi (h1.1 ▸ hm1) hm3)⟩

theorem memEqOutside2_refl (m : Mem) (lo1 hi1 lo2 hi2 : Nat) :
    MemEqOutside2 m m lo1 hi1 lo2 hi2 :=
  ⟨rfl, fun _ _ _ _ _ => rfl⟩

theorem readBytes_append_split (m : Mem) (ptr a b : Nat) :
    readBytes m ptr (a + b) = readBytes m ptr a ++ readBytes m (ptr + a) b := by
  simp only [readBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Function.comp, Nat.add_assoc]

theorem readBytes_take_eq (m : Mem) (ptr len k : Nat) (hk : k ≤ len) :
    (readBytes m ptr len).take k = readBytes m ptr k := by
  have hsplit : readBytes m ptr len = readBytes m ptr k ++ readBytes m (ptr + k) (len - k) := by
    have : len = k + (len - k) := by omega
    rw [← readBytes_append_split, ← this]
  rw [hsplit]
  have hlen : (readBytes m ptr k).length = k := by simp [readBytes]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem readBytes_drop_take_eq (m : Mem) (ptr total off len : Nat) (h : off + len ≤ total) :
    ((readBytes m ptr total).drop off).take len = readBytes m (ptr + off) len := by
  have h1 : readBytes m ptr total = readBytes m ptr off ++ readBytes m (ptr + off) (total - off) := by
    have : total = off + (total - off) := by omega
    rw [← readBytes_append_split, ← this]
  rw [h1]
  have hlen : (readBytes m ptr off).length = off := by simp [readBytes]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  exact readBytes_take_eq m (ptr + off) (total - off) len (by omega)

theorem readBytes_block (m : Mem) (p : Spec.Params) (ptr total idx : Nat)
    (h : (idx + 1) * p.n ≤ total) :
    Spec.block p (readBytes m ptr total) idx = readBytes m (ptr + idx * p.n) p.n := by
  simp only [Spec.block]
  exact readBytes_drop_take_eq m ptr total (idx * p.n) p.n (by
    have : (idx + 1) * p.n = idx * p.n + p.n := by rw [Nat.add_mul, Nat.one_mul]
    omega)

theorem memStore8_ok {m : Mem} {addr : Nat} {v : BitVec 8} (h : addr < m.size) :
    ∃ m', memStore8 m addr v = .ok m' ∧
      m'.size = m.size ∧
      MemEqOutside m m' addr (addr + 1) ∧
      memLoad8 m' addr = .ok v := by
  refine ⟨m.set addr v h, ?_, ?_, ?_, ?_⟩
  · simp [memStore8, h]
  · simp
  · refine ⟨by simp, fun i hi h1 h2 => ?_⟩
    have hne : addr ≠ i := by omega
    simp [Array.getElem_set, hne]
  · simp [memLoad8, h]

theorem paramOfId_stream_props {pid : Nat} (hpid : pid < 12) :
    let p := paramOfId pid
    (p.n = 16 ∨ p.n = 24 ∨ p.n = 32) ∧
    1 ≤ p.m ∧ p.m ≤ 49 ∧
    p.sigBytes ≤ 49856 ∧
    (familyBit p = 0 ∨ familyBit p = 1) ∧
    (p.family = .shake ↔ familyBit p = 1) ∧
    (p.family = .sha2 ↔ familyBit p = 0) := by
  have hcases : pid = 0 ∨ pid = 1 ∨ pid = 2 ∨ pid = 3 ∨ pid = 4 ∨ pid = 5 ∨
                pid = 6 ∨ pid = 7 ∨ pid = 8 ∨ pid = 9 ∨ pid = 10 ∨ pid = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Context prefix `0x00 || ctxLen || ctx` when `useCtx ≠ 0`, or empty when `useCtx = 0`. -/
def ctxPrefix (useCtx : Nat) (ctx : Spec.Bytes) : Spec.Bytes :=
  if useCtx = 0 then [] else Spec.toByte 0 1 ++ Spec.toByte ctx.length 1 ++ ctx

theorem ctxPrefix_append_eq (useCtx : Nat) (ctx msg : Spec.Bytes) :
    ctxPrefix useCtx ctx ++ msg =
      if useCtx = 0 then msg else Spec.withContext msg ctx := by
  by_cases h : useCtx = 0 <;> simp [ctxPrefix, Spec.withContext, h, List.append_assoc]

theorem ctxPrefix_length (useCtx : Nat) (ctx : Spec.Bytes) :
    (ctxPrefix useCtx ctx).length = if useCtx = 0 then 0 else 2 + ctx.length := by
  by_cases h : useCtx = 0
  · simp [ctxPrefix, h]
  · simp [ctxPrefix, Spec.toByte, h]; omega

/-- HMAC padded key `(key || 0^(bsize - |key|)) XOR padByte`. -/
def hmacPad (bsize : Nat) (key : Spec.Bytes) (padByte : BitVec 8) : Spec.Bytes :=
  (key ++ List.replicate (bsize - key.length) 0#8).map (· ^^^ padByte)

theorem hmacPad_length (bsize : Nat) (key : Spec.Bytes) (padByte : BitVec 8)
    (hle : key.length ≤ bsize) :
    (hmacPad bsize key padByte).length = bsize := by
  simp [hmacPad]; omega

theorem hmacSha256_eq_pads {key msg : Spec.Bytes} (hle : key.length ≤ 64) :
    Spec.hmacSha256 key msg =
      Spec.sha256 (hmacPad 64 key 0x5c#8 ++ Spec.sha256 (hmacPad 64 key 0x36#8 ++ msg)) := by
  simp [Spec.hmacSha256, hmacPad, Nat.not_lt.mpr hle]

theorem hmacSha512_eq_pads {key msg : Spec.Bytes} (hle : key.length ≤ 128) :
    Spec.hmacSha512 key msg =
      Spec.sha512 (hmacPad 128 key 0x5c#8 ++ Spec.sha512 (hmacPad 128 key 0x36#8 ++ msg)) := by
  simp [Spec.hmacSha512, hmacPad, Nat.not_lt.mpr hle]

theorem bv32_eq_16_iff {n : Nat} (hn : n < 2 ^ 32) :
    ((if BitVec.ofNat 32 n == BitVec.ofNat 32 16 then 1#32 else 0#32) = 1#32 ∧ n = 16) ∨
    ((if BitVec.ofNat 32 n == BitVec.ofNat 32 16 then 1#32 else 0#32) = 0#32 ∧ n ≠ 16) := by
  by_cases h : n = 16
  · left; subst h; simp
  · right
    have hne : BitVec.ofNat 32 n ≠ BitVec.ofNat 32 16 := by
      intro heq
      have hval := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hval
      exact h hval
    simp [hne, h]

theorem slhDsaModule_export_prfmsg_init :
    lookupExport slhDsaModule "slh_prfmsg_init" = some FN_SLH_PRFMSG_INIT := rfl
theorem slhDsaModule_export_stream_update :
    lookupExport slhDsaModule "slh_stream_update" = some FN_SLH_STREAM_UPDATE := rfl
theorem slhDsaModule_export_prfmsg_final :
    lookupExport slhDsaModule "slh_prfmsg_final" = some FN_SLH_PRFMSG_FINAL := rfl
theorem slhDsaModule_export_hmsg_init :
    lookupExport slhDsaModule "slh_hmsg_init" = some FN_SLH_HMSG_INIT := rfl
theorem slhDsaModule_export_hmsg_final :
    lookupExport slhDsaModule "slh_hmsg_final" = some FN_SLH_HMSG_FINAL := rfl
theorem slhDsaModule_export_zero_scratch :
    lookupExport slhDsaModule "slh_zero_scratch" = some FN_SLH_ZERO_SCRATCH := rfl

theorem slhDsaModule_func_prfmsg_init :
    slhDsaModule.funcs[FN_SLH_PRFMSG_INIT]? = some fnSlhPrfmsgInit := rfl
theorem slhDsaModule_func_stream_update :
    slhDsaModule.funcs[FN_SLH_STREAM_UPDATE]? = some fnSlhStreamUpdate := rfl
theorem slhDsaModule_func_prfmsg_final :
    slhDsaModule.funcs[FN_SLH_PRFMSG_FINAL]? = some fnSlhPrfmsgFinal := rfl
theorem slhDsaModule_func_hmsg_init :
    slhDsaModule.funcs[FN_SLH_HMSG_INIT]? = some fnSlhHmsgInit := rfl
theorem slhDsaModule_func_hmsg_final :
    slhDsaModule.funcs[FN_SLH_HMSG_FINAL]? = some fnSlhHmsgFinal := rfl
theorem slhDsaModule_func_zero_scratch :
    slhDsaModule.funcs[FN_SLH_ZERO_SCRATCH]? = some fnSlhZeroScratch := rfl

/-! ## 2. Stream & Output Invariants (Matching `SlhDsaWasmContract`) -/

/-- Memory invariant during `PRF_msg` streaming after absorbing `acc`. -/
def StreamPrfInv (pid : Nat) (sk rand ctx : Spec.Bytes) (useCtx : Nat) (acc : Spec.Bytes)
    (m : Mem) : Prop :=
  let p := paramOfId pid
  let skPrf := Spec.block p sk 1
  let fullAcc := ctxPrefix useCtx ctx ++ acc
  sk.length = 4 * p.n ∧
  rand.length = p.n ∧
  match p.family with
  | .shake =>
    Shake256StreamState m (skPrf ++ rand ++ fullAcc)
  | .sha2 =>
    if p.n = 16 then
      Sha256StreamState m (hmacPad 64 skPrf 0x36#8 ++ rand ++ fullAcc) ∧
      readBytes m ADDR_STR_HMAC_OPAD 64 = hmacPad 64 skPrf 0x5c#8
    else
      Sha512StreamState m (hmacPad 128 skPrf 0x36#8 ++ rand ++ fullAcc) ∧
      readBytes m ADDR_STR_HMAC_OPAD 128 = hmacPad 128 skPrf 0x5c#8

/-- Memory invariant after `slh_prfmsg_final`: `ADDR_SLH_R` holds `r`. -/
def PrfDoneInv (pid : Nat) (r : Spec.Bytes) (m : Mem) : Prop :=
  readBytes m ADDR_SLH_R (paramOfId pid).n = r

/-- Memory invariant during `H_msg` streaming after absorbing `acc`. -/
def StreamHmsgInv (pid : Nat) (r pkSeed pkRoot ctx : Spec.Bytes) (useCtx : Nat)
    (acc : Spec.Bytes) (m : Mem) : Prop :=
  let p := paramOfId pid
  let fullAcc := ctxPrefix useCtx ctx ++ acc
  r.length = p.n ∧
  pkSeed.length = p.n ∧
  pkRoot.length = p.n ∧
  readBytes m ADDR_SLH_R p.n = r ∧
  readBytes m ADDR_STR_MGF_SEED (2 * p.n) = r ++ pkSeed ∧
  match p.family with
  | .shake =>
    Shake256StreamState m (r ++ pkSeed ++ pkRoot ++ fullAcc)
  | .sha2 =>
    if p.n = 16 then
      Sha256StreamState m (r ++ pkSeed ++ pkRoot ++ fullAcc)
    else
      Sha512StreamState m (r ++ pkSeed ++ pkRoot ++ fullAcc)

/-- Memory invariant after `slh_hmsg_final`: `ADDR_SLH_R` holds `r` and `ADDR_SLH_DIGEST` holds `digest`. -/
def HmsgDoneInv (pid : Nat) (r digest : Spec.Bytes) (m : Mem) : Prop :=
  readBytes m ADDR_SLH_R (paramOfId pid).n = r ∧
  readBytes m ADDR_SLH_DIGEST (paramOfId pid).m = digest

theorem streamPrfInv_frame {pid : Nat} (hpid : pid < 12)
    {sk rand ctx : Spec.Bytes} {useCtx : Nat} {acc : Spec.Bytes} {m m' : Mem}
    (hinv : StreamPrfInv pid sk rand ctx useCtx acc m)
    (hfr : MemEqOutside m m' IO_BASE m.size) :
    StreamPrfInv pid sk rand ctx useCtx acc m' := by
  have _ := paramOfId_stream_props hpid
  simp only [StreamPrfInv] at hinv ⊢
  rcases hinv with ⟨hsk, hrand, hst⟩
  refine ⟨hsk, hrand, ?_⟩
  cases hfam : (paramOfId pid).family with
  | shake =>
    rw [hfam] at hst
    exact hst.preserve hfr (by simp [FULL_SCRATCH_BASE, IO_BASE])
      (Or.inr (by simp [ADDR_STR_KECCAK_POS, IO_BASE]))
  | sha2 =>
    rw [hfam] at hst
    by_cases hn : (paramOfId pid).n = 16
    · simp only [hn, ↓reduceIte] at hst ⊢
      refine ⟨hst.1.frame hfr (by simp [FULL_SCRATCH_BASE, IO_BASE]) (Or.inr (by simp [IO_BASE])), ?_⟩
      rw [readBytes_frame hfr (Or.inl (by simp [ADDR_STR_HMAC_OPAD, IO_BASE])), hst.2]
    · simp only [hn, ↓reduceIte] at hst ⊢
      refine ⟨hst.1.frame hfr (by simp [FULL_SCRATCH_BASE, IO_BASE]) (Or.inr (by simp [IO_BASE])), ?_⟩
      rw [readBytes_frame hfr (Or.inl (by simp [ADDR_STR_HMAC_OPAD, IO_BASE])), hst.2]

theorem prfDoneInv_frame {pid : Nat} (hpid : pid < 12)
    {r : Spec.Bytes} {m m' : Mem}
    (hinv : PrfDoneInv pid r m)
    (hfr : MemEqOutside m m' IO_BASE m.size) :
    PrfDoneInv pid r m' := by
  have hprops := paramOfId_stream_props hpid
  simp only [PrfDoneInv] at hinv ⊢
  rw [readBytes_frame hfr (Or.inl (by simp [ADDR_SLH_R, IO_BASE]; omega)), hinv]

theorem streamHmsgInv_frame {pid : Nat} (hpid : pid < 12)
    {r pkSeed pkRoot ctx : Spec.Bytes} {useCtx : Nat} {acc : Spec.Bytes} {m m' : Mem}
    (hinv : StreamHmsgInv pid r pkSeed pkRoot ctx useCtx acc m)
    (hfr : MemEqOutside m m' IO_BASE m.size) :
    StreamHmsgInv pid r pkSeed pkRoot ctx useCtx acc m' := by
  have hprops := paramOfId_stream_props hpid
  simp only [StreamHmsgInv] at hinv ⊢
  rcases hinv with ⟨hr, hps, hpr, hrbR, hrbSeed, hst⟩
  refine ⟨hr, hps, hpr, ?_, ?_, ?_⟩
  · rw [readBytes_frame hfr (Or.inl (by simp [ADDR_SLH_R, IO_BASE]; omega)), hrbR]
  · rw [readBytes_frame hfr (Or.inl (by simp [ADDR_STR_MGF_SEED, IO_BASE]; omega)), hrbSeed]
  · cases hfam : (paramOfId pid).family with
    | shake =>
      rw [hfam] at hst
      exact hst.preserve hfr (by simp [FULL_SCRATCH_BASE, IO_BASE])
        (Or.inr (by simp [ADDR_STR_KECCAK_POS, IO_BASE]))
    | sha2 =>
      rw [hfam] at hst
      by_cases hn : (paramOfId pid).n = 16
      · simp only [hn, ↓reduceIte] at hst ⊢
        exact hst.frame hfr (by simp [FULL_SCRATCH_BASE, IO_BASE]) (Or.inr (by simp [IO_BASE]))
      · simp only [hn, ↓reduceIte] at hst ⊢
        exact hst.frame hfr (by simp [FULL_SCRATCH_BASE, IO_BASE]) (Or.inr (by simp [IO_BASE]))

theorem hmsgDoneInv_frame {pid : Nat} (hpid : pid < 12)
    {r digest : Spec.Bytes} {m m' : Mem}
    (hinv : HmsgDoneInv pid r digest m)
    (hfr : MemEqOutside m m' IO_BASE m.size) :
    HmsgDoneInv pid r digest m' := by
  have hprops := paramOfId_stream_props hpid
  simp only [HmsgDoneInv] at hinv ⊢
  refine ⟨?_, ?_⟩
  · rw [readBytes_frame hfr (Or.inl (by simp [ADDR_SLH_R, IO_BASE]; omega)), hinv.1]
  · rw [readBytes_frame hfr (Or.inl (by simp [ADDR_SLH_DIGEST, IO_BASE]; omega)), hinv.2]

/-! ## 3. Shared Context-Prefix Stream Update Helpers -/

def ctxUpdateInstrs (useCtxLoc ctxPtrLoc ctxLenLoc fnUpdate : Nat) : List Instr :=
  [.localGet useCtxLoc, .ifElse [
    u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
    u32 (ADDR_STR_TMP + 1), .localGet ctxLenLoc, .i32Store8 0,
    u32 ADDR_STR_TMP, u32 2, .call fnUpdate,
    .localGet ctxPtrLoc, .localGet ctxLenLoc, .call fnUpdate
  ] []]

def ctxUpdateTraceShake (accLen ctxPtr ctxLen useCtx : Nat) : List WasmLeak :=
  if useCtx = 0 then [.br false]
  else
    [.br true, .store ADDR_STR_TMP 1, .store (ADDR_STR_TMP + 1) 1] ++
    shake256StreamUpdateTrace (accLen % 136) ADDR_STR_TMP 2 ++
    shake256StreamUpdateTrace ((accLen + 2) % 136) ctxPtr ctxLen

def ctxUpdateTraceSha256 (accLen ctxPtr ctxLen useCtx : Nat) : List WasmLeak :=
  if useCtx = 0 then [.br false]
  else
    [.br true, .store ADDR_STR_TMP 1, .store (ADDR_STR_TMP + 1) 1] ++
    sha256StreamUpdateTrace (accLen % 64) ADDR_STR_TMP 2 ++
    sha256StreamUpdateTrace ((accLen + 2) % 64) ctxPtr ctxLen

def ctxUpdateTraceSha512 (accLen ctxPtr ctxLen useCtx : Nat) : List WasmLeak :=
  if useCtx = 0 then [.br false]
  else
    [.br true, .store ADDR_STR_TMP 1, .store (ADDR_STR_TMP + 1) 1] ++
    sha512StreamUpdateTrace (accLen % 128) ADDR_STR_TMP 2 ++
    sha512StreamUpdateTrace ((accLen + 2) % 128) ctxPtr ctxLen

private theorem storeCtxHdr_ok {mem : Mem} {ctxLen : Nat} (hsz : mem.size = 4 * 65536) :
    ∃ m2,
      (∀ {stk locs ctxLenLoc}, locs[ctxLenLoc]? = some (.i32 (BitVec.ofNat 32 ctxLen)) →
        Steps slhDsaModule { stack := stk, locals := locs, mem := mem }
          [u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
           u32 (ADDR_STR_TMP + 1), .localGet ctxLenLoc, .i32Store8 0]
          .normal { stack := stk, locals := locs, mem := m2 }
          [.store ADDR_STR_TMP 1, .store (ADDR_STR_TMP + 1) 1]) ∧
      m2.size = 4 * 65536 ∧
      MemEqOutside mem m2 ADDR_STR_TMP (ADDR_STR_TMP + 2) ∧
      readBytes m2 ADDR_STR_TMP 2 = Spec.toByte 0 1 ++ Spec.toByte ctxLen 1 := by
  obtain ⟨m1, hs1, hsz1, hfr1, hld1⟩ := memStore8_ok (m := mem) (addr := ADDR_STR_TMP) (v := 0#8)
    (by simp [ADDR_STR_TMP]; omega)
  obtain ⟨m2, hs2, hsz2, hfr2, hld2⟩ := memStore8_ok (m := m1) (addr := ADDR_STR_TMP + 1)
    (v := BitVec.ofNat 8 ctxLen) (by simp [ADDR_STR_TMP]; omega)
  have hfr12 : MemEqOutside mem m2 ADDR_STR_TMP (ADDR_STR_TMP + 2) :=
    memEqOutside_trans_same (memEqOutside_widen hfr1 (by omega) (by omega))
      (memEqOutside_widen hfr2 (by omega) (by omega))
  have hrbTmp : readBytes m2 ADDR_STR_TMP 2 = Spec.toByte 0 1 ++ Spec.toByte ctxLen 1 := by
    have hlen2 : (Spec.toByte 0 1 ++ Spec.toByte ctxLen 1).length = 2 := by simp [Spec.toByte]
    rw [← hlen2]
    apply readBytes_eq_of_memLoad8
    intro j hj
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · simp only [Nat.add_zero]
      have hlt1 : ADDR_STR_TMP < m1.size := by simp [ADDR_STR_TMP]; omega
      have hlt2 : ADDR_STR_TMP < m2.size := by omega
      have heq := hfr2.2 ADDR_STR_TMP (Or.inl (by omega)) hlt1 hlt2
      simp only [memLoad8, hlt1, ↓reduceDIte] at hld1
      have hval : m2[ADDR_STR_TMP] = 0#8 := by rw [← heq]; exact Except.ok.inj hld1
      simp [memLoad8, hlt2, hval, Spec.toByte]
    · simp [hld2, Spec.toByte]
  refine ⟨m2, ?_, by omega, hfr12, hrbTmp⟩
  intro stk locs ctxLenLoc hlL
  have hst : Steps slhDsaModule { stack := stk, locals := locs, mem := mem }
      [u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
       u32 (ADDR_STR_TMP + 1), .localGet ctxLenLoc, .i32Store8 0]
      .normal { stack := stk, locals := locs, mem := m2 }
      [.store ((BitVec.ofNat 32 ADDR_STR_TMP).toNat + 0) 1,
       .store ((BitVec.ofNat 32 (ADDR_STR_TMP + 1)).toNat + 0) 1] := by
    apply step_u32; apply step_u32
    refine step_i32Store8 (off := 0) (by simpa [ADDR_STR_TMP] using hs1) ?_
    apply step_u32; apply step_localGet hlL
    have ht : (BitVec.ofNat 32 ctxLen).truncate 8 = BitVec.ofNat 8 ctxLen := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.toNat_ofNat]
    refine step_i32Store8 (off := 0) (by rw [ht]; simpa [ADDR_STR_TMP] using hs2) ?_
    exact steps_nil _ _
  simpa [ADDR_STR_TMP] using hst

theorem steps_ctxUpdate_shake {useCtxLoc ctxPtrLoc ctxLenLoc stk locs mem}
    {acc ctx : Spec.Bytes} {ctxPtr useCtx : Nat}
    (huse : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hlU : locs[useCtxLoc]? = some (.i32 (BitVec.ofNat 32 useCtx)))
    (hlP : locs[ctxPtrLoc]? = some (.i32 (BitVec.ofNat 32 ctxPtr)))
    (hlL : locs[ctxLenLoc]? = some (.i32 (BitVec.ofNat 32 ctx.length)))
    (hsz : mem.size = 4 * 65536)
    (hptrLo : 17216 ≤ ctxPtr) (hptrHi : ctxPtr + ctx.length ≤ mem.size)
    (hctx : useCtx = 1 → readBytes mem ctxPtr ctx.length = ctx)
    (hst : Shake256StreamState mem acc)
    (hlenAcc : acc.length + 2 + ctx.length < 2 ^ 58) :
    ∃ mem',
      Steps slhDsaModule { stack := stk, locals := locs, mem := mem }
        (ctxUpdateInstrs useCtxLoc ctxPtrLoc ctxLenLoc FN_SHAKE256_STREAM_UPDATE)
        .normal { stack := stk, locals := locs, mem := mem' }
        (ctxUpdateTraceShake acc.length ctxPtr ctx.length useCtx) ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside2 mem mem' FULL_SCRATCH_BASE 16940 ADDR_STR_TMP (ADDR_STR_TMP + 2) ∧
      Shake256StreamState mem' (acc ++ ctxPrefix useCtx ctx) := by
  rcases huse with ⟨rfl, rfl⟩ | ⟨rfl, hctxLe⟩
  · refine ⟨mem, ?_, hsz, memEqOutside2_refl _ _ _ _ _, by simpa [ctxPrefix] using hst⟩
    simp only [ctxUpdateInstrs, ctxUpdateTraceShake, ↓reduceIte]
    apply step_localGet hlU
    exact steps_if_false_normal (steps_nil _ _)
  · obtain ⟨m2, hhdr, hsz2, hfr12, hrbTmp⟩ := storeCtxHdr_ok (ctxLen := ctx.length) hsz
    have hst2 : Shake256StreamState m2 acc :=
      hst.preserve hfr12 (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP])
        (Or.inr (by simp [ADDR_STR_KECCAK_POS, ADDR_STR_TMP]))
    obtain ⟨m3, hup1, hst3, hsz3, hfr3⟩ :=
      fnShake256StreamUpdate_verified ADDR_STR_TMP 2 m2 acc
        (Spec.toByte 0 1 ++ Spec.toByte ctx.length 1) hst2
        (by simp [ADDR_STR_TMP]; omega) (by simp [ADDR_STR_TMP])
        (Or.inr (by simp [ADDR_STR_TMP])) (Or.inr (by simp [ADDR_STR_KECCAK_POS, ADDR_STR_TMP]))
        (by omega) hrbTmp
    have hctx3 : readBytes m3 ctxPtr ctx.length = ctx := by
      rw [readBytes_frame2 hfr3 (Or.inr (by omega)) (Or.inr (by simp [ADDR_STR_KECCAK_POS]; omega)),
          readBytes_frame hfr12 (Or.inr (by simp [ADDR_STR_TMP]; omega)), hctx rfl]
    have hlen3 : (acc ++ (Spec.toByte 0 1 ++ Spec.toByte ctx.length 1)).length = acc.length + 2 := by
      simp [Spec.toByte]
    obtain ⟨m4, hup2, hst4, hsz4, hfr4⟩ :=
      fnShake256StreamUpdate_verified ctxPtr ctx.length m3
        (acc ++ (Spec.toByte 0 1 ++ Spec.toByte ctx.length 1)) ctx hst3
        (by omega) (by omega) (Or.inr (by omega))
        (Or.inr (by simp [ADDR_STR_KECCAK_POS]; omega))
        (by rw [hlen3]; omega) hctx3
    have hfrAll : MemEqOutside2 mem m4 FULL_SCRATCH_BASE 16940 ADDR_STR_TMP (ADDR_STR_TMP + 2) := by
      refine ⟨by omega, fun i hi1 hi2 hm0 hm4 => ?_⟩
      have hm2 : i < m2.size := by omega
      have hm3 : i < m3.size := by omega
      have ha := hfr12.2 i hi2 hm0 hm2
      have hb := hfr3.2 i (by simp [FULL_SCRATCH_BASE] at hi1 ⊢; omega)
        (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS] at hi1 ⊢; omega) hm2 hm3
      have hc := hfr4.2 i (by simp [FULL_SCRATCH_BASE] at hi1 ⊢; omega)
        (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A, ADDR_STR_KECCAK_POS] at hi1 ⊢; omega) hm3 hm4
      exact ha.trans (hb.trans hc)
    refine ⟨m4, ?_, by omega, hfrAll, ?_⟩
    · simp only [ctxUpdateInstrs, ctxUpdateTraceShake, Nat.one_ne_zero, ↓reduceIte]
      apply step_localGet hlU
      apply steps_if_true_normal (by decide)
      have hcall1 : Steps slhDsaModule { stack := stk, locals := locs, mem := m2 }
          [u32 ADDR_STR_TMP, u32 2, .call FN_SHAKE256_STREAM_UPDATE]
          .normal { stack := stk, locals := locs, mem := m3 }
          (shake256StreamUpdateTrace (acc.length % 136) ADDR_STR_TMP 2) := by
        apply step_u32; apply step_u32; exact hup1 stk locs
      have hcall2 : Steps slhDsaModule { stack := stk, locals := locs, mem := m3 }
          [.localGet ctxPtrLoc, .localGet ctxLenLoc, .call FN_SHAKE256_STREAM_UPDATE]
          .normal { stack := stk, locals := locs, mem := m4 }
          (shake256StreamUpdateTrace ((acc.length + 2) % 136) ctxPtr ctx.length) := by
        apply step_localGet hlP; apply step_localGet hlL
        simpa [hlen3] using hup2 stk locs
      simpa [List.append_assoc] using steps_append (steps_append (hhdr hlL) hcall1) hcall2
    · simpa [ctxPrefix, List.append_assoc] using hst4

theorem steps_ctxUpdate_sha256 {useCtxLoc ctxPtrLoc ctxLenLoc stk locs mem}
    {acc ctx : Spec.Bytes} {ctxPtr useCtx : Nat}
    (huse : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hlU : locs[useCtxLoc]? = some (.i32 (BitVec.ofNat 32 useCtx)))
    (hlP : locs[ctxPtrLoc]? = some (.i32 (BitVec.ofNat 32 ctxPtr)))
    (hlL : locs[ctxLenLoc]? = some (.i32 (BitVec.ofNat 32 ctx.length)))
    (hsz : mem.size = 4 * 65536)
    (hptrLo : 17216 ≤ ctxPtr) (hptrHi : ctxPtr + ctx.length ≤ mem.size)
    (hctx : useCtx = 1 → readBytes mem ctxPtr ctx.length = ctx)
    (hst : Sha256StreamState mem acc)
    (hlenAcc : acc.length + 2 + ctx.length < 2 ^ 58) :
    ∃ mem',
      Steps slhDsaModule { stack := stk, locals := locs, mem := mem }
        (ctxUpdateInstrs useCtxLoc ctxPtrLoc ctxLenLoc FN_SHA256_STREAM_UPDATE)
        .normal { stack := stk, locals := locs, mem := mem' }
        (ctxUpdateTraceSha256 acc.length ctxPtr ctx.length useCtx) ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside2 mem mem' FULL_SCRATCH_BASE 16496 ADDR_STR_TMP (ADDR_STR_TMP + 2) ∧
      Sha256StreamState mem' (acc ++ ctxPrefix useCtx ctx) := by
  rcases huse with ⟨rfl, rfl⟩ | ⟨rfl, hctxLe⟩
  · refine ⟨mem, ?_, hsz, memEqOutside2_refl _ _ _ _ _, by simpa [ctxPrefix] using hst⟩
    simp only [ctxUpdateInstrs, ctxUpdateTraceSha256, ↓reduceIte]
    apply step_localGet hlU
    exact steps_if_false_normal (steps_nil _ _)
  · obtain ⟨m2, hhdr, hsz2, hfr12, hrbTmp⟩ := storeCtxHdr_ok (ctxLen := ctx.length) hsz
    have hst2 : Sha256StreamState m2 acc :=
      hst.frame hfr12 (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP])
        (Or.inr (by simp [ADDR_STR_TMP]))
    obtain ⟨m3, hup1, hst3, hsz3, hfr3⟩ :=
      fnSha256StreamUpdate_verified ADDR_STR_TMP 2 (by simp [ADDR_STR_TMP])
        (Or.inr (by simp [ADDR_STR_TMP])) m2 acc (Spec.toByte 0 1 ++ Spec.toByte ctx.length 1)
        (by simp [ADDR_STR_TMP]; omega) (by omega) hrbTmp hst2
    have hctx3 : readBytes m3 ctxPtr ctx.length = ctx := by
      rw [readBytes_frame hfr3 (Or.inr (by omega)),
          readBytes_frame hfr12 (Or.inr (by simp [ADDR_STR_TMP]; omega)), hctx rfl]
    have hlen3 : (acc ++ (Spec.toByte 0 1 ++ Spec.toByte ctx.length 1)).length = acc.length + 2 := by
      simp [Spec.toByte]
    obtain ⟨m4, hup2, hst4, hsz4, hfr4⟩ :=
      fnSha256StreamUpdate_verified ctxPtr ctx.length (by omega) (Or.inr (by omega)) m3
        (acc ++ (Spec.toByte 0 1 ++ Spec.toByte ctx.length 1)) ctx
        (by omega) (by rw [hlen3]; omega) hctx3 hst3
    have hfrAll : MemEqOutside2 mem m4 FULL_SCRATCH_BASE 16496 ADDR_STR_TMP (ADDR_STR_TMP + 2) := by
      refine ⟨by omega, fun i hi1 hi2 hm0 hm4 => ?_⟩
      have hm2 : i < m2.size := by omega
      have hm3 : i < m3.size := by omega
      have ha := hfr12.2 i hi2 hm0 hm2
      have hb := hfr3.2 i (by simp [FULL_SCRATCH_BASE] at hi1; omega) hm2 hm3
      have hc := hfr4.2 i (by simp [FULL_SCRATCH_BASE] at hi1; omega) hm3 hm4
      exact ha.trans (hb.trans hc)
    refine ⟨m4, ?_, by omega, hfrAll, ?_⟩
    · simp only [ctxUpdateInstrs, ctxUpdateTraceSha256, Nat.one_ne_zero, ↓reduceIte]
      apply step_localGet hlU
      apply steps_if_true_normal (by decide)
      have hcall1 : Steps slhDsaModule { stack := stk, locals := locs, mem := m2 }
          [u32 ADDR_STR_TMP, u32 2, .call FN_SHA256_STREAM_UPDATE]
          .normal { stack := stk, locals := locs, mem := m3 }
          (sha256StreamUpdateTrace (acc.length % 64) ADDR_STR_TMP 2) := by
        apply step_u32; apply step_u32; exact hup1 stk locs
      have hcall2 : Steps slhDsaModule { stack := stk, locals := locs, mem := m3 }
          [.localGet ctxPtrLoc, .localGet ctxLenLoc, .call FN_SHA256_STREAM_UPDATE]
          .normal { stack := stk, locals := locs, mem := m4 }
          (sha256StreamUpdateTrace ((acc.length + 2) % 64) ctxPtr ctx.length) := by
        apply step_localGet hlP; apply step_localGet hlL
        simpa [hlen3] using hup2 stk locs
      simpa [List.append_assoc] using steps_append (steps_append (hhdr hlL) hcall1) hcall2
    · simpa [ctxPrefix, List.append_assoc] using hst4

theorem steps_ctxUpdate_sha512 {useCtxLoc ctxPtrLoc ctxLenLoc stk locs mem}
    {acc ctx : Spec.Bytes} {ctxPtr useCtx : Nat}
    (huse : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hlU : locs[useCtxLoc]? = some (.i32 (BitVec.ofNat 32 useCtx)))
    (hlP : locs[ctxPtrLoc]? = some (.i32 (BitVec.ofNat 32 ctxPtr)))
    (hlL : locs[ctxLenLoc]? = some (.i32 (BitVec.ofNat 32 ctx.length)))
    (hsz : mem.size = 4 * 65536)
    (hptrLo : 17216 ≤ ctxPtr) (hptrHi : ctxPtr + ctx.length ≤ mem.size)
    (hctx : useCtx = 1 → readBytes mem ctxPtr ctx.length = ctx)
    (hst : Sha512StreamState mem acc)
    (hlenAcc : acc.length + 2 + ctx.length < 2 ^ 58) :
    ∃ mem',
      Steps slhDsaModule { stack := stk, locals := locs, mem := mem }
        (ctxUpdateInstrs useCtxLoc ctxPtrLoc ctxLenLoc FN_SHA512_STREAM_UPDATE)
        .normal { stack := stk, locals := locs, mem := mem' }
        (ctxUpdateTraceSha512 acc.length ctxPtr ctx.length useCtx) ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside2 mem mem' FULL_SCRATCH_BASE 16720 ADDR_STR_TMP (ADDR_STR_TMP + 2) ∧
      Sha512StreamState mem' (acc ++ ctxPrefix useCtx ctx) := by
  rcases huse with ⟨rfl, rfl⟩ | ⟨rfl, hctxLe⟩
  · refine ⟨mem, ?_, hsz, memEqOutside2_refl _ _ _ _ _, by simpa [ctxPrefix] using hst⟩
    simp only [ctxUpdateInstrs, ctxUpdateTraceSha512, ↓reduceIte]
    apply step_localGet hlU
    exact steps_if_false_normal (steps_nil _ _)
  · obtain ⟨m2, hhdr, hsz2, hfr12, hrbTmp⟩ := storeCtxHdr_ok (ctxLen := ctx.length) hsz
    have hst2 : Sha512StreamState m2 acc :=
      hst.frame hfr12 (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP])
        (Or.inr (by simp [ADDR_STR_TMP]))
    obtain ⟨m3, hup1, hst3, hsz3, hfr3⟩ :=
      fnSha512StreamUpdate_verified ADDR_STR_TMP 2 (by simp [ADDR_STR_TMP])
        (Or.inr (by simp [ADDR_STR_TMP])) m2 acc (Spec.toByte 0 1 ++ Spec.toByte ctx.length 1)
        (by simp [ADDR_STR_TMP]; omega) (by omega) hrbTmp hst2
    have hctx3 : readBytes m3 ctxPtr ctx.length = ctx := by
      rw [readBytes_frame2 hfr3 (Or.inr (by omega)) (Or.inr (by omega)),
          readBytes_frame hfr12 (Or.inr (by simp [ADDR_STR_TMP]; omega)), hctx rfl]
    have hlen3 : (acc ++ (Spec.toByte 0 1 ++ Spec.toByte ctx.length 1)).length = acc.length + 2 := by
      simp [Spec.toByte]
    obtain ⟨m4, hup2, hst4, hsz4, hfr4⟩ :=
      fnSha512StreamUpdate_verified ctxPtr ctx.length (by omega) (Or.inr (by omega)) m3
        (acc ++ (Spec.toByte 0 1 ++ Spec.toByte ctx.length 1)) ctx
        (by omega) (by rw [hlen3]; omega) hctx3 hst3
    have hfrAll : MemEqOutside2 mem m4 FULL_SCRATCH_BASE 16720 ADDR_STR_TMP (ADDR_STR_TMP + 2) := by
      refine ⟨by omega, fun i hi1 hi2 hm0 hm4 => ?_⟩
      have hm2 : i < m2.size := by omega
      have hm3 : i < m3.size := by omega
      have ha := hfr12.2 i hi2 hm0 hm2
      have hb := hfr3.2 i (by simp [FULL_SCRATCH_BASE] at hi1; omega) (by simp [FULL_SCRATCH_BASE] at hi1; omega) hm2 hm3
      have hc := hfr4.2 i (by simp [FULL_SCRATCH_BASE] at hi1; omega) (by simp [FULL_SCRATCH_BASE] at hi1; omega) hm3 hm4
      exact ha.trans (hb.trans hc)
    refine ⟨m4, ?_, by omega, hfrAll, ?_⟩
    · simp only [ctxUpdateInstrs, ctxUpdateTraceSha512, Nat.one_ne_zero, ↓reduceIte]
      apply step_localGet hlU
      apply steps_if_true_normal (by decide)
      have hcall1 : Steps slhDsaModule { stack := stk, locals := locs, mem := m2 }
          [u32 ADDR_STR_TMP, u32 2, .call FN_SHA512_STREAM_UPDATE]
          .normal { stack := stk, locals := locs, mem := m3 }
          (sha512StreamUpdateTrace (acc.length % 128) ADDR_STR_TMP 2) := by
        apply step_u32; apply step_u32; exact hup1 stk locs
      have hcall2 : Steps slhDsaModule { stack := stk, locals := locs, mem := m3 }
          [.localGet ctxPtrLoc, .localGet ctxLenLoc, .call FN_SHA512_STREAM_UPDATE]
          .normal { stack := stk, locals := locs, mem := m4 }
          (sha512StreamUpdateTrace ((acc.length + 2) % 128) ctxPtr ctx.length) := by
        apply step_localGet hlP; apply step_localGet hlL
        simpa [hlen3] using hup2 stk locs
      simpa [List.append_assoc] using steps_append (steps_append (hhdr hlL) hcall1) hcall2
    · simpa [ctxPrefix, List.append_assoc] using hst4

/-! ## 4. `slh_zero_scratch` (FN 41) -/

def zeroScratchTrace : List WasmLeak :=
  [.fill FULL_SCRATCH_BASE FULL_SCRATCH_LEN]

theorem fnSlhZeroScratch_verified (mem : Mem)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536) :
    ∃ mem',
      RunsExport slhDsaModule "slh_zero_scratch" [] mem [] mem' zeroScratchTrace ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      ScratchZeroFull mem' := by
  obtain ⟨mem', hsteps, hmsz, hfr, hzero⟩ :=
    steps_zeroScratchFull (mod := slhDsaModule) (stk := []) (locs := #[]) (mem := mem)
      (by simp [IO_BASE]; omega)
  refine ⟨mem', ?_, hconst.preserve hfr (by omega), by omega, hfr, hzero⟩
  exact runsExport_of_steps (args := []) (resVals := []) (rest := [])
    slhDsaModule_export_zero_scratch slhDsaModule_func_zero_scratch
    rfl (Or.inl rfl) hsteps rfl rfl

/-! ## 5. `slh_stream_update` (FN 35) -/

def streamUpdateTrace (pid accLen ptr len : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] ++
  match p.family with
  | .shake => [.br true] ++ shake256StreamUpdateTrace (accLen % 136) ptr len
  | .sha2 =>
    if p.n = 16 then [.br false, .br true] ++ sha256StreamUpdateTrace (accLen % 64) ptr len
    else [.br false, .br false] ++ sha512StreamUpdateTrace (accLen % 128) ptr len

def streamPrfUpdateTrace (pid ctxLen useCtx accLen chunkLen : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let cLen := if useCtx = 0 then 0 else 2 + ctxLen
  let totalAcc :=
    match p.family with
    | .shake => 2 * p.n + cLen + accLen
    | .sha2 => (if p.n = 16 then 64 else 128) + p.n + cLen + accLen
  streamUpdateTrace pid totalAcc IO_CHUNK chunkLen

def streamHmsgUpdateTrace (pid ctxLen useCtx accLen chunkLen : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let cLen := if useCtx = 0 then 0 else 2 + ctxLen
  streamUpdateTrace pid (3 * p.n + cLen + accLen) IO_CHUNK chunkLen

private theorem fnSlhStreamUpdate_body_shake (pid ptr len : Nat) (hpid : pid < 12)
    (mem : Mem) (acc chunk : Spec.Bytes)
    (hfam : (paramOfId pid).family = .shake)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (hptrLo : 16940 ≤ ptr) (hptrHi : ptr + len ≤ mem.size)
    (haccHi : acc.length + len < 2 ^ 58)
    (hst : Shake256StreamState mem acc) (hrb : readBytes mem ptr len = chunk) :
    ∃ mem',
      RunsExport slhDsaModule "slh_stream_update"
        ([pid, ptr, len].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (streamUpdateTrace pid acc.length ptr len) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside2 mem mem' FULL_SCRATCH_BASE 16384 ADDR_STR_KECCAK_A (ADDR_STR_KECCAK_POS + 4) ∧
      Shake256StreamState mem' (acc ++ chunk) := by
  have hprops := paramOfId_stream_props hpid
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hbase32 : base < 2 ^ 32 := by simp only [base, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hrow := hconst.2.2 pid hpid
  have hNLoad : memLoad32LE mem (base + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) := hrow.2.1
  have hFamLoad : memLoad32LE mem (base + P_OFF_FAMILY) = .ok (BitVec.ofNat 32 (familyBit p)) := hrow.1
  have hfamBit : familyBit p = 1 := hprops.2.2.2.2.2.1.mp hfam
  obtain ⟨m1, hup, hst1, hsz1, hfr1⟩ :=
    fnShake256StreamUpdate_verified ptr len mem acc chunk hst hptrHi (by omega)
      (Or.inr (by omega)) (Or.inr (by simp [ADDR_STR_KECCAK_POS]; omega)) haccHi hrb
  let locs0 : Array Val := #[.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 ptr), .i32 (BitVec.ofNat 32 len),
        .i32 0#32, .i32 0#32, .i32 0#32]
  have hargs : ([pid, ptr, len].map (fun n => Val.i32 (BitVec.ofNat 32 n)) ++
      fnSlhStreamUpdate.locals.map defaultVal).toArray = locs0 := rfl
  let locs1 := locs0.set! 3 (.i32 (BitVec.ofNat 32 base))
  let locs2 := locs1.set! 4 (.i32 (BitVec.ofNat 32 p.n))
  let locs3 := locs2.set! 5 (.i32 (BitVec.ofNat 32 (familyBit p)))
  have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      fnSlhStreamUpdate.body .normal { stack := [], locals := locs3, mem := m1 }
      (streamUpdateTrace pid acc.length ptr len) := by
    have hpre : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 3 ++ loadParam32 3 P_OFF_N ++ [.localSet 4] ++
         loadParam32 3 P_OFF_FAMILY ++ [.localSet 5])
        .normal { stack := [], locals := locs3, mem := mem }
        [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
      have hp1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          (setParamBase 0 3) .normal { stack := [], locals := locs1, mem := mem } [] :=
        steps_setParamBase (by simp [locs0]) (by simp [locs0])
      have hp2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
          (loadParam32 3 P_OFF_N ++ [.localSet 4] ++ loadParam32 3 P_OFF_FAMILY ++ [.localSet 5])
          .normal { stack := [], locals := locs3, mem := mem }
          [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
        simp only [loadParam32, List.cons_append, List.nil_append]
        have hl3_1 : locs1[3]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs1, locs0]
        have hl3_2 : locs2[3]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs2, locs1, locs0]
        apply step_localGet hl3_1
        apply step_i32Load_off hbase32 hNLoad
        apply step_localSet (by simp [locs1, locs0])
        apply step_localGet hl3_2
        apply step_i32Load_off hbase32 hFamLoad
        apply step_localSet (by simp [locs2, locs1, locs0])
        exact steps_nil _ _
      simpa [List.append_assoc] using steps_append0 hp1 hp2
    have hbranch : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        [.localGet 5, .ifElse
          [.localGet 1, .localGet 2, .call FN_SHAKE256_STREAM_UPDATE]
          [.localGet 4, u32 16, .i32Eq, .ifElse
            [.localGet 1, .localGet 2, .call FN_SHA256_STREAM_UPDATE]
            [.localGet 1, .localGet 2, .call FN_SHA512_STREAM_UPDATE]]]
        .normal { stack := [], locals := locs3, mem := m1 }
        ([.br true] ++ shake256StreamUpdateTrace (acc.length % 136) ptr len) := by
      have hl5 : locs3[5]? = some (.i32 1#32) := by simp [locs3, locs2, locs1, locs0, hfamBit]
      have hl1 : locs3[1]? = some (.i32 (BitVec.ofNat 32 ptr)) := by simp [locs3, locs2, locs1, locs0]
      have hl2 : locs3[2]? = some (.i32 (BitVec.ofNat 32 len)) := by simp [locs3, locs2, locs1, locs0]
      apply step_localGet hl5
      apply steps_if_true_normal (by decide)
      apply step_localGet hl1
      apply step_localGet hl2
      exact hup [] locs3
    have htot := steps_append hpre hbranch
    simpa [fnSlhStreamUpdate, streamUpdateTrace, p, base, hfam, List.append_assoc] using htot
  refine ⟨m1, ?_, hst1.2.1, by omega, hfr1, hst1⟩
  exact runsExport_of_steps (args := [pid, ptr, len].map (fun n => .i32 (BitVec.ofNat 32 n)))
    (resVals := []) (rest := [])
    slhDsaModule_export_stream_update slhDsaModule_func_stream_update
    rfl (Or.inl rfl) hbody rfl rfl

private theorem fnSlhStreamUpdate_body_sha256 (pid ptr len : Nat) (hpid : pid < 12)
    (mem : Mem) (acc chunk : Spec.Bytes)
    (hfam : (paramOfId pid).family = .sha2) (hn16 : (paramOfId pid).n = 16)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (hptrLo : 16496 ≤ ptr) (hptrHi : ptr + len ≤ mem.size)
    (haccHi : acc.length + len < 2 ^ 58)
    (hst : Sha256StreamState mem acc) (hrb : readBytes mem ptr len = chunk) :
    ∃ mem',
      RunsExport slhDsaModule "slh_stream_update"
        ([pid, ptr, len].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (streamUpdateTrace pid acc.length ptr len) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE 16496 ∧
      Sha256StreamState mem' (acc ++ chunk) := by
  have hprops := paramOfId_stream_props hpid
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hbase32 : base < 2 ^ 32 := by simp only [base, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hrow := hconst.2.2 pid hpid
  have hNLoad : memLoad32LE mem (base + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) := hrow.2.1
  have hFamLoad : memLoad32LE mem (base + P_OFF_FAMILY) = .ok (BitVec.ofNat 32 (familyBit p)) := hrow.1
  have hfamBit : familyBit p = 0 := hprops.2.2.2.2.2.2.mp hfam
  obtain ⟨m1, hup, hst1, hsz1, hfr1⟩ :=
    fnSha256StreamUpdate_verified ptr len (by omega) (Or.inr hptrLo) mem acc chunk hptrHi haccHi hrb hst
  let locs0 : Array Val := #[.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 ptr), .i32 (BitVec.ofNat 32 len),
        .i32 0#32, .i32 0#32, .i32 0#32]
  have hargs : ([pid, ptr, len].map (fun n => Val.i32 (BitVec.ofNat 32 n)) ++
      fnSlhStreamUpdate.locals.map defaultVal).toArray = locs0 := rfl
  let locs1 := locs0.set! 3 (.i32 (BitVec.ofNat 32 base))
  let locs2 := locs1.set! 4 (.i32 (BitVec.ofNat 32 p.n))
  let locs3 := locs2.set! 5 (.i32 (BitVec.ofNat 32 (familyBit p)))
  have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      fnSlhStreamUpdate.body .normal { stack := [], locals := locs3, mem := m1 }
      (streamUpdateTrace pid acc.length ptr len) := by
    have hpre : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 3 ++ loadParam32 3 P_OFF_N ++ [.localSet 4] ++
         loadParam32 3 P_OFF_FAMILY ++ [.localSet 5])
        .normal { stack := [], locals := locs3, mem := mem }
        [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
      have hp1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          (setParamBase 0 3) .normal { stack := [], locals := locs1, mem := mem } [] :=
        steps_setParamBase (by simp [locs0]) (by simp [locs0])
      have hp2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
          (loadParam32 3 P_OFF_N ++ [.localSet 4] ++ loadParam32 3 P_OFF_FAMILY ++ [.localSet 5])
          .normal { stack := [], locals := locs3, mem := mem }
          [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
        simp only [loadParam32, List.cons_append, List.nil_append]
        have hl3_1 : locs1[3]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs1, locs0]
        have hl3_2 : locs2[3]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs2, locs1, locs0]
        apply step_localGet hl3_1
        apply step_i32Load_off hbase32 hNLoad
        apply step_localSet (by simp [locs1, locs0])
        apply step_localGet hl3_2
        apply step_i32Load_off hbase32 hFamLoad
        apply step_localSet (by simp [locs2, locs1, locs0])
        exact steps_nil _ _
      simpa [List.append_assoc] using steps_append0 hp1 hp2
    have hbranch : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        [.localGet 5, .ifElse
          [.localGet 1, .localGet 2, .call FN_SHAKE256_STREAM_UPDATE]
          [.localGet 4, u32 16, .i32Eq, .ifElse
            [.localGet 1, .localGet 2, .call FN_SHA256_STREAM_UPDATE]
            [.localGet 1, .localGet 2, .call FN_SHA512_STREAM_UPDATE]]]
        .normal { stack := [], locals := locs3, mem := m1 }
        ([.br false, .br true] ++ sha256StreamUpdateTrace (acc.length % 64) ptr len) := by
      have hl5 : locs3[5]? = some (.i32 0#32) := by simp [locs3, locs2, locs1, locs0, hfamBit]
      have hl4 : locs3[4]? = some (.i32 16#32) := by simp [locs3, locs2, locs1, locs0, p, hn16]
      have hl1 : locs3[1]? = some (.i32 (BitVec.ofNat 32 ptr)) := by simp [locs3, locs2, locs1, locs0]
      have hl2 : locs3[2]? = some (.i32 (BitVec.ofNat 32 len)) := by simp [locs3, locs2, locs1, locs0]
      apply step_localGet hl5
      apply steps_if_false_normal
      apply step_localGet hl4
      apply step_u32
      apply step_i32Eq
      simp only [beq_self_eq_true, ↓reduceIte]
      apply steps_if_true_normal (by decide)
      apply step_localGet hl1
      apply step_localGet hl2
      exact hup [] locs3
    have htot := steps_append hpre hbranch
    simpa [fnSlhStreamUpdate, streamUpdateTrace, p, base, hfam, hn16, List.append_assoc] using htot
  refine ⟨m1, ?_, hst1.2.1, by omega, hfr1, hst1⟩
  exact runsExport_of_steps (args := [pid, ptr, len].map (fun n => .i32 (BitVec.ofNat 32 n)))
    (resVals := []) (rest := [])
    slhDsaModule_export_stream_update slhDsaModule_func_stream_update
    rfl (Or.inl rfl) hbody rfl rfl

private theorem fnSlhStreamUpdate_body_sha512 (pid ptr len : Nat) (hpid : pid < 12)
    (mem : Mem) (acc chunk : Spec.Bytes)
    (hfam : (paramOfId pid).family = .sha2) (hn16 : (paramOfId pid).n ≠ 16)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (hptrLo : 16720 ≤ ptr) (hptrHi : ptr + len ≤ mem.size)
    (haccHi : acc.length + len < 2 ^ 58)
    (hst : Sha512StreamState mem acc) (hrb : readBytes mem ptr len = chunk) :
    ∃ mem',
      RunsExport slhDsaModule "slh_stream_update"
        ([pid, ptr, len].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (streamUpdateTrace pid acc.length ptr len) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside2 mem mem' 4096 16384 16512 16720 ∧
      Sha512StreamState mem' (acc ++ chunk) := by
  have hprops := paramOfId_stream_props hpid
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hbase32 : base < 2 ^ 32 := by simp only [base, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hrow := hconst.2.2 pid hpid
  have hNLoad : memLoad32LE mem (base + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) := hrow.2.1
  have hFamLoad : memLoad32LE mem (base + P_OFF_FAMILY) = .ok (BitVec.ofNat 32 (familyBit p)) := hrow.1
  have hfamBit : familyBit p = 0 := hprops.2.2.2.2.2.2.mp hfam
  have hnNe : (BitVec.ofNat 32 p.n == BitVec.ofNat 32 16) = false := by
    have hlt : p.n < 2 ^ 32 := by rcases hprops.1 with h | h | h <;> simp [p, h]
    rcases bv32_eq_16_iff hlt with ⟨_, heq⟩ | ⟨h0, _⟩
    · exact absurd heq hn16
    · cases hbeq : (BitVec.ofNat 32 p.n == BitVec.ofNat 32 16)
      · rfl
      · simp [hbeq] at h0
  obtain ⟨m1, hup, hst1, hsz1, hfr1⟩ :=
    fnSha512StreamUpdate_verified ptr len (by omega) (Or.inr hptrLo) mem acc chunk hptrHi haccHi hrb hst
  let locs0 : Array Val := #[.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 ptr), .i32 (BitVec.ofNat 32 len),
        .i32 0#32, .i32 0#32, .i32 0#32]
  have hargs : ([pid, ptr, len].map (fun n => Val.i32 (BitVec.ofNat 32 n)) ++
      fnSlhStreamUpdate.locals.map defaultVal).toArray = locs0 := rfl
  let locs1 := locs0.set! 3 (.i32 (BitVec.ofNat 32 base))
  let locs2 := locs1.set! 4 (.i32 (BitVec.ofNat 32 p.n))
  let locs3 := locs2.set! 5 (.i32 (BitVec.ofNat 32 (familyBit p)))
  have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      fnSlhStreamUpdate.body .normal { stack := [], locals := locs3, mem := m1 }
      (streamUpdateTrace pid acc.length ptr len) := by
    have hpre : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 3 ++ loadParam32 3 P_OFF_N ++ [.localSet 4] ++
         loadParam32 3 P_OFF_FAMILY ++ [.localSet 5])
        .normal { stack := [], locals := locs3, mem := mem }
        [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
      have hp1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          (setParamBase 0 3) .normal { stack := [], locals := locs1, mem := mem } [] :=
        steps_setParamBase (by simp [locs0]) (by simp [locs0])
      have hp2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
          (loadParam32 3 P_OFF_N ++ [.localSet 4] ++ loadParam32 3 P_OFF_FAMILY ++ [.localSet 5])
          .normal { stack := [], locals := locs3, mem := mem }
          [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
        simp only [loadParam32, List.cons_append, List.nil_append]
        have hl3_1 : locs1[3]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs1, locs0]
        have hl3_2 : locs2[3]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs2, locs1, locs0]
        apply step_localGet hl3_1
        apply step_i32Load_off hbase32 hNLoad
        apply step_localSet (by simp [locs1, locs0])
        apply step_localGet hl3_2
        apply step_i32Load_off hbase32 hFamLoad
        apply step_localSet (by simp [locs2, locs1, locs0])
        exact steps_nil _ _
      simpa [List.append_assoc] using steps_append0 hp1 hp2
    have hbranch : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        [.localGet 5, .ifElse
          [.localGet 1, .localGet 2, .call FN_SHAKE256_STREAM_UPDATE]
          [.localGet 4, u32 16, .i32Eq, .ifElse
            [.localGet 1, .localGet 2, .call FN_SHA256_STREAM_UPDATE]
            [.localGet 1, .localGet 2, .call FN_SHA512_STREAM_UPDATE]]]
        .normal { stack := [], locals := locs3, mem := m1 }
        ([.br false, .br false] ++ sha512StreamUpdateTrace (acc.length % 128) ptr len) := by
      have hl5 : locs3[5]? = some (.i32 0#32) := by simp [locs3, locs2, locs1, locs0, hfamBit]
      have hl4 : locs3[4]? = some (.i32 (BitVec.ofNat 32 p.n)) := by simp [locs3, locs2, locs1, locs0]
      have hl1 : locs3[1]? = some (.i32 (BitVec.ofNat 32 ptr)) := by simp [locs3, locs2, locs1, locs0]
      have hl2 : locs3[2]? = some (.i32 (BitVec.ofNat 32 len)) := by simp [locs3, locs2, locs1, locs0]
      apply step_localGet hl5
      apply steps_if_false_normal
      apply step_localGet hl4
      apply step_u32
      apply step_i32Eq
      rw [hnNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply steps_if_false_normal
      apply step_localGet hl1
      apply step_localGet hl2
      exact hup [] locs3
    have htot := steps_append hpre hbranch
    simpa [fnSlhStreamUpdate, streamUpdateTrace, p, base, hfam, hn16, List.append_assoc] using htot
  refine ⟨m1, ?_, hst1.2.1, by omega, hfr1, hst1⟩
  exact runsExport_of_steps (args := [pid, ptr, len].map (fun n => .i32 (BitVec.ofNat 32 n)))
    (resVals := []) (rest := [])
    slhDsaModule_export_stream_update slhDsaModule_func_stream_update
    rfl (Or.inl rfl) hbody rfl rfl

theorem fnSlhStreamUpdate_prf_verified (pid : Nat) (hpid : pid < 12) (mem : Mem)
    (sk rand ctx acc chunk : Spec.Bytes) (useCtx : Nat)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (huse : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hchunkLe : chunk.length ≤ 65536)
    (haccMax : acc.length + chunk.length < 2 ^ 56)
    (hinv : StreamPrfInv pid sk rand ctx useCtx acc mem)
    (hrb : readBytes mem IO_CHUNK chunk.length = chunk) :
    ∃ mem',
      RunsExport slhDsaModule "slh_stream_update"
        ([pid, IO_CHUNK, chunk.length].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (streamPrfUpdateTrace pid ctx.length useCtx acc.length chunk.length) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      StreamPrfInv pid sk rand ctx useCtx (acc ++ chunk) mem' := by
  have hprops := paramOfId_stream_props hpid
  simp only [StreamPrfInv] at hinv ⊢
  rcases hinv with ⟨hskLen, hrandLen, hst⟩
  have hskPrfLen : (Spec.block (paramOfId pid) sk 1).length = (paramOfId pid).n := by
    simp [Spec.block]; omega
  have hctxLen : (ctxPrefix useCtx ctx).length = if useCtx = 0 then 0 else 2 + ctx.length :=
    ctxPrefix_length useCtx ctx
  have hcBound : (ctxPrefix useCtx ctx).length ≤ 257 := by
    rw [hctxLen]; rcases huse with ⟨rfl, rfl⟩ | ⟨rfl, h⟩ <;> simp <;> omega
  cases hfam : (paramOfId pid).family with
  | shake =>
    rw [hfam] at hst
    have htotLen : (Spec.block (paramOfId pid) sk 1 ++ rand ++ (ctxPrefix useCtx ctx ++ acc)).length =
        2 * (paramOfId pid).n + (if useCtx = 0 then 0 else 2 + ctx.length) + acc.length := by
      simp [hskPrfLen, hrandLen, hctxLen]; omega
    obtain ⟨m1, hrun, hc1, hsz1, hfr1, hst1⟩ :=
      fnSlhStreamUpdate_body_shake pid IO_CHUNK chunk.length hpid mem
        (Spec.block (paramOfId pid) sk 1 ++ rand ++ (ctxPrefix useCtx ctx ++ acc)) chunk
        hfam hconst hsz (by simp [IO_CHUNK]) (by simp [IO_CHUNK]; omega)
        (by rw [htotLen]; rcases hprops.1 with h | h | h <;> rcases huse with ⟨rfl, rfl⟩ | ⟨rfl, hc⟩ <;> simp [h] <;> omega)
        hst hrb
    refine ⟨m1, ?_, hc1, hsz1,
      memEqOutside2_widen hfr1 (by omega) (by simp [IO_BASE])
        (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]) (by simp [ADDR_STR_KECCAK_POS, IO_BASE]),
      ⟨hskLen, hrandLen, ?_⟩⟩
    · rw [htotLen] at hrun; simpa [streamPrfUpdateTrace, hfam] using hrun
    · simpa [hfam, List.append_assoc] using hst1
  | sha2 =>
    rw [hfam] at hst
    by_cases hn16 : (paramOfId pid).n = 16
    · simp only [hn16, ↓reduceIte] at hst
      have hpadLen : (hmacPad 64 (Spec.block (paramOfId pid) sk 1) 0x36#8).length = 64 :=
        hmacPad_length 64 _ _ (by omega)
      have htotLen : (hmacPad 64 (Spec.block (paramOfId pid) sk 1) 0x36#8 ++ rand ++ (ctxPrefix useCtx ctx ++ acc)).length =
          64 + (paramOfId pid).n + (if useCtx = 0 then 0 else 2 + ctx.length) + acc.length := by
        simp [hpadLen, hrandLen, hctxLen]; omega
      obtain ⟨m1, hrun, hc1, hsz1, hfr1, hst1⟩ :=
        fnSlhStreamUpdate_body_sha256 pid IO_CHUNK chunk.length hpid mem
          (hmacPad 64 (Spec.block (paramOfId pid) sk 1) 0x36#8 ++ rand ++ (ctxPrefix useCtx ctx ++ acc)) chunk
          hfam hn16 hconst hsz (by simp [IO_CHUNK]) (by simp [IO_CHUNK]; omega)
          (by rw [htotLen]; rcases huse with ⟨rfl, rfl⟩ | ⟨rfl, hc⟩ <;> simp [hn16] <;> omega) hst.1 hrb
      refine ⟨m1, ?_, hc1, hsz1,
        memEqOutside_widen hfr1 (by omega) (by simp [IO_BASE]),
        ⟨hskLen, hrandLen, ?_⟩⟩
      · rw [htotLen] at hrun; simpa [streamPrfUpdateTrace, hfam, hn16] using hrun
      · simp only [hn16, ↓reduceIte]
        refine ⟨by simpa [List.append_assoc] using hst1, ?_⟩
        rw [readBytes_frame hfr1 (Or.inr (by simp [ADDR_STR_HMAC_OPAD])), hst.2]
    · simp only [hn16, ↓reduceIte] at hst
      have hpadLen : (hmacPad 128 (Spec.block (paramOfId pid) sk 1) 0x36#8).length = 128 :=
        hmacPad_length 128 _ _ (by rcases hprops.1 with h | h | h <;> omega)
      have htotLen : (hmacPad 128 (Spec.block (paramOfId pid) sk 1) 0x36#8 ++ rand ++ (ctxPrefix useCtx ctx ++ acc)).length =
          128 + (paramOfId pid).n + (if useCtx = 0 then 0 else 2 + ctx.length) + acc.length := by
        simp [hpadLen, hrandLen, hctxLen]; omega
      obtain ⟨m1, hrun, hc1, hsz1, hfr1, hst1⟩ :=
        fnSlhStreamUpdate_body_sha512 pid IO_CHUNK chunk.length hpid mem
          (hmacPad 128 (Spec.block (paramOfId pid) sk 1) 0x36#8 ++ rand ++ (ctxPrefix useCtx ctx ++ acc)) chunk
          hfam hn16 hconst hsz (by simp [IO_CHUNK]) (by simp [IO_CHUNK]; omega)
          (by rw [htotLen]; rcases hprops.1 with h | h | h <;> rcases huse with ⟨rfl, rfl⟩ | ⟨rfl, hc⟩ <;> simp [h] <;> omega)
          hst.1 hrb
      refine ⟨m1, ?_, hc1, hsz1,
        memEqOutside2_widen hfr1 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE])
          (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE]),
        ⟨hskLen, hrandLen, ?_⟩⟩
      · rw [htotLen] at hrun; simpa [streamPrfUpdateTrace, hfam, hn16] using hrun
      · simp only [hn16, ↓reduceIte]
        refine ⟨by simpa [List.append_assoc] using hst1, ?_⟩
        rw [readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_STR_HMAC_OPAD])) (Or.inr (by simp [ADDR_STR_HMAC_OPAD])), hst.2]

theorem fnSlhStreamUpdate_hmsg_verified (pid : Nat) (hpid : pid < 12) (mem : Mem)
    (r pkSeed pkRoot ctx acc chunk : Spec.Bytes) (useCtx : Nat)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (huse : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hchunkLe : chunk.length ≤ 65536)
    (haccMax : acc.length + chunk.length < 2 ^ 56)
    (hinv : StreamHmsgInv pid r pkSeed pkRoot ctx useCtx acc mem)
    (hrb : readBytes mem IO_CHUNK chunk.length = chunk) :
    ∃ mem',
      RunsExport slhDsaModule "slh_stream_update"
        ([pid, IO_CHUNK, chunk.length].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (streamHmsgUpdateTrace pid ctx.length useCtx acc.length chunk.length) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      StreamHmsgInv pid r pkSeed pkRoot ctx useCtx (acc ++ chunk) mem' := by
  have hprops := paramOfId_stream_props hpid
  simp only [StreamHmsgInv] at hinv ⊢
  rcases hinv with ⟨hrLen, hpsLen, hprLen, hrbR, hrbSeed, hst⟩
  have hctxLen : (ctxPrefix useCtx ctx).length = if useCtx = 0 then 0 else 2 + ctx.length :=
    ctxPrefix_length useCtx ctx
  have htotLen : (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ acc)).length =
      3 * (paramOfId pid).n + (if useCtx = 0 then 0 else 2 + ctx.length) + acc.length := by
    simp [hrLen, hpsLen, hprLen, hctxLen]; omega
  have haccBound : (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ acc)).length + chunk.length < 2 ^ 58 := by
    rw [htotLen]
    rcases huse with ⟨rfl, rfl⟩ | ⟨rfl, h⟩ <;> rcases hprops.1 with hn | hn | hn <;> simp [hn] <;> omega
  cases hfam : (paramOfId pid).family with
  | shake =>
    rw [hfam] at hst
    obtain ⟨m1, hrun, hc1, hsz1, hfr1, hst1⟩ :=
      fnSlhStreamUpdate_body_shake pid IO_CHUNK chunk.length hpid mem
        (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ acc)) chunk
        hfam hconst hsz (by simp [IO_CHUNK]) (by simp [IO_CHUNK]; omega)
        haccBound hst hrb
    refine ⟨m1, ?_, hc1, hsz1,
      memEqOutside2_widen hfr1 (by omega) (by simp [IO_BASE])
        (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]) (by simp [ADDR_STR_KECCAK_POS, IO_BASE]),
      ⟨hrLen, hpsLen, hprLen, ?_, ?_, ?_⟩⟩
    · rw [htotLen] at hrun; exact hrun
    · rw [readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_SLH_R])) (Or.inr (by simp [ADDR_SLH_R, ADDR_STR_KECCAK_POS])), hrbR]
    · rw [readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_STR_MGF_SEED])) (Or.inr (by simp [ADDR_STR_MGF_SEED, ADDR_STR_KECCAK_POS])), hrbSeed]
    · simpa [hfam, List.append_assoc] using hst1
  | sha2 =>
    rw [hfam] at hst
    by_cases hn16 : (paramOfId pid).n = 16
    · simp only [hn16, ↓reduceIte] at hst
      obtain ⟨m1, hrun, hc1, hsz1, hfr1, hst1⟩ :=
        fnSlhStreamUpdate_body_sha256 pid IO_CHUNK chunk.length hpid mem
          (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ acc)) chunk
          hfam hn16 hconst hsz (by simp [IO_CHUNK]) (by simp [IO_CHUNK]; omega)
          haccBound hst hrb
      refine ⟨m1, ?_, hc1, hsz1,
        memEqOutside_widen hfr1 (by omega) (by simp [IO_BASE]),
        ⟨hrLen, hpsLen, hprLen, ?_, ?_, ?_⟩⟩
      · rw [htotLen] at hrun; exact hrun
      · rw [readBytes_frame hfr1 (Or.inr (by simp [ADDR_SLH_R])), hrbR]
      · rw [readBytes_frame hfr1 (Or.inr (by simp [ADDR_STR_MGF_SEED])), hrbSeed]
      · simp only [hn16, ↓reduceIte]; simpa [List.append_assoc] using hst1
    · simp only [hn16, ↓reduceIte] at hst
      obtain ⟨m1, hrun, hc1, hsz1, hfr1, hst1⟩ :=
        fnSlhStreamUpdate_body_sha512 pid IO_CHUNK chunk.length hpid mem
          (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ acc)) chunk
          hfam hn16 hconst hsz (by simp [IO_CHUNK]) (by simp [IO_CHUNK]; omega)
          haccBound hst hrb
      refine ⟨m1, ?_, hc1, hsz1,
        memEqOutside2_widen hfr1 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE])
          (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE]),
        ⟨hrLen, hpsLen, hprLen, ?_, ?_, ?_⟩⟩
      · rw [htotLen] at hrun; exact hrun
      · rw [readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_SLH_R])) (Or.inr (by simp [ADDR_SLH_R])), hrbR]
      · rw [readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_STR_MGF_SEED])) (Or.inr (by simp [ADDR_STR_MGF_SEED])), hrbSeed]
      · simp only [hn16, ↓reduceIte]; simpa [List.append_assoc] using hst1


/-! ## 6. `slh_prfmsg_init` (FN 34) -/

def hmacXorLoopTrace (skPtr n : Nat) : List WasmLeak :=
  wasmForTrace n (fun j =>
    [.load (skPtr + n + j) 1, .store (ADDR_STR_TMP + j) 1, .store (ADDR_STR_HMAC_OPAD + j) 1])

def prfInitTrace (pid ctxLen useCtx : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] ++
  match p.family with
  | .shake =>
    [.br true] ++
    shake256StreamInitTrace ++
    shake256StreamUpdateTrace 0 (IO_SK + p.n) p.n ++
    shake256StreamUpdateTrace (p.n % 136) IO_RAND p.n ++
    ctxUpdateTraceShake (2 * p.n) IO_CTX ctxLen useCtx
  | .sha2 =>
    if p.n = 16 then
      [.br false, .br true, .fill ADDR_STR_TMP 64, .fill ADDR_STR_HMAC_OPAD 64] ++
      hmacXorLoopTrace IO_SK 16 ++
      [.br true] ++
      sha256StreamInitTrace ++
      sha256StreamUpdateTrace 0 ADDR_STR_TMP 64 ++
      sha256StreamUpdateTrace 0 IO_RAND 16 ++
      ctxUpdateTraceSha256 80 IO_CTX ctxLen useCtx
    else
      [.br false, .br false, .fill ADDR_STR_TMP 128, .fill ADDR_STR_HMAC_OPAD 128] ++
      hmacXorLoopTrace IO_SK p.n ++
      [.br false] ++
      sha512StreamInitTrace ++
      sha512StreamUpdateTrace 0 ADDR_STR_TMP 128 ++
      sha512StreamUpdateTrace 0 IO_RAND p.n ++
      ctxUpdateTraceSha512 (128 + p.n) IO_CTX ctxLen useCtx

private theorem readBytes_hmacPad_of_load8 {m : Mem} {dst bsize : Nat} {key : Spec.Bytes}
    {padByte : BitVec 8}
    (hle : key.length ≤ bsize)
    (hld : ∀ j < bsize, memLoad8 m (dst + j) = .ok (if j < key.length then key[j]! ^^^ padByte else padByte)) :
    readBytes m dst bsize = hmacPad bsize key padByte := by
  have hlen : (hmacPad bsize key padByte).length = bsize := hmacPad_length bsize key padByte hle
  have hrb := readBytes_eq_of_memLoad8 (m := m) (src := dst) (bs := hmacPad bsize key padByte) (by
    intro j hj
    have hjB : j < bsize := by omega
    rw [hld j hjB]
    congr 1
    simp only [hmacPad, List.getElem_map]
    by_cases hjk : j < key.length
    · simp only [hjk, ↓reduceIte, List.getElem_append_left hjk]
      simp [getElem!_pos key j hjk]
    · simp only [hjk, ↓reduceIte]
      rw [List.getElem_append_right (by omega)]
      simp [List.getElem_replicate])
  rwa [hlen] at hrb

private theorem steps_hmacXorLoop {mem : Mem} {locs : Array Val}
    {skPtr n bsize : Nat} {skPrf : Spec.Bytes}
    (hsz : mem.size = 4 * 65536)
    (hlocSz : locs.size = 12)
    (hlSk : locs[1]? = some (.i32 (BitVec.ofNat 32 skPtr)))
    (hlN : locs[7]? = some (.i32 (BitVec.ofNat 32 n)))
    (hnLe : n ≤ bsize) (hbLe : bsize ≤ 128)
    (hskLo : 17216 ≤ skPtr) (hskHi : skPtr + 2 * n ≤ mem.size)
    (hskLen : skPrf.length = n) (hrbSk : readBytes mem (skPtr + n) n = skPrf)
    (htmp0 : ∀ j < bsize, memLoad8 mem (ADDR_STR_TMP + j) = .ok 0x36#8)
    (hopad0 : ∀ j < bsize, memLoad8 mem (ADDR_STR_HMAC_OPAD + j) = .ok 0x5c#8) :
    ∃ locs' mem',
      Steps slhDsaModule { stack := [], locals := locs, mem := mem }
        (wasmFor 9 [.localGet 7] [
          .localGet 1, .localGet 7, .i32Add, .localGet 9, .i32Add, .i32Load8U 0, .localSet 10,
          u32 ADDR_STR_TMP, .localGet 9, .i32Add, .localGet 10, u32 0x36, .i32Xor, .i32Store8 0,
          u32 ADDR_STR_HMAC_OPAD, .localGet 9, .i32Add, .localGet 10, u32 0x5C, .i32Xor, .i32Store8 0
        ])
        .normal { stack := [], locals := locs', mem := mem' }
        (hmacXorLoopTrace skPtr n) ∧
      locs'.size = 12 ∧
      (∀ idx < 9, locs'[idx]? = locs[idx]?) ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside2 mem mem' ADDR_STR_TMP (ADDR_STR_TMP + n) ADDR_STR_HMAC_OPAD (ADDR_STR_HMAC_OPAD + n) ∧
      readBytes mem' ADDR_STR_TMP bsize = hmacPad bsize skPrf 0x36#8 ∧
      readBytes mem' ADDR_STR_HMAC_OPAD bsize = hmacPad bsize skPrf 0x5c#8 := by
  let Inv : Nat → Array Val → Mem → Prop := fun k ls m =>
    (∀ idx < 9, ls[idx]? = locs[idx]?) ∧
    m.size = 4 * 65536 ∧
    MemEqOutside2 mem m ADDR_STR_TMP (ADDR_STR_TMP + n) ADDR_STR_HMAC_OPAD (ADDR_STR_HMAC_OPAD + n) ∧
    (∀ j < bsize, memLoad8 m (ADDR_STR_TMP + j) = .ok (if j < k then skPrf[j]! ^^^ 0x36#8 else 0x36#8)) ∧
    (∀ j < bsize, memLoad8 m (ADDR_STR_HMAC_OPAD + j) = .ok (if j < k then skPrf[j]! ^^^ 0x5c#8 else 0x5c#8))
  have hloop := steps_wasmFor_explicit (mod := slhDsaModule) (idx := 9) (bound := [.localGet 7])
    (body := [
      .localGet 1, .localGet 7, .i32Add, .localGet 9, .i32Add, .i32Load8U 0, .localSet 10,
      u32 ADDR_STR_TMP, .localGet 9, .i32Add, .localGet 10, u32 0x36, .i32Xor, .i32Store8 0,
      u32 ADDR_STR_HMAC_OPAD, .localGet 9, .i32Add, .localGet 10, u32 0x5C, .i32Xor, .i32Store8 0
    ])
    (n := n) (nLocals := 12) (stk := []) (by omega) (by decide)
    (fun j => [.load (skPtr + n + j) 1, .store (ADDR_STR_TMP + j) 1, .store (ADDR_STR_HMAC_OPAD + j) 1])
    Inv
    (by
      intro k _ ls m hinv _
      have hln : ls[7]? = some (.i32 (BitVec.ofNat 32 n)) := by rw [hinv.1 7 (by decide), hlN]
      exact step_localGet hln (steps_nil _ _))
    (by
      intro k hk ls m hinv hlsSz hlk
      rcases hinv with ⟨hpres, hmsz, hfrM, htmp, hopad⟩
      have hl1 : ls[1]? = some (.i32 (BitVec.ofNat 32 skPtr)) := by rw [hpres 1 (by decide), hlSk]
      have hl7 : ls[7]? = some (.i32 (BitVec.ofNat 32 n)) := by rw [hpres 7 (by decide), hlN]
      have hskm : readBytes m (skPtr + n) n = skPrf := by
        rw [readBytes_frame2 hfrM (Or.inr (by simp [ADDR_STR_TMP]; omega))
          (Or.inr (by simp [ADDR_STR_HMAC_OPAD]; omega)), hrbSk]
      have hkb : memLoad8 m (skPtr + n + k) = .ok skPrf[k]! := by
        have hskm' : readBytes m (skPtr + n) skPrf.length = skPrf := by rwa [hskLen]
        have h1 := memLoad8_of_readBytes (hbound := by omega) hskm' (by omega : k < skPrf.length)
        simpa [getElem!_pos skPrf k (by omega)] using h1
      let b : BitVec 8 := skPrf[k]!
      let ls1 := ls.set! 10 (.i32 (b.zeroExtend 32))
      obtain ⟨m1, hs1, hsz1, hfr1, hld1⟩ := memStore8_ok (m := m) (addr := ADDR_STR_TMP + k)
        (v := b ^^^ 0x36#8) (by simp [ADDR_STR_TMP]; omega)
      obtain ⟨m2, hs2, hsz2, hfr2, hld2⟩ := memStore8_ok (m := m1) (addr := ADDR_STR_HMAC_OPAD + k)
        (v := b ^^^ 0x5c#8) (by simp [ADDR_STR_HMAC_OPAD]; omega)
      have hfr12 : MemEqOutside2 mem m2 ADDR_STR_TMP (ADDR_STR_TMP + n) ADDR_STR_HMAC_OPAD (ADDR_STR_HMAC_OPAD + n) := by
        refine ⟨by omega, fun i hi1 hi2 hm0 hm2 => ?_⟩
        have hm' : i < m.size := by omega
        have hm1 : i < m1.size := by omega
        have ha := hfrM.2 i hi1 hi2 hm0 hm'
        have hb := hfr1.2 i (by omega) hm' hm1
        have hc := hfr2.2 i (by omega) hm1 hm2
        exact ha.trans (hb.trans hc)
      have htmp' : ∀ j < bsize, memLoad8 m2 (ADDR_STR_TMP + j) = .ok (if j < k + 1 then skPrf[j]! ^^^ 0x36#8 else 0x36#8) := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          have hlt1 : ADDR_STR_TMP + j < m1.size := by simp [ADDR_STR_TMP]; omega
          have hlt2 : ADDR_STR_TMP + j < m2.size := by omega
          have heq := hfr2.2 (ADDR_STR_TMP + j) (Or.inr (by simp [ADDR_STR_TMP, ADDR_STR_HMAC_OPAD]; omega)) hlt1 hlt2
          simp only [memLoad8, hlt1, ↓reduceDIte] at hld1
          have hval : m2[ADDR_STR_TMP + j] = b ^^^ 0x36#8 := by rw [← heq]; exact Except.ok.inj hld1
          simp [memLoad8, hlt2, hval, b]
        · have hltm : ADDR_STR_TMP + j < m.size := by simp [ADDR_STR_TMP]; omega
          have hlt1 : ADDR_STR_TMP + j < m1.size := by omega
          have hlt2 : ADDR_STR_TMP + j < m2.size := by omega
          have heq1 := hfr1.2 (ADDR_STR_TMP + j) (by omega) hltm hlt1
          have heq2 := hfr2.2 (ADDR_STR_TMP + j) (Or.inr (by simp [ADDR_STR_TMP, ADDR_STR_HMAC_OPAD]; omega)) hlt1 hlt2
          have hprev := htmp j hj
          simp only [memLoad8, hltm, ↓reduceDIte] at hprev
          have hval : m2[ADDR_STR_TMP + j] = (if j < k then skPrf[j]! ^^^ 0x36#8 else 0x36#8) := by
            rw [← heq2, ← heq1]; exact Except.ok.inj hprev
          have hiff : (j < k + 1) ↔ (j < k) := by omega
          simp [memLoad8, hlt2, hval, hiff]
      have hopad' : ∀ j < bsize, memLoad8 m2 (ADDR_STR_HMAC_OPAD + j) = .ok (if j < k + 1 then skPrf[j]! ^^^ 0x5c#8 else 0x5c#8) := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk; simp [hld2, b]
        · have hltm : ADDR_STR_HMAC_OPAD + j < m.size := by simp [ADDR_STR_HMAC_OPAD]; omega
          have hlt1 : ADDR_STR_HMAC_OPAD + j < m1.size := by omega
          have hlt2 : ADDR_STR_HMAC_OPAD + j < m2.size := by omega
          have heq1 := hfr1.2 (ADDR_STR_HMAC_OPAD + j) (Or.inl (by simp [ADDR_STR_TMP, ADDR_STR_HMAC_OPAD]; omega)) hltm hlt1
          have heq2 := hfr2.2 (ADDR_STR_HMAC_OPAD + j) (by omega) hlt1 hlt2
          have hprev := hopad j hj
          simp only [memLoad8, hltm, ↓reduceDIte] at hprev
          have hval : m2[ADDR_STR_HMAC_OPAD + j] = (if j < k then skPrf[j]! ^^^ 0x5c#8 else 0x5c#8) := by
            rw [← heq2, ← heq1]; exact Except.ok.inj hprev
          have hiff : (j < k + 1) ↔ (j < k) := by omega
          simp [memLoad8, hlt2, hval, hiff]
      have htrunc : ∀ (c : BitVec 8), ((b.zeroExtend 32) ^^^ BitVec.ofNat 32 c.toNat).truncate 8 = b ^^^ c := by
        intro c
        apply BitVec.eq_of_toNat_eq
        have hb8 : b.toNat < 256 := b.isLt
        have hc8 : c.toNat < 256 := c.isLt
        have hxorLt : b.toNat ^^^ c.toNat < 256 := Nat.xor_lt_two_pow (n := 8) hb8 hc8
        have h1 : (b.zeroExtend 32).toNat = b.toNat := by
          rw [BitVec.zeroExtend, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (BitVec.ofNat 32 c.toNat).toNat = c.toNat := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_xor, h1, h2]
        exact Nat.mod_eq_of_lt hxorLt
      have hst : Steps slhDsaModule { stack := [], locals := ls, mem := m }
          [ .localGet 1, .localGet 7, .i32Add, .localGet 9, .i32Add, .i32Load8U 0, .localSet 10,
            u32 ADDR_STR_TMP, .localGet 9, .i32Add, .localGet 10, u32 0x36, .i32Xor, .i32Store8 0,
            u32 ADDR_STR_HMAC_OPAD, .localGet 9, .i32Add, .localGet 10, u32 0x5C, .i32Xor, .i32Store8 0 ]
          .normal { stack := [], locals := ls1, mem := m2 }
          [.load (skPtr + n + k) 1, .store (ADDR_STR_TMP + k) 1, .store (ADDR_STR_HMAC_OPAD + k) 1] := by
        apply step_localGet hl1; apply step_localGet hl7; apply step_i32Add; rw [bv32_add]
        apply step_localGet hlk; apply step_i32Add; rw [bv32_add]
        have ha1 : skPtr + n + k < 2 ^ 32 := by omega
        apply step_i32Load8U0 ha1 hkb
        apply step_localSet (by omega)
        have hlk1 : ls1[9]? = some (.i32 (BitVec.ofNat 32 k)) := by
          simp only [ls1]; rw [getElem?_set!_ne (by decide)]; exact hlk
        have hl11 : ls1[10]? = some (.i32 (b.zeroExtend 32)) := by
          simp only [ls1]; rw [getElem?_set!_eq (by omega)]
        apply step_u32; apply step_localGet hlk1; apply step_i32Add; rw [bv32_add]
        apply step_localGet hl11; apply step_u32; apply step_i32Xor
        have ha2 : ADDR_STR_TMP + k < 2 ^ 32 := by simp [ADDR_STR_TMP]; omega
        have ht1 := htrunc 0x36#8
        have hs1' : memStore8 m (ADDR_STR_TMP + k) ((b.zeroExtend 32 ^^^ BitVec.ofNat 32 0x36).truncate 8) = .ok m1 := by
          simpa [ht1] using hs1
        apply step_i32Store80 ha2 hs1'
        apply step_u32; apply step_localGet hlk1; apply step_i32Add; rw [bv32_add]
        apply step_localGet hl11; apply step_u32; apply step_i32Xor
        have ha3 : ADDR_STR_HMAC_OPAD + k < 2 ^ 32 := by simp [ADDR_STR_HMAC_OPAD]; omega
        have ht2 := htrunc 0x5c#8
        have hs2' : memStore8 m1 (ADDR_STR_HMAC_OPAD + k) ((b.zeroExtend 32 ^^^ BitVec.ofNat 32 0x5C).truncate 8) = .ok m2 := by
          simpa [ht2] using hs2
        apply step_i32Store80 ha3 hs2'
        exact steps_nil _ _
      refine ⟨ls1, m2, hst, by simp [ls1, hlsSz], ?_, ?_, by omega, hfr12, htmp', hopad'⟩
      · simp only [ls1]; rw [getElem?_set!_ne (by decide)]; exact hlk
      · intro idx hidx
        rw [getElem?_set!_ne (by omega)]
        simp only [ls1]; rw [getElem?_set!_ne (by omega)]; exact hpres idx hidx)
    hlocSz
    (by
      refine ⟨fun idx hidx => ?_, hsz, memEqOutside2_refl _ _ _ _ _,
        fun j hj => by simpa using htmp0 j hj,
        fun j hj => by simpa using hopad0 j hj⟩
      rw [getElem?_set!_ne (by omega)])
  obtain ⟨locs', mem', hst, hlsz', _, hpres', hmsz', hfr', htmp', hopad'⟩ := hloop
  refine ⟨locs', mem', hst, hlsz', hpres', hmsz', hfr',
    readBytes_hmacPad_of_load8 (by omega) (by simpa [hskLen] using htmp'),
    readBytes_hmacPad_of_load8 (by omega) (by simpa [hskLen] using hopad')⟩

private def prfInitBranchInstr : Instr :=
  .ifElse [
    .call FN_SHAKE256_STREAM_INIT,
    .localGet 1, .localGet 7, .i32Add, .localGet 7, .call FN_SHAKE256_STREAM_UPDATE,
    .localGet 2, .localGet 7, .call FN_SHAKE256_STREAM_UPDATE,
    .localGet 5, .ifElse [
      u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
      u32 (ADDR_STR_TMP + 1), .localGet 4, .i32Store8 0,
      u32 ADDR_STR_TMP, u32 2, .call FN_SHAKE256_STREAM_UPDATE,
      .localGet 3, .localGet 4, .call FN_SHAKE256_STREAM_UPDATE
    ] []
  ] ([
    .localGet 7, u32 16, .i32Eq, .ifElse [u32 64, .localSet 11] [u32 128, .localSet 11],
    u32 ADDR_STR_TMP, u32 0x36, .localGet 11, .memoryFill,
    u32 ADDR_STR_HMAC_OPAD, u32 0x5C, .localGet 11, .memoryFill
  ] ++
  wasmFor 9 [.localGet 7] [
    .localGet 1, .localGet 7, .i32Add, .localGet 9, .i32Add, .i32Load8U 0, .localSet 10,
    u32 ADDR_STR_TMP, .localGet 9, .i32Add, .localGet 10, u32 0x36, .i32Xor, .i32Store8 0,
    u32 ADDR_STR_HMAC_OPAD, .localGet 9, .i32Add, .localGet 10, u32 0x5C, .i32Xor, .i32Store8 0
  ] ++ [
    .localGet 7, u32 16, .i32Eq, .ifElse [
      .call FN_SHA256_STREAM_INIT,
      u32 ADDR_STR_TMP, u32 64, .call FN_SHA256_STREAM_UPDATE,
      .localGet 2, .localGet 7, .call FN_SHA256_STREAM_UPDATE,
      .localGet 5, .ifElse [
        u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
        u32 (ADDR_STR_TMP + 1), .localGet 4, .i32Store8 0,
        u32 ADDR_STR_TMP, u32 2, .call FN_SHA256_STREAM_UPDATE,
        .localGet 3, .localGet 4, .call FN_SHA256_STREAM_UPDATE
      ] []
    ] [
      .call FN_SHA512_STREAM_INIT,
      u32 ADDR_STR_TMP, u32 128, .call FN_SHA512_STREAM_UPDATE,
      .localGet 2, .localGet 7, .call FN_SHA512_STREAM_UPDATE,
      .localGet 5, .ifElse [
        u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
        u32 (ADDR_STR_TMP + 1), .localGet 4, .i32Store8 0,
        u32 ADDR_STR_TMP, u32 2, .call FN_SHA512_STREAM_UPDATE,
        .localGet 3, .localGet 4, .call FN_SHA512_STREAM_UPDATE
      ] []
    ]
  ])

theorem fnSlhPrfmsgInit_verified (pid : Nat) (hpid : pid < 12) (mem : Mem)
    (sk rand ctx : Spec.Bytes) (useCtx : Nat)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (huse : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hskLen : sk.length = 4 * (paramOfId pid).n)
    (hrandLen : rand.length = (paramOfId pid).n)
    (hskBytes : readBytes mem IO_SK (4 * (paramOfId pid).n) = sk)
    (hrandBytes : readBytes mem IO_RAND (paramOfId pid).n = rand)
    (hctxBytes : useCtx = 1 → readBytes mem IO_CTX ctx.length = ctx) :
    ∃ mem',
      RunsExport slhDsaModule "slh_prfmsg_init"
        ([pid, IO_SK, IO_RAND, IO_CTX, ctx.length, useCtx].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (prfInitTrace pid ctx.length useCtx) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      StreamPrfInv pid sk rand ctx useCtx [] mem' := by
  let p := paramOfId pid
  have hp_eq : paramOfId pid = p := rfl
  have hprops := paramOfId_stream_props hpid
  simp only [hp_eq] at hprops hskLen hrandLen hskBytes hrandBytes
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hbase32 : base < 2 ^ 32 := by simp only [base, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hrow := hconst.2.2 pid hpid
  have hNLoad : memLoad32LE mem (base + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) := hrow.2.1
  have hFamLoad : memLoad32LE mem (base + P_OFF_FAMILY) = .ok (BitVec.ofNat 32 (familyBit p)) := hrow.1
  have hskPrfBytes : readBytes mem (IO_SK + p.n) p.n = Spec.block p sk 1 := by
    rw [← hskBytes]
    have h := readBytes_block mem p IO_SK (4 * p.n) 1 (by omega)
    simpa [Nat.one_mul] using h.symm
  have hskPrfLen : (Spec.block p sk 1).length = p.n := by
    simp [Spec.block]; omega
  have hnBound : p.n ≤ 32 := by rcases hprops.1 with h | h | h <;> omega
  have hctxBound : ctx.length ≤ 255 := by
    rcases huse with ⟨_, rfl⟩ | ⟨_, h⟩
    · simp
    · exact h
  let locs0 : Array Val :=
    #[.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 IO_SK), .i32 (BitVec.ofNat 32 IO_RAND),
      .i32 (BitVec.ofNat 32 IO_CTX), .i32 (BitVec.ofNat 32 ctx.length), .i32 (BitVec.ofNat 32 useCtx),
      .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32]
  have hargs : ([pid, IO_SK, IO_RAND, IO_CTX, ctx.length, useCtx].map (fun n => Val.i32 (BitVec.ofNat 32 n)) ++
      fnSlhPrfmsgInit.locals.map defaultVal).toArray = locs0 := rfl
  let locs1 := locs0.set! 6 (.i32 (BitVec.ofNat 32 base))
  let locs2 := locs1.set! 7 (.i32 (BitVec.ofNat 32 p.n))
  let locs3 := locs2.set! 8 (.i32 (BitVec.ofNat 32 (familyBit p)))
  have hpre : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      (setParamBase 0 6 ++ loadParam32 6 P_OFF_N ++ [.localSet 7] ++
       loadParam32 6 P_OFF_FAMILY ++ [.localSet 8])
      .normal { stack := [], locals := locs3, mem := mem }
      [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
    have hp1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 6) .normal { stack := [], locals := locs1, mem := mem } [] :=
      steps_setParamBase (by simp [locs0]) (by simp [locs0])
    have hp2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
        (loadParam32 6 P_OFF_N ++ [.localSet 7] ++ loadParam32 6 P_OFF_FAMILY ++ [.localSet 8])
        .normal { stack := [], locals := locs3, mem := mem }
        [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
      simp only [loadParam32, List.cons_append, List.nil_append]
      have hl6_1 : locs1[6]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs1, locs0]
      have hl6_2 : locs2[6]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs2, locs1, locs0]
      apply step_localGet hl6_1
      apply step_i32Load_off hbase32 hNLoad
      apply step_localSet (by simp [locs1, locs0])
      apply step_localGet hl6_2
      apply step_i32Load_off hbase32 hFamLoad
      apply step_localSet (by simp [locs2, locs1, locs0])
      exact steps_nil _ _
    simpa [List.append_assoc] using steps_append0 hp1 hp2
  cases hfam : p.family with
  | shake =>
    have hfamBit : familyBit p = 1 := hprops.2.2.2.2.2.1.mp hfam
    obtain ⟨m1, hinit, hst1, hsz1, hfr1⟩ := fnShake256StreamInit_verified mem (by omega) hconst
    have hsk1 : readBytes m1 (IO_SK + p.n) p.n = Spec.block p sk 1 := by
      rw [readBytes_frame hfr1 (Or.inr (by simp [ADDR_STR_KECCAK_POS, IO_SK]; omega)), hskPrfBytes]
    obtain ⟨m2, hup1, hst2, hsz2, hfr2⟩ :=
      fnShake256StreamUpdate_verified (IO_SK + p.n) p.n m1 [] (Spec.block p sk 1) hst1
        (by simp [IO_SK]; omega) (by simp [IO_SK]; omega)
        (Or.inr (by simp [IO_SK]; omega)) (Or.inr (by simp [ADDR_STR_KECCAK_POS, IO_SK]; omega))
        (by simp; omega) hsk1
    have hfr12 : MemEqOutside mem m2 FULL_SCRATCH_BASE IO_BASE :=
      memEqOutside_trans_same
        (memEqOutside_widen hfr1 (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]) (by simp [ADDR_STR_KECCAK_POS, IO_BASE]))
        (memEqOutside2_widen hfr2 (by omega) (by simp [IO_BASE])
          (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]) (by simp [ADDR_STR_KECCAK_POS, IO_BASE]))
    have hrand2 : readBytes m2 IO_RAND p.n = rand := by
      rw [readBytes_frame hfr12 (Or.inr (by simp [IO_RAND, IO_BASE])), hrandBytes]
    have hst2' : Shake256StreamState m2 (Spec.block p sk 1) := by simpa using hst2
    obtain ⟨m3, hup2, hst3, hsz3, hfr3⟩ :=
      fnShake256StreamUpdate_verified IO_RAND p.n m2 (Spec.block p sk 1) rand hst2'
        (by simp [IO_RAND]; omega) (by simp [IO_RAND]; omega)
        (Or.inr (by simp [IO_RAND])) (Or.inr (by simp [ADDR_STR_KECCAK_POS, IO_RAND]))
        (by omega) hrand2
    have hfr13 : MemEqOutside mem m3 FULL_SCRATCH_BASE IO_BASE :=
      memEqOutside_trans_same hfr12
        (memEqOutside2_widen hfr3 (by omega) (by simp [IO_BASE])
          (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]) (by simp [ADDR_STR_KECCAK_POS, IO_BASE]))
    have hctx3 : useCtx = 1 → readBytes m3 IO_CTX ctx.length = ctx := by
      intro hu; rw [readBytes_frame hfr13 (Or.inr (by simp [IO_CTX, IO_BASE])), hctxBytes hu]
    have hlen3 : (Spec.block p sk 1 ++ rand).length = 2 * p.n := by simp [hskPrfLen, hrandLen]; omega
    obtain ⟨m4, hctxSt, hsz4, hfr4, hst4⟩ :=
      steps_ctxUpdate_shake (useCtxLoc := 5) (ctxPtrLoc := 3) (ctxLenLoc := 4)
        (stk := []) (locs := locs3) (mem := m3) (acc := Spec.block p sk 1 ++ rand) (ctx := ctx)
        (ctxPtr := IO_CTX) (useCtx := useCtx) huse
        (by simp [locs3, locs2, locs1, locs0])
        (by simp [locs3, locs2, locs1, locs0])
        (by simp [locs3, locs2, locs1, locs0])
        (by omega) (by simp [IO_CTX]) (by simp [IO_CTX]; omega) hctx3 hst3 (by rw [hlen3]; omega)
    have hfrAll : MemEqOutside mem m4 FULL_SCRATCH_BASE IO_BASE :=
      memEqOutside_trans_same hfr13
        (memEqOutside2_widen hfr4 (by omega) (by simp [IO_BASE])
          (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE]))
    have hbranch : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        [.localGet 8, prfInitBranchInstr]
        .normal { stack := [], locals := locs3, mem := m4 }
        ([.br true] ++ shake256StreamInitTrace ++
          shake256StreamUpdateTrace 0 (IO_SK + p.n) p.n ++
          shake256StreamUpdateTrace (p.n % 136) IO_RAND p.n ++
          ctxUpdateTraceShake (2 * p.n) IO_CTX ctx.length useCtx) := by
      have hl8 : locs3[8]? = some (.i32 1#32) := by simp [locs3, locs2, locs1, locs0, hfamBit]
      have hl1 : locs3[1]? = some (.i32 (BitVec.ofNat 32 IO_SK)) := by simp [locs3, locs2, locs1, locs0]
      have hl2 : locs3[2]? = some (.i32 (BitVec.ofNat 32 IO_RAND)) := by simp [locs3, locs2, locs1, locs0]
      have hl7 : locs3[7]? = some (.i32 (BitVec.ofNat 32 p.n)) := by simp [locs3, locs2, locs1, locs0]
      apply step_localGet hl8
      simp only [prfInitBranchInstr]
      apply steps_if_true_normal (by decide)
      have hc1 : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
          [.call FN_SHAKE256_STREAM_INIT] .normal { stack := [], locals := locs3, mem := m1 }
          shake256StreamInitTrace := hinit [] locs3
      have hc2 : Steps slhDsaModule { stack := [], locals := locs3, mem := m1 }
          [.localGet 1, .localGet 7, .i32Add, .localGet 7, .call FN_SHAKE256_STREAM_UPDATE]
          .normal { stack := [], locals := locs3, mem := m2 }
          (shake256StreamUpdateTrace 0 (IO_SK + p.n) p.n) := by
        apply step_localGet hl1; apply step_localGet hl7; apply step_i32Add; rw [bv32_add]
        apply step_localGet hl7; exact hup1 [] locs3
      have hc3 : Steps slhDsaModule { stack := [], locals := locs3, mem := m2 }
          [.localGet 2, .localGet 7, .call FN_SHAKE256_STREAM_UPDATE]
          .normal { stack := [], locals := locs3, mem := m3 }
          (shake256StreamUpdateTrace (p.n % 136) IO_RAND p.n) := by
        apply step_localGet hl2; apply step_localGet hl7
        simpa [hskPrfLen] using hup2 [] locs3
      have hc4 : Steps slhDsaModule { stack := [], locals := locs3, mem := m3 }
          (ctxUpdateInstrs 5 3 4 FN_SHAKE256_STREAM_UPDATE)
          .normal { stack := [], locals := locs3, mem := m4 }
          (ctxUpdateTraceShake (2 * p.n) IO_CTX ctx.length useCtx) := by
        simpa [hlen3] using hctxSt
      have hall := steps_append (steps_append (steps_append hc1 hc2) hc3) hc4
      simpa [ctxUpdateInstrs, List.append_assoc] using hall
    have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        fnSlhPrfmsgInit.body .normal { stack := [], locals := locs3, mem := m4 }
        (prfInitTrace pid ctx.length useCtx) := by
      have htot := steps_append hpre hbranch
      simpa [fnSlhPrfmsgInit, prfInitBranchInstr, prfInitTrace, hp_eq, base, hfam, List.append_assoc] using htot
    refine ⟨m4, ?_, hst4.2.1, hsz4, hfrAll, ?_⟩
    · exact runsExport_of_steps
        (args := [pid, IO_SK, IO_RAND, IO_CTX, ctx.length, useCtx].map (fun n => .i32 (BitVec.ofNat 32 n)))
        (resVals := []) (rest := [])
        slhDsaModule_export_prfmsg_init slhDsaModule_func_prfmsg_init
        rfl (Or.inl rfl) hbody rfl rfl
    · simp only [StreamPrfInv, hp_eq, hfam]
      exact ⟨hskLen, hrandLen, by simpa [List.append_assoc] using hst4⟩
  | sha2 =>
    have hfamBit : familyBit p = 0 := hprops.2.2.2.2.2.2.mp hfam
    by_cases hn16 : p.n = 16
    · -- SHA-256 branch (n = 16, bsize = 64)
      let locs4 := locs3.set! 11 (.i32 64#32)
      obtain ⟨m1, hfill1, hsz1, hfr1, hld1⟩ := memFill_ok (m := mem) (dst := ADDR_STR_TMP) (b := 0x36#8) (len := 64)
        (by simp [ADDR_STR_TMP]; omega)
      obtain ⟨m2, hfill2, hsz2, hfr2, hld2⟩ := memFill_ok (m := m1) (dst := ADDR_STR_HMAC_OPAD) (b := 0x5c#8) (len := 64)
        (by simp [ADDR_STR_HMAC_OPAD]; omega)
      have hfr12 : MemEqOutside mem m2 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same
          (memEqOutside_widen hfr1 (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE]))
          (memEqOutside_widen hfr2 (by simp [FULL_SCRATCH_BASE, ADDR_STR_HMAC_OPAD]) (by simp [ADDR_STR_HMAC_OPAD, IO_BASE]))
      have htmp2 : ∀ j < 64, memLoad8 m2 (ADDR_STR_TMP + j) = .ok 0x36#8 := by
        intro j hj
        have hlt1 : ADDR_STR_TMP + j < m1.size := by simp [ADDR_STR_TMP]; omega
        have hlt2 : ADDR_STR_TMP + j < m2.size := by omega
        have heq := hfr2.2 (ADDR_STR_TMP + j) (Or.inr (by simp [ADDR_STR_TMP, ADDR_STR_HMAC_OPAD]; omega)) hlt1 hlt2
        have h1 := hld1 (ADDR_STR_TMP + j) (by omega) (by omega)
        simp only [memLoad8, hlt1, ↓reduceDIte, Except.ok.injEq] at h1
        simp [memLoad8, hlt2, ← heq, h1]
      have hopad2 : ∀ j < 64, memLoad8 m2 (ADDR_STR_HMAC_OPAD + j) = .ok 0x5c#8 := by
        intro j hj
        exact hld2 (ADDR_STR_HMAC_OPAD + j) (by omega) (by omega)
      have hsk2 : readBytes m2 (IO_SK + 16) 16 = Spec.block p sk 1 := by
        rw [readBytes_frame hfr12 (Or.inr (by simp [IO_SK, IO_BASE])), ← hn16, hskPrfBytes]
      obtain ⟨locs5, m3, hxor, hlsz5, hpres5, hsz3, hfr3, hipad3, hopad3⟩ :=
        steps_hmacXorLoop (mem := m2) (locs := locs4) (skPtr := IO_SK) (n := 16) (bsize := 64)
          (skPrf := Spec.block p sk 1) (by omega) (by simp [locs4, locs3, locs2, locs1, locs0])
          (by simp [locs4, locs3, locs2, locs1, locs0])
          (by simp [locs4, locs3, locs2, locs1, locs0, hn16])
          (by decide) (by decide) (by simp [IO_SK]) (by simp [IO_SK]; omega)
          (by omega) hsk2 htmp2 hopad2
      have hfr13 : MemEqOutside mem m3 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr12
          (memEqOutside2_widen hfr3 (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE])
            (by simp [FULL_SCRATCH_BASE, ADDR_STR_HMAC_OPAD]) (by simp [ADDR_STR_HMAC_OPAD, IO_BASE]))
      have hconst3 : SlhConstantsOK m3 := hconst.preserve hfr13 (by omega)
      obtain ⟨m4, hinit, hst4, hsz4, hfr4⟩ := fnSha256StreamInit_verified m3 (by omega) hconst3
      have hipad4 : readBytes m4 ADDR_STR_TMP 64 = hmacPad 64 (Spec.block p sk 1) 0x36#8 := by
        rw [readBytes_frame hfr4 (Or.inr (by simp [ADDR_STR_TMP])), hipad3]
      obtain ⟨m5, hup1, hst5, hsz5, hfr5⟩ :=
        fnSha256StreamUpdate_verified ADDR_STR_TMP 64 (by simp [ADDR_STR_TMP])
          (Or.inr (by simp [ADDR_STR_TMP])) m4 [] (hmacPad 64 (Spec.block p sk 1) 0x36#8)
          (by simp [ADDR_STR_TMP]; omega) (by decide) hipad4 hst4
      have hfr35 : MemEqOutside m3 m5 FULL_SCRATCH_BASE 16496 :=
        memEqOutside_trans_same (memEqOutside_widen hfr4 (by simp [FULL_SCRATCH_BASE]) (by omega)) hfr5
      have hfr15 : MemEqOutside mem m5 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr13 (memEqOutside_widen hfr35 (by omega) (by simp [IO_BASE]))
      have hrand5 : readBytes m5 IO_RAND 16 = rand := by
        rw [readBytes_frame hfr15 (Or.inr (by simp [IO_RAND, IO_BASE])), ← hn16, hrandBytes]
      have hst5' : Sha256StreamState m5 (hmacPad 64 (Spec.block p sk 1) 0x36#8) := by simpa using hst5
      have hipadLen : (hmacPad 64 (Spec.block p sk 1) 0x36#8).length = 64 :=
        hmacPad_length 64 _ _ (by omega)
      obtain ⟨m6, hup2, hst6, hsz6, hfr6⟩ :=
        fnSha256StreamUpdate_verified IO_RAND 16 (by simp [IO_RAND]) (Or.inr (by simp [IO_RAND]))
          m5 (hmacPad 64 (Spec.block p sk 1) 0x36#8) rand
          (by simp [IO_RAND]; omega) (by rw [hipadLen]; decide) hrand5 hst5'
      have hfr36 : MemEqOutside m3 m6 FULL_SCRATCH_BASE 16496 :=
        memEqOutside_trans_same hfr35 hfr6
      have hfr16 : MemEqOutside mem m6 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr13 (memEqOutside_widen hfr36 (by omega) (by simp [IO_BASE]))
      have hctx6 : useCtx = 1 → readBytes m6 IO_CTX ctx.length = ctx := by
        intro hu; rw [readBytes_frame hfr16 (Or.inr (by simp [IO_CTX, IO_BASE])), hctxBytes hu]
      have hlen6 : (hmacPad 64 (Spec.block p sk 1) 0x36#8 ++ rand).length = 80 := by
        simp [hipadLen, hrandLen]; omega
      obtain ⟨m7, hctxSt, hsz7, hfr7, hst7⟩ :=
        steps_ctxUpdate_sha256 (useCtxLoc := 5) (ctxPtrLoc := 3) (ctxLenLoc := 4)
          (stk := []) (locs := locs5) (mem := m6)
          (acc := hmacPad 64 (Spec.block p sk 1) 0x36#8 ++ rand) (ctx := ctx)
          (ctxPtr := IO_CTX) (useCtx := useCtx) huse
          (by rw [hpres5 5 (by decide)]; simp [locs4, locs3, locs2, locs1, locs0])
          (by rw [hpres5 3 (by decide)]; simp [locs4, locs3, locs2, locs1, locs0])
          (by rw [hpres5 4 (by decide)]; simp [locs4, locs3, locs2, locs1, locs0])
          (by omega) (by simp [IO_CTX]) (by simp [IO_CTX]; omega) hctx6 hst6 (by rw [hlen6]; omega)
      have hopad7 : readBytes m7 ADDR_STR_HMAC_OPAD 64 = hmacPad 64 (Spec.block p sk 1) 0x5c#8 := by
        rw [readBytes_frame2 hfr7 (Or.inr (by simp [ADDR_STR_HMAC_OPAD]))
              (Or.inl (by simp [ADDR_STR_HMAC_OPAD, ADDR_STR_TMP])),
            readBytes_frame hfr36 (Or.inr (by simp [ADDR_STR_HMAC_OPAD])), hopad3]
      have hfrAll : MemEqOutside mem m7 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr16
          (memEqOutside2_widen hfr7 (by omega) (by simp [IO_BASE])
            (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE]))
      have hbranch : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
          [.localGet 8, prfInitBranchInstr]
          .normal { stack := [], locals := locs5, mem := m7 }
          ([.br false, .br true, .fill ADDR_STR_TMP 64, .fill ADDR_STR_HMAC_OPAD 64] ++
            hmacXorLoopTrace IO_SK 16 ++ [.br true] ++
            sha256StreamInitTrace ++
            sha256StreamUpdateTrace 0 ADDR_STR_TMP 64 ++
            sha256StreamUpdateTrace 0 IO_RAND 16 ++
            ctxUpdateTraceSha256 80 IO_CTX ctx.length useCtx) := by
        have hl8 : locs3[8]? = some (.i32 0#32) := by simp [locs3, locs2, locs1, locs0, hfamBit]
        have hl7_3 : locs3[7]? = some (.i32 16#32) := by simp [locs3, locs2, locs1, locs0, hn16]
        have hl11_4 : locs4[11]? = some (.i32 64#32) := by simp [locs4, locs3, locs2, locs1, locs0]
        apply step_localGet hl8
        simp only [prfInitBranchInstr]
        apply steps_if_false_normal
        have hsA : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
            [.localGet 7, u32 16, .i32Eq, .ifElse [u32 64, .localSet 11] [u32 128, .localSet 11],
             u32 ADDR_STR_TMP, u32 0x36, .localGet 11, .memoryFill,
             u32 ADDR_STR_HMAC_OPAD, u32 0x5C, .localGet 11, .memoryFill]
            .normal { stack := [], locals := locs4, mem := m2 }
            [.br true, .fill ADDR_STR_TMP 64, .fill ADDR_STR_HMAC_OPAD 64] := by
          have hsSet : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
              [.localGet 7, u32 16, .i32Eq, .ifElse [u32 64, .localSet 11] [u32 128, .localSet 11]]
              .normal { stack := [], locals := locs4, mem := mem } [.br true] := by
            apply step_localGet hl7_3; apply step_u32; apply step_i32Eq
            simp only [beq_self_eq_true, ↓reduceIte]
            apply steps_if_true_normal (by decide)
            apply step_u32; apply step_localSet (by simp [locs3, locs2, locs1, locs0])
            exact steps_nil _ _
          have hsFill1 : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
              [u32 ADDR_STR_TMP, u32 0x36, .localGet 11, .memoryFill]
              .normal { stack := [], locals := locs4, mem := m1 } [.fill ADDR_STR_TMP 64] := by
            apply step_u32; apply step_u32; apply step_localGet hl11_4
            have hf1' : memFill mem (BitVec.ofNat 32 ADDR_STR_TMP).toNat ((BitVec.ofNat 32 0x36).truncate 8) (BitVec.ofNat 32 64).toNat = .ok m1 := by
              simpa [ADDR_STR_TMP] using hfill1
            simpa [ADDR_STR_TMP] using step_memFill hf1' (steps_nil _ _)
          have hsFill2 : Steps slhDsaModule { stack := [], locals := locs4, mem := m1 }
              [u32 ADDR_STR_HMAC_OPAD, u32 0x5C, .localGet 11, .memoryFill]
              .normal { stack := [], locals := locs4, mem := m2 } [.fill ADDR_STR_HMAC_OPAD 64] := by
            apply step_u32; apply step_u32; apply step_localGet hl11_4
            have hf2' : memFill m1 (BitVec.ofNat 32 ADDR_STR_HMAC_OPAD).toNat ((BitVec.ofNat 32 0x5C).truncate 8) (BitVec.ofNat 32 64).toNat = .ok m2 := by
              simpa [ADDR_STR_HMAC_OPAD] using hfill2
            simpa [ADDR_STR_HMAC_OPAD] using step_memFill hf2' (steps_nil _ _)
          exact steps_append hsSet (steps_append hsFill1 hsFill2)
        have hsB : Steps slhDsaModule { stack := [], locals := locs5, mem := m3 }
            [.localGet 7, u32 16, .i32Eq, .ifElse
              ([.call FN_SHA256_STREAM_INIT,
                u32 ADDR_STR_TMP, u32 64, .call FN_SHA256_STREAM_UPDATE,
                .localGet 2, .localGet 7, .call FN_SHA256_STREAM_UPDATE] ++
               ctxUpdateInstrs 5 3 4 FN_SHA256_STREAM_UPDATE)
              ([.call FN_SHA512_STREAM_INIT,
                u32 ADDR_STR_TMP, u32 128, .call FN_SHA512_STREAM_UPDATE,
                .localGet 2, .localGet 7, .call FN_SHA512_STREAM_UPDATE] ++
               ctxUpdateInstrs 5 3 4 FN_SHA512_STREAM_UPDATE)]
            .normal { stack := [], locals := locs5, mem := m7 }
            ([.br true] ++ sha256StreamInitTrace ++
              sha256StreamUpdateTrace 0 ADDR_STR_TMP 64 ++
              sha256StreamUpdateTrace 0 IO_RAND 16 ++
              ctxUpdateTraceSha256 80 IO_CTX ctx.length useCtx) := by
          have hl7_5 : locs5[7]? = some (.i32 16#32) := by
            rw [hpres5 7 (by decide)]; simp [locs4, locs3, locs2, locs1, locs0, hn16]
          have hl2_5 : locs5[2]? = some (.i32 (BitVec.ofNat 32 IO_RAND)) := by
            rw [hpres5 2 (by decide)]; simp [locs4, locs3, locs2, locs1, locs0]
          apply step_localGet hl7_5; apply step_u32; apply step_i32Eq
          simp only [beq_self_eq_true, ↓reduceIte]
          apply steps_if_true_normal (by decide)
          have hc1 : Steps slhDsaModule { stack := [], locals := locs5, mem := m3 }
              [.call FN_SHA256_STREAM_INIT] .normal { stack := [], locals := locs5, mem := m4 }
              sha256StreamInitTrace := hinit [] locs5
          have hc2 : Steps slhDsaModule { stack := [], locals := locs5, mem := m4 }
              [u32 ADDR_STR_TMP, u32 64, .call FN_SHA256_STREAM_UPDATE]
              .normal { stack := [], locals := locs5, mem := m5 }
              (sha256StreamUpdateTrace 0 ADDR_STR_TMP 64) := by
            apply step_u32; apply step_u32; exact hup1 [] locs5
          have hc3 : Steps slhDsaModule { stack := [], locals := locs5, mem := m5 }
              [.localGet 2, .localGet 7, .call FN_SHA256_STREAM_UPDATE]
              .normal { stack := [], locals := locs5, mem := m6 }
              (sha256StreamUpdateTrace 0 IO_RAND 16) := by
            apply step_localGet hl2_5; apply step_localGet hl7_5
            simpa [hipadLen] using hup2 [] locs5
          have hc4 : Steps slhDsaModule { stack := [], locals := locs5, mem := m6 }
              (ctxUpdateInstrs 5 3 4 FN_SHA256_STREAM_UPDATE)
              .normal { stack := [], locals := locs5, mem := m7 }
              (ctxUpdateTraceSha256 80 IO_CTX ctx.length useCtx) := by
            simpa [hlen6] using hctxSt
          simpa [List.append_assoc] using steps_append (steps_append (steps_append hc1 hc2) hc3) hc4
        have hall := steps_append (steps_append hsA hxor) hsB
        simpa [ctxUpdateInstrs, List.append_assoc] using hall
      have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          fnSlhPrfmsgInit.body .normal { stack := [], locals := locs5, mem := m7 }
          (prfInitTrace pid ctx.length useCtx) := by
        have htot := steps_append hpre hbranch
        simpa [fnSlhPrfmsgInit, prfInitBranchInstr, prfInitTrace, hp_eq, base, hfam, hn16, List.append_assoc] using htot
      refine ⟨m7, ?_, hst7.2.1, hsz7, hfrAll, ?_⟩
      · exact runsExport_of_steps
          (args := [pid, IO_SK, IO_RAND, IO_CTX, ctx.length, useCtx].map (fun n => .i32 (BitVec.ofNat 32 n)))
          (resVals := []) (rest := [])
          slhDsaModule_export_prfmsg_init slhDsaModule_func_prfmsg_init
          rfl (Or.inl rfl) hbody rfl rfl
      · simp only [StreamPrfInv, hp_eq, hfam, hn16, ↓reduceIte]
        exact ⟨by omega, by omega, by simpa [List.append_assoc] using hst7, hopad7⟩
    · -- SHA-512 branch (n ∈ {24, 32}, bsize = 128)
      have hnNe : (BitVec.ofNat 32 p.n == BitVec.ofNat 32 16) = false := by
        rcases bv32_eq_16_iff (by omega : p.n < 2 ^ 32) with ⟨_, heq⟩ | ⟨h0, _⟩
        · exact absurd heq hn16
        · cases hbeq : (BitVec.ofNat 32 p.n == BitVec.ofNat 32 16)
          · rfl
          · simp [hbeq] at h0
      let locs4 := locs3.set! 11 (.i32 128#32)
      obtain ⟨m1, hfill1, hsz1, hfr1, hld1⟩ := memFill_ok (m := mem) (dst := ADDR_STR_TMP) (b := 0x36#8) (len := 128)
        (by simp [ADDR_STR_TMP]; omega)
      obtain ⟨m2, hfill2, hsz2, hfr2, hld2⟩ := memFill_ok (m := m1) (dst := ADDR_STR_HMAC_OPAD) (b := 0x5c#8) (len := 128)
        (by simp [ADDR_STR_HMAC_OPAD]; omega)
      have hfr12 : MemEqOutside mem m2 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same
          (memEqOutside_widen hfr1 (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE]))
          (memEqOutside_widen hfr2 (by simp [FULL_SCRATCH_BASE, ADDR_STR_HMAC_OPAD]) (by simp [ADDR_STR_HMAC_OPAD, IO_BASE]))
      have htmp2 : ∀ j < 128, memLoad8 m2 (ADDR_STR_TMP + j) = .ok 0x36#8 := by
        intro j hj
        have hlt1 : ADDR_STR_TMP + j < m1.size := by simp [ADDR_STR_TMP]; omega
        have hlt2 : ADDR_STR_TMP + j < m2.size := by omega
        have heq := hfr2.2 (ADDR_STR_TMP + j) (Or.inr (by simp [ADDR_STR_TMP, ADDR_STR_HMAC_OPAD])) hlt1 hlt2
        have h1 := hld1 (ADDR_STR_TMP + j) (by omega) (by omega)
        simp only [memLoad8, hlt1, ↓reduceDIte, Except.ok.injEq] at h1
        simp [memLoad8, hlt2, ← heq, h1]
      have hopad2 : ∀ j < 128, memLoad8 m2 (ADDR_STR_HMAC_OPAD + j) = .ok 0x5c#8 := by
        intro j hj
        exact hld2 (ADDR_STR_HMAC_OPAD + j) (by omega) (by omega)
      have hsk2 : readBytes m2 (IO_SK + p.n) p.n = Spec.block p sk 1 := by
        rw [readBytes_frame hfr12 (Or.inr (by simp [IO_SK, IO_BASE]; omega)), hskPrfBytes]
      obtain ⟨locs5, m3, hxor, hlsz5, hpres5, hsz3, hfr3, hipad3, hopad3⟩ :=
        steps_hmacXorLoop (mem := m2) (locs := locs4) (skPtr := IO_SK) (n := p.n) (bsize := 128)
          (skPrf := Spec.block p sk 1) (by omega) (by simp [locs4, locs3, locs2, locs1, locs0])
          (by simp [locs4, locs3, locs2, locs1, locs0])
          (by simp [locs4, locs3, locs2, locs1, locs0])
          (by omega) (by decide) (by simp [IO_SK]) (by simp [IO_SK]; omega)
          hskPrfLen hsk2 htmp2 hopad2
      have hfr13 : MemEqOutside mem m3 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr12
          (memEqOutside2_widen hfr3 (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE]; omega)
            (by simp [FULL_SCRATCH_BASE, ADDR_STR_HMAC_OPAD]) (by simp [ADDR_STR_HMAC_OPAD, IO_BASE]; omega))
      have hconst3 : SlhConstantsOK m3 := hconst.preserve hfr13 (by omega)
      obtain ⟨m4, hinit, hst4, hsz4, hfr4⟩ := fnSha512StreamInit_verified m3 (by omega) hconst3
      have hipad4 : readBytes m4 ADDR_STR_TMP 128 = hmacPad 128 (Spec.block p sk 1) 0x36#8 := by
        rw [readBytes_frame hfr4 (Or.inr (by simp [ADDR_STR_TMP])), hipad3]
      obtain ⟨m5, hup1, hst5, hsz5, hfr5⟩ :=
        fnSha512StreamUpdate_verified ADDR_STR_TMP 128 (by simp [ADDR_STR_TMP])
          (Or.inr (by simp [ADDR_STR_TMP])) m4 [] (hmacPad 128 (Spec.block p sk 1) 0x36#8)
          (by simp [ADDR_STR_TMP]; omega) (by decide) hipad4 hst4
      have hfr35 : MemEqOutside m3 m5 FULL_SCRATCH_BASE 16720 :=
        memEqOutside_trans_same (memEqOutside_widen hfr4 (by simp [FULL_SCRATCH_BASE]) (by omega))
          (memEqOutside2_widen hfr5 (by simp [FULL_SCRATCH_BASE]) (by omega) (by simp [FULL_SCRATCH_BASE]) (by omega))
      have hfr15 : MemEqOutside mem m5 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr13 (memEqOutside_widen hfr35 (by omega) (by simp [IO_BASE]))
      have hrand5 : readBytes m5 IO_RAND p.n = rand := by
        rw [readBytes_frame hfr15 (Or.inr (by simp [IO_RAND, IO_BASE])), hrandBytes]
      have hst5' : Sha512StreamState m5 (hmacPad 128 (Spec.block p sk 1) 0x36#8) := by simpa using hst5
      have hipadLen : (hmacPad 128 (Spec.block p sk 1) 0x36#8).length = 128 :=
        hmacPad_length 128 _ _ (by omega)
      obtain ⟨m6, hup2, hst6, hsz6, hfr6⟩ :=
        fnSha512StreamUpdate_verified IO_RAND p.n (by simp [IO_RAND]; omega) (Or.inr (by simp [IO_RAND]))
          m5 (hmacPad 128 (Spec.block p sk 1) 0x36#8) rand
          (by simp [IO_RAND]; omega) (by rw [hipadLen]; omega) hrand5 hst5'
      have hfr36 : MemEqOutside m3 m6 FULL_SCRATCH_BASE 16720 :=
        memEqOutside_trans_same hfr35
          (memEqOutside2_widen hfr6 (by simp [FULL_SCRATCH_BASE]) (by omega) (by simp [FULL_SCRATCH_BASE]) (by omega))
      have hfr16 : MemEqOutside mem m6 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr13 (memEqOutside_widen hfr36 (by omega) (by simp [IO_BASE]))
      have hctx6 : useCtx = 1 → readBytes m6 IO_CTX ctx.length = ctx := by
        intro hu; rw [readBytes_frame hfr16 (Or.inr (by simp [IO_CTX, IO_BASE])), hctxBytes hu]
      have hlen6 : (hmacPad 128 (Spec.block p sk 1) 0x36#8 ++ rand).length = 128 + p.n := by
        simp [hipadLen, hrandLen]
      obtain ⟨m7, hctxSt, hsz7, hfr7, hst7⟩ :=
        steps_ctxUpdate_sha512 (useCtxLoc := 5) (ctxPtrLoc := 3) (ctxLenLoc := 4)
          (stk := []) (locs := locs5) (mem := m6)
          (acc := hmacPad 128 (Spec.block p sk 1) 0x36#8 ++ rand) (ctx := ctx)
          (ctxPtr := IO_CTX) (useCtx := useCtx) huse
          (by rw [hpres5 5 (by decide)]; simp [locs4, locs3, locs2, locs1, locs0])
          (by rw [hpres5 3 (by decide)]; simp [locs4, locs3, locs2, locs1, locs0])
          (by rw [hpres5 4 (by decide)]; simp [locs4, locs3, locs2, locs1, locs0])
          (by omega) (by simp [IO_CTX]) (by simp [IO_CTX]; omega) hctx6 hst6 (by rw [hlen6]; omega)
      have hopad7 : readBytes m7 ADDR_STR_HMAC_OPAD 128 = hmacPad 128 (Spec.block p sk 1) 0x5c#8 := by
        rw [readBytes_frame2 hfr7 (Or.inr (by simp [ADDR_STR_HMAC_OPAD]))
              (Or.inl (by simp [ADDR_STR_HMAC_OPAD, ADDR_STR_TMP])),
            readBytes_frame hfr36 (Or.inr (by simp [ADDR_STR_HMAC_OPAD])), hopad3]
      have hfrAll : MemEqOutside mem m7 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr16
          (memEqOutside2_widen hfr7 (by omega) (by simp [IO_BASE])
            (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE]))
      have hbranch : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
          [.localGet 8, prfInitBranchInstr]
          .normal { stack := [], locals := locs5, mem := m7 }
          ([.br false, .br false, .fill ADDR_STR_TMP 128, .fill ADDR_STR_HMAC_OPAD 128] ++
            hmacXorLoopTrace IO_SK p.n ++ [.br false] ++
            sha512StreamInitTrace ++
            sha512StreamUpdateTrace 0 ADDR_STR_TMP 128 ++
            sha512StreamUpdateTrace 0 IO_RAND p.n ++
            ctxUpdateTraceSha512 (128 + p.n) IO_CTX ctx.length useCtx) := by
        have hl8 : locs3[8]? = some (.i32 0#32) := by simp [locs3, locs2, locs1, locs0, hfamBit]
        have hl7_3 : locs3[7]? = some (.i32 (BitVec.ofNat 32 p.n)) := by simp [locs3, locs2, locs1, locs0]
        have hl11_4 : locs4[11]? = some (.i32 128#32) := by simp [locs4, locs3, locs2, locs1, locs0]
        apply step_localGet hl8
        simp only [prfInitBranchInstr]
        apply steps_if_false_normal
        have hsA : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
            [.localGet 7, u32 16, .i32Eq, .ifElse [u32 64, .localSet 11] [u32 128, .localSet 11],
             u32 ADDR_STR_TMP, u32 0x36, .localGet 11, .memoryFill,
             u32 ADDR_STR_HMAC_OPAD, u32 0x5C, .localGet 11, .memoryFill]
            .normal { stack := [], locals := locs4, mem := m2 }
            [.br false, .fill ADDR_STR_TMP 128, .fill ADDR_STR_HMAC_OPAD 128] := by
          have hsSet : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
              [.localGet 7, u32 16, .i32Eq, .ifElse [u32 64, .localSet 11] [u32 128, .localSet 11]]
              .normal { stack := [], locals := locs4, mem := mem } [.br false] := by
            apply step_localGet hl7_3; apply step_u32; apply step_i32Eq
            rw [hnNe]; simp only [Bool.false_eq_true, ↓reduceIte]
            apply steps_if_false_normal
            apply step_u32; apply step_localSet (by simp [locs3, locs2, locs1, locs0])
            exact steps_nil _ _
          have hsFill1 : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
              [u32 ADDR_STR_TMP, u32 0x36, .localGet 11, .memoryFill]
              .normal { stack := [], locals := locs4, mem := m1 } [.fill ADDR_STR_TMP 128] := by
            apply step_u32; apply step_u32; apply step_localGet hl11_4
            have hf1' : memFill mem (BitVec.ofNat 32 ADDR_STR_TMP).toNat ((BitVec.ofNat 32 0x36).truncate 8) (BitVec.ofNat 32 128).toNat = .ok m1 := by
              simpa [ADDR_STR_TMP] using hfill1
            simpa [ADDR_STR_TMP] using step_memFill hf1' (steps_nil _ _)
          have hsFill2 : Steps slhDsaModule { stack := [], locals := locs4, mem := m1 }
              [u32 ADDR_STR_HMAC_OPAD, u32 0x5C, .localGet 11, .memoryFill]
              .normal { stack := [], locals := locs4, mem := m2 } [.fill ADDR_STR_HMAC_OPAD 128] := by
            apply step_u32; apply step_u32; apply step_localGet hl11_4
            have hf2' : memFill m1 (BitVec.ofNat 32 ADDR_STR_HMAC_OPAD).toNat ((BitVec.ofNat 32 0x5C).truncate 8) (BitVec.ofNat 32 128).toNat = .ok m2 := by
              simpa [ADDR_STR_HMAC_OPAD] using hfill2
            simpa [ADDR_STR_HMAC_OPAD] using step_memFill hf2' (steps_nil _ _)
          exact steps_append hsSet (steps_append hsFill1 hsFill2)
        have hsB : Steps slhDsaModule { stack := [], locals := locs5, mem := m3 }
            [.localGet 7, u32 16, .i32Eq, .ifElse
              ([.call FN_SHA256_STREAM_INIT,
                u32 ADDR_STR_TMP, u32 64, .call FN_SHA256_STREAM_UPDATE,
                .localGet 2, .localGet 7, .call FN_SHA256_STREAM_UPDATE] ++
               ctxUpdateInstrs 5 3 4 FN_SHA256_STREAM_UPDATE)
              ([.call FN_SHA512_STREAM_INIT,
                u32 ADDR_STR_TMP, u32 128, .call FN_SHA512_STREAM_UPDATE,
                .localGet 2, .localGet 7, .call FN_SHA512_STREAM_UPDATE] ++
               ctxUpdateInstrs 5 3 4 FN_SHA512_STREAM_UPDATE)]
            .normal { stack := [], locals := locs5, mem := m7 }
            ([.br false] ++ sha512StreamInitTrace ++
              sha512StreamUpdateTrace 0 ADDR_STR_TMP 128 ++
              sha512StreamUpdateTrace 0 IO_RAND p.n ++
              ctxUpdateTraceSha512 (128 + p.n) IO_CTX ctx.length useCtx) := by
          have hl7_5 : locs5[7]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
            rw [hpres5 7 (by decide)]; simp [locs4, locs3, locs2, locs1, locs0]
          have hl2_5 : locs5[2]? = some (.i32 (BitVec.ofNat 32 IO_RAND)) := by
            rw [hpres5 2 (by decide)]; simp [locs4, locs3, locs2, locs1, locs0]
          apply step_localGet hl7_5; apply step_u32; apply step_i32Eq
          rw [hnNe]; simp only [Bool.false_eq_true, ↓reduceIte]
          apply steps_if_false_normal
          have hc1 : Steps slhDsaModule { stack := [], locals := locs5, mem := m3 }
              [.call FN_SHA512_STREAM_INIT] .normal { stack := [], locals := locs5, mem := m4 }
              sha512StreamInitTrace := hinit [] locs5
          have hc2 : Steps slhDsaModule { stack := [], locals := locs5, mem := m4 }
              [u32 ADDR_STR_TMP, u32 128, .call FN_SHA512_STREAM_UPDATE]
              .normal { stack := [], locals := locs5, mem := m5 }
              (sha512StreamUpdateTrace 0 ADDR_STR_TMP 128) := by
            apply step_u32; apply step_u32; exact hup1 [] locs5
          have hc3 : Steps slhDsaModule { stack := [], locals := locs5, mem := m5 }
              [.localGet 2, .localGet 7, .call FN_SHA512_STREAM_UPDATE]
              .normal { stack := [], locals := locs5, mem := m6 }
              (sha512StreamUpdateTrace 0 IO_RAND p.n) := by
            apply step_localGet hl2_5; apply step_localGet hl7_5
            simpa [hipadLen] using hup2 [] locs5
          have hc4 : Steps slhDsaModule { stack := [], locals := locs5, mem := m6 }
              (ctxUpdateInstrs 5 3 4 FN_SHA512_STREAM_UPDATE)
              .normal { stack := [], locals := locs5, mem := m7 }
              (ctxUpdateTraceSha512 (128 + p.n) IO_CTX ctx.length useCtx) := by
            simpa [hlen6] using hctxSt
          simpa [List.append_assoc] using steps_append (steps_append (steps_append hc1 hc2) hc3) hc4
        have hall := steps_append (steps_append hsA hxor) hsB
        simpa [ctxUpdateInstrs, List.append_assoc] using hall
      have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          fnSlhPrfmsgInit.body .normal { stack := [], locals := locs5, mem := m7 }
          (prfInitTrace pid ctx.length useCtx) := by
        have htot := steps_append hpre hbranch
        simpa [fnSlhPrfmsgInit, prfInitBranchInstr, prfInitTrace, hp_eq, base, hfam, hn16, List.append_assoc] using htot
      refine ⟨m7, ?_, hst7.2.1, hsz7, hfrAll, ?_⟩
      · exact runsExport_of_steps
          (args := [pid, IO_SK, IO_RAND, IO_CTX, ctx.length, useCtx].map (fun n => .i32 (BitVec.ofNat 32 n)))
          (resVals := []) (rest := [])
          slhDsaModule_export_prfmsg_init slhDsaModule_func_prfmsg_init
          rfl (Or.inl rfl) hbody rfl rfl
      · simp only [StreamPrfInv, hp_eq, hfam, hn16, ↓reduceIte]
        exact ⟨by omega, by omega, by simpa [List.append_assoc] using hst7, hopad7⟩

/-! ## 7. `slh_prfmsg_final` (FN 36) -/

def prfFinalTrace (pid ctxLen useCtx msgLen : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  let cLen := if useCtx = 0 then 0 else 2 + ctxLen
  [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] ++
  match p.family with
  | .shake =>
    [.br true] ++ shake256StreamFinalTrace ((2 * p.n + cLen + msgLen) % 136) ADDR_SLH_R p.n
  | .sha2 =>
    if p.n = 16 then
      [.br false, .br true] ++
      sha256StreamFinalTrace ((80 + cLen + msgLen) % 64) ADDR_STR_TMP ++
      sha256StreamInitTrace ++
      sha256StreamUpdateTrace 0 ADDR_STR_HMAC_OPAD 64 ++
      sha256StreamUpdateTrace 0 ADDR_STR_TMP 32 ++
      sha256StreamFinalTrace 32 ADDR_HASH_OUT ++
      [.copy ADDR_SLH_R ADDR_HASH_OUT 16]
    else
      [.br false, .br false] ++
      sha512StreamFinalTrace ((128 + p.n + cLen + msgLen) % 128) ADDR_STR_TMP ++
      sha512StreamInitTrace ++
      sha512StreamUpdateTrace 0 ADDR_STR_HMAC_OPAD 128 ++
      sha512StreamUpdateTrace 0 ADDR_STR_TMP 64 ++
      sha512StreamFinalTrace 64 ADDR_HASH_OUT ++
      [.copy ADDR_SLH_R ADDR_HASH_OUT p.n]

private def prfFinalBranchInstr : Instr :=
  .ifElse [
    u32 ADDR_SLH_R, .localGet 2, .call FN_SHAKE256_STREAM_FINAL
  ] [
    .localGet 2, u32 16, .i32Eq, .ifElse [
      u32 ADDR_STR_TMP, .call FN_SHA256_STREAM_FINAL,
      .call FN_SHA256_STREAM_INIT,
      u32 ADDR_STR_HMAC_OPAD, u32 64, .call FN_SHA256_STREAM_UPDATE,
      u32 ADDR_STR_TMP, u32 32, .call FN_SHA256_STREAM_UPDATE,
      u32 ADDR_HASH_OUT, .call FN_SHA256_STREAM_FINAL,
      u32 ADDR_SLH_R, u32 ADDR_HASH_OUT, u32 16, .memoryCopy
    ] [
      u32 ADDR_STR_TMP, .call FN_SHA512_STREAM_FINAL,
      .call FN_SHA512_STREAM_INIT,
      u32 ADDR_STR_HMAC_OPAD, u32 128, .call FN_SHA512_STREAM_UPDATE,
      u32 ADDR_STR_TMP, u32 64, .call FN_SHA512_STREAM_UPDATE,
      u32 ADDR_HASH_OUT, .call FN_SHA512_STREAM_FINAL,
      u32 ADDR_SLH_R, u32 ADDR_HASH_OUT, .localGet 2, .memoryCopy
    ]
  ]

theorem fnSlhPrfmsgFinal_verified (pid : Nat) (hpid : pid < 12) (mem : Mem)
    (sk rand ctx msg : Spec.Bytes) (useCtx : Nat)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (huse : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hmsgMax : msg.length < 2 ^ 56)
    (hinv : StreamPrfInv pid sk rand ctx useCtx msg mem) :
    let p := paramOfId pid
    let fullMsg := if useCtx = 0 then msg else Spec.withContext msg ctx
    ∃ mem',
      RunsExport slhDsaModule "slh_prfmsg_final"
        ([pid].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (prfFinalTrace pid ctx.length useCtx msg.length) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      PrfDoneInv pid (Spec.PRFmsg p (Spec.block p sk 1) rand fullMsg) mem' := by
  intro p fullMsg
  have hp_eq : paramOfId pid = p := rfl
  have _ := huse
  have _ := hmsgMax
  have hprops := paramOfId_stream_props hpid
  simp only [hp_eq] at hprops
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hbase32 : base < 2 ^ 32 := by simp only [base, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hrow := hconst.2.2 pid hpid
  have hNLoad : memLoad32LE mem (base + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) := hrow.2.1
  have hFamLoad : memLoad32LE mem (base + P_OFF_FAMILY) = .ok (BitVec.ofNat 32 (familyBit p)) := hrow.1
  simp only [StreamPrfInv, hp_eq] at hinv
  rcases hinv with ⟨hskLen, hrandLen, hst⟩
  have hskPrfLen : (Spec.block p sk 1).length = p.n := by simp [Spec.block]; omega
  have hfullEq : ctxPrefix useCtx ctx ++ msg = fullMsg := ctxPrefix_append_eq useCtx ctx msg
  have hctxLen : (ctxPrefix useCtx ctx).length = if useCtx = 0 then 0 else 2 + ctx.length :=
    ctxPrefix_length useCtx ctx
  have hnBound : p.n ≤ 32 := by rcases hprops.1 with h | h | h <;> omega
  let locs0 : Array Val := #[.i32 (BitVec.ofNat 32 pid), .i32 0#32, .i32 0#32, .i32 0#32]
  have hargs : ([pid].map (fun n => Val.i32 (BitVec.ofNat 32 n)) ++
      fnSlhPrfmsgFinal.locals.map defaultVal).toArray = locs0 := rfl
  let locs1 := locs0.set! 1 (.i32 (BitVec.ofNat 32 base))
  let locs2 := locs1.set! 2 (.i32 (BitVec.ofNat 32 p.n))
  let locs3 := locs2.set! 3 (.i32 (BitVec.ofNat 32 (familyBit p)))
  have hpre : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      (setParamBase 0 1 ++ loadParam32 1 P_OFF_N ++ [.localSet 2] ++
       loadParam32 1 P_OFF_FAMILY ++ [.localSet 3])
      .normal { stack := [], locals := locs3, mem := mem }
      [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
    have hp1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 1) .normal { stack := [], locals := locs1, mem := mem } [] :=
      steps_setParamBase (by simp [locs0]) (by simp [locs0])
    have hp2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
        (loadParam32 1 P_OFF_N ++ [.localSet 2] ++ loadParam32 1 P_OFF_FAMILY ++ [.localSet 3])
        .normal { stack := [], locals := locs3, mem := mem }
        [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
      simp only [loadParam32, List.cons_append, List.nil_append]
      have hl1_1 : locs1[1]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs1, locs0]
      have hl1_2 : locs2[1]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs2, locs1, locs0]
      apply step_localGet hl1_1; apply step_i32Load_off hbase32 hNLoad
      apply step_localSet (by simp [locs1, locs0])
      apply step_localGet hl1_2; apply step_i32Load_off hbase32 hFamLoad
      apply step_localSet (by simp [locs2, locs1, locs0])
      exact steps_nil _ _
    simpa [List.append_assoc] using steps_append0 hp1 hp2
  cases hfam : p.family with
  | shake =>
    have hfamBit : familyBit p = 1 := hprops.2.2.2.2.2.1.mp hfam
    rw [hfam] at hst
    have htotLen : (Spec.block p sk 1 ++ rand ++ (ctxPrefix useCtx ctx ++ msg)).length =
        2 * p.n + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length := by
      simp [hskPrfLen, hrandLen, hctxLen]; omega
    obtain ⟨m1, hfin, hrb1, hc1, hsz1, hfr1⟩ :=
      fnShake256StreamFinal_verified ADDR_SLH_R p.n mem
        (Spec.block p sk 1 ++ rand ++ (ctxPrefix useCtx ctx ++ msg)) hst
        (by simp [ADDR_STR_KECCAK_POS, ADDR_SLH_R])
        (by simp [ADDR_SLH_R]; omega) (by simp [ADDR_SLH_R]; omega)
    have hbranch : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        [.localGet 3, prfFinalBranchInstr]
        .normal { stack := [], locals := locs3, mem := m1 }
        ([.br true] ++ shake256StreamFinalTrace ((2 * p.n + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 136) ADDR_SLH_R p.n) := by
      have hl3 : locs3[3]? = some (.i32 1#32) := by simp [locs3, locs2, locs1, locs0, hfamBit]
      have hl2 : locs3[2]? = some (.i32 (BitVec.ofNat 32 p.n)) := by simp [locs3, locs2, locs1, locs0]
      apply step_localGet hl3
      simp only [prfFinalBranchInstr]
      apply steps_if_true_normal (by decide)
      apply step_u32; apply step_localGet hl2
      rw [← htotLen]; exact hfin [] locs3
    have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        fnSlhPrfmsgFinal.body .normal { stack := [], locals := locs3, mem := m1 }
        (prfFinalTrace pid ctx.length useCtx msg.length) := by
      have htot := steps_append hpre hbranch
      simpa [fnSlhPrfmsgFinal, prfFinalBranchInstr, prfFinalTrace, hp_eq, base, hfam, List.append_assoc] using htot
    refine ⟨m1, ?_, hc1, by omega,
      memEqOutside2_widen hfr1 (by omega) (by simp [ADDR_STR_KECCAK_POS, IO_BASE])
        (by simp [FULL_SCRATCH_BASE, ADDR_SLH_R]) (by simp [ADDR_SLH_R, IO_BASE]; omega),
      ?_⟩
    · exact runsExport_of_steps (args := [pid].map (fun n => .i32 (BitVec.ofNat 32 n)))
        (resVals := []) (rest := [])
        slhDsaModule_export_prfmsg_final slhDsaModule_func_prfmsg_final
        rfl (Or.inl rfl) hbody rfl rfl
    · simp only [PrfDoneInv, Spec.PRFmsg, hp_eq, hfam]
      simpa [hfullEq] using hrb1
  | sha2 =>
    have hfamBit : familyBit p = 0 := hprops.2.2.2.2.2.2.mp hfam
    rw [hfam] at hst
    by_cases hn16 : p.n = 16
    · simp only [hn16, ↓reduceIte] at hst
      rcases hst with ⟨hst0, hopad0⟩
      have hipadLen : (hmacPad 64 (Spec.block p sk 1) 0x36#8).length = 64 :=
        hmacPad_length 64 _ _ (by omega)
      have hopadLen : (hmacPad 64 (Spec.block p sk 1) 0x5c#8).length = 64 :=
        hmacPad_length 64 _ _ (by omega)
      have htotLen : (hmacPad 64 (Spec.block p sk 1) 0x36#8 ++ rand ++ (ctxPrefix useCtx ctx ++ msg)).length =
          80 + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length := by
        simp [hipadLen, hrandLen, hctxLen, hn16]; omega
      let inner := Spec.sha256 (hmacPad 64 (Spec.block p sk 1) 0x36#8 ++ rand ++ (ctxPrefix useCtx ctx ++ msg))
      obtain ⟨m1, hfin1, hrb1, hc1, hsz1, hfr1⟩ :=
        fnSha256StreamFinal_verified ADDR_STR_TMP (by simp [ADDR_STR_TMP])
          (Or.inr (by simp [ADDR_STR_TMP])) mem
          (hmacPad 64 (Spec.block p sk 1) 0x36#8 ++ rand ++ (ctxPrefix useCtx ctx ++ msg))
          (by simp [ADDR_STR_TMP]; omega) hst0
      have hopad1 : readBytes m1 ADDR_STR_HMAC_OPAD 64 = hmacPad 64 (Spec.block p sk 1) 0x5c#8 := by
        rw [readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_STR_HMAC_OPAD]))
              (Or.inl (by simp [ADDR_STR_HMAC_OPAD, ADDR_STR_TMP])), hopad0]
      obtain ⟨m2, hinit2, hst2, hsz2, hfr2⟩ := fnSha256StreamInit_verified m1 (by omega) hc1
      have hopad2 : readBytes m2 ADDR_STR_HMAC_OPAD 64 = hmacPad 64 (Spec.block p sk 1) 0x5c#8 := by
        rw [readBytes_frame hfr2 (Or.inr (by simp [ADDR_STR_HMAC_OPAD])), hopad1]
      have hinner2 : readBytes m2 ADDR_STR_TMP 32 = inner := by
        rw [readBytes_frame hfr2 (Or.inr (by simp [ADDR_STR_TMP])), hrb1]
      obtain ⟨m3, hup3, hst3, hsz3, hfr3⟩ :=
        fnSha256StreamUpdate_verified ADDR_STR_HMAC_OPAD 64 (by simp [ADDR_STR_HMAC_OPAD])
          (Or.inr (by simp [ADDR_STR_HMAC_OPAD])) m2 [] (hmacPad 64 (Spec.block p sk 1) 0x5c#8)
          (by simp [ADDR_STR_HMAC_OPAD]; omega) (by decide) hopad2 hst2
      have hinner3 : readBytes m3 ADDR_STR_TMP 32 = inner := by
        rw [readBytes_frame hfr3 (Or.inr (by simp [ADDR_STR_TMP])), hinner2]
      have hst3' : Sha256StreamState m3 (hmacPad 64 (Spec.block p sk 1) 0x5c#8) := by simpa using hst3
      obtain ⟨m4, hup4, hst4, hsz4, hfr4⟩ :=
        fnSha256StreamUpdate_verified ADDR_STR_TMP 32 (by simp [ADDR_STR_TMP])
          (Or.inr (by simp [ADDR_STR_TMP])) m3 (hmacPad 64 (Spec.block p sk 1) 0x5c#8) inner
          (by simp [ADDR_STR_TMP]; omega) (by rw [hopadLen]; decide) hinner3 hst3'
      have hinnerLen : inner.length = 32 := Wasm.ProofSha256.sha256_len _
      have hlen4 : (hmacPad 64 (Spec.block p sk 1) 0x5c#8 ++ inner).length = 96 := by
        simp [hopadLen, hinnerLen]
      obtain ⟨m5, hfin5, hrb5, hc5, hsz5, hfr5⟩ :=
        fnSha256StreamFinal_verified ADDR_HASH_OUT (by simp [ADDR_HASH_OUT])
          (Or.inr (by simp [ADDR_HASH_OUT])) m4 (hmacPad 64 (Spec.block p sk 1) 0x5c#8 ++ inner)
          (by simp [ADDR_HASH_OUT]; omega) hst4
      obtain ⟨m6, hcp6, hsz6, hfr6, hrb6⟩ :=
        memCopy_ok (m := m5) (dst := ADDR_SLH_R) (src := ADDR_HASH_OUT) (len := 16)
          (by simp [ADDR_HASH_OUT]; omega) (by simp [ADDR_SLH_R]; omega)
      have hrb6' : readBytes m6 ADDR_SLH_R 16 = (Spec.hmacSha256 (Spec.block p sk 1) (rand ++ fullMsg)).take 16 := by
        rw [hrb6, ← readBytes_take_eq m5 ADDR_HASH_OUT 32 16 (by decide), hrb5]
        rw [hmacSha256_eq_pads (by omega)]
        simp [inner, hfullEq, List.append_assoc]
      have hfrAll : MemEqOutside mem m6 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same
          (memEqOutside2_widen hfr1 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE])
            (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE]))
          (memEqOutside_trans_same
            (memEqOutside_widen hfr2 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE]))
            (memEqOutside_trans_same
              (memEqOutside_widen hfr3 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE]))
              (memEqOutside_trans_same
                (memEqOutside_widen hfr4 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE]))
                (memEqOutside_trans_same
                  (memEqOutside2_widen hfr5 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE])
                    (by simp [FULL_SCRATCH_BASE, ADDR_HASH_OUT]) (by simp [ADDR_HASH_OUT, IO_BASE]))
                  (memEqOutside_widen hfr6 (by simp [FULL_SCRATCH_BASE, ADDR_SLH_R]) (by simp [ADDR_SLH_R, IO_BASE]))))))
      have hbranch : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
          [.localGet 3, prfFinalBranchInstr]
          .normal { stack := [], locals := locs3, mem := m6 }
          ([.br false, .br true] ++
            sha256StreamFinalTrace ((80 + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 64) ADDR_STR_TMP ++
            sha256StreamInitTrace ++
            sha256StreamUpdateTrace 0 ADDR_STR_HMAC_OPAD 64 ++
            sha256StreamUpdateTrace 0 ADDR_STR_TMP 32 ++
            sha256StreamFinalTrace 32 ADDR_HASH_OUT ++
            [.copy ADDR_SLH_R ADDR_HASH_OUT 16]) := by
        have hl3 : locs3[3]? = some (.i32 0#32) := by simp [locs3, locs2, locs1, locs0, hfamBit]
        have hl2 : locs3[2]? = some (.i32 16#32) := by simp [locs3, locs2, locs1, locs0, hn16]
        apply step_localGet hl3
        simp only [prfFinalBranchInstr]
        apply steps_if_false_normal
        apply step_localGet hl2; apply step_u32; apply step_i32Eq
        simp only [beq_self_eq_true, ↓reduceIte]
        apply steps_if_true_normal (by decide)
        have hc1 : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
            [u32 ADDR_STR_TMP, .call FN_SHA256_STREAM_FINAL]
            .normal { stack := [], locals := locs3, mem := m1 }
            (sha256StreamFinalTrace ((80 + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 64) ADDR_STR_TMP) := by
          apply step_u32; rw [← htotLen]; exact hfin1 [] locs3
        have hc2 : Steps slhDsaModule { stack := [], locals := locs3, mem := m1 }
            [.call FN_SHA256_STREAM_INIT] .normal { stack := [], locals := locs3, mem := m2 }
            sha256StreamInitTrace := hinit2 [] locs3
        have hc3 : Steps slhDsaModule { stack := [], locals := locs3, mem := m2 }
            [u32 ADDR_STR_HMAC_OPAD, u32 64, .call FN_SHA256_STREAM_UPDATE]
            .normal { stack := [], locals := locs3, mem := m3 }
            (sha256StreamUpdateTrace 0 ADDR_STR_HMAC_OPAD 64) := by
          apply step_u32; apply step_u32; exact hup3 [] locs3
        have hc4 : Steps slhDsaModule { stack := [], locals := locs3, mem := m3 }
            [u32 ADDR_STR_TMP, u32 32, .call FN_SHA256_STREAM_UPDATE]
            .normal { stack := [], locals := locs3, mem := m4 }
            (sha256StreamUpdateTrace 0 ADDR_STR_TMP 32) := by
          apply step_u32; apply step_u32; simpa [hopadLen] using hup4 [] locs3
        have hc5 : Steps slhDsaModule { stack := [], locals := locs3, mem := m4 }
            [u32 ADDR_HASH_OUT, .call FN_SHA256_STREAM_FINAL]
            .normal { stack := [], locals := locs3, mem := m5 }
            (sha256StreamFinalTrace 32 ADDR_HASH_OUT) := by
          apply step_u32; simpa [hlen4] using hfin5 [] locs3
        have hc6 : Steps slhDsaModule { stack := [], locals := locs3, mem := m5 }
            [u32 ADDR_SLH_R, u32 ADDR_HASH_OUT, u32 16, .memoryCopy]
            .normal { stack := [], locals := locs3, mem := m6 }
            [.copy ADDR_SLH_R ADDR_HASH_OUT 16] := by
          apply step_u32; apply step_u32; apply step_u32
          have hcp6' : memCopy m5 (BitVec.ofNat 32 ADDR_SLH_R).toNat (BitVec.ofNat 32 ADDR_HASH_OUT).toNat (BitVec.ofNat 32 16).toNat = .ok m6 := by
            simpa [ADDR_SLH_R, ADDR_HASH_OUT] using hcp6
          simpa [ADDR_SLH_R, ADDR_HASH_OUT] using step_memoryCopy hcp6' (steps_nil _ _)
        simpa [List.append_assoc] using
          steps_append (steps_append (steps_append (steps_append (steps_append hc1 hc2) hc3) hc4) hc5) hc6
      have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          fnSlhPrfmsgFinal.body .normal { stack := [], locals := locs3, mem := m6 }
          (prfFinalTrace pid ctx.length useCtx msg.length) := by
        have htot := steps_append hpre hbranch
        simpa [fnSlhPrfmsgFinal, prfFinalBranchInstr, prfFinalTrace, hp_eq, base, hfam, hn16, List.append_assoc] using htot
      refine ⟨m6, ?_, hc5.preserve hfr6 (by simp [FULL_SCRATCH_BASE, ADDR_SLH_R]), by omega, hfrAll, ?_⟩
      · exact runsExport_of_steps (args := [pid].map (fun n => .i32 (BitVec.ofNat 32 n)))
          (resVals := []) (rest := [])
          slhDsaModule_export_prfmsg_final slhDsaModule_func_prfmsg_final
          rfl (Or.inl rfl) hbody rfl rfl
      · simp only [PrfDoneInv, Spec.PRFmsg, hp_eq, hfam, hn16, ↓reduceIte]
        exact hrb6'
    · -- SHA-512 branch (n ∈ {24, 32})
      simp only [hn16, ↓reduceIte] at hst
      rcases hst with ⟨hst0, hopad0⟩
      have hnNe : (BitVec.ofNat 32 p.n == BitVec.ofNat 32 16) = false := by
        rcases bv32_eq_16_iff (by omega : p.n < 2 ^ 32) with ⟨_, heq⟩ | ⟨h0, _⟩
        · exact absurd heq hn16
        · cases hbeq : (BitVec.ofNat 32 p.n == BitVec.ofNat 32 16)
          · rfl
          · simp [hbeq] at h0
      have hipadLen : (hmacPad 128 (Spec.block p sk 1) 0x36#8).length = 128 :=
        hmacPad_length 128 _ _ (by omega)
      have hopadLen : (hmacPad 128 (Spec.block p sk 1) 0x5c#8).length = 128 :=
        hmacPad_length 128 _ _ (by omega)
      have htotLen : (hmacPad 128 (Spec.block p sk 1) 0x36#8 ++ rand ++ (ctxPrefix useCtx ctx ++ msg)).length =
          128 + p.n + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length := by
        simp [hipadLen, hrandLen, hctxLen]; omega
      let inner := Spec.sha512 (hmacPad 128 (Spec.block p sk 1) 0x36#8 ++ rand ++ (ctxPrefix useCtx ctx ++ msg))
      obtain ⟨m1, hfin1, hrb1, hc1, hsz1, hfr1⟩ :=
        fnSha512StreamFinal_verified ADDR_STR_TMP (by simp [ADDR_STR_TMP])
          (by simp [ADDR_STR_TMP]) mem
          (hmacPad 128 (Spec.block p sk 1) 0x36#8 ++ rand ++ (ctxPrefix useCtx ctx ++ msg))
          (by simp [ADDR_STR_TMP]; omega) hst0
      have hopad1 : readBytes m1 ADDR_STR_HMAC_OPAD 128 = hmacPad 128 (Spec.block p sk 1) 0x5c#8 := by
        rw [readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_STR_HMAC_OPAD]))
              (Or.inl (by simp [ADDR_STR_HMAC_OPAD, ADDR_STR_TMP])), hopad0]
      obtain ⟨m2, hinit2, hst2, hsz2, hfr2⟩ := fnSha512StreamInit_verified m1 (by omega) hc1
      have hopad2 : readBytes m2 ADDR_STR_HMAC_OPAD 128 = hmacPad 128 (Spec.block p sk 1) 0x5c#8 := by
        rw [readBytes_frame hfr2 (Or.inr (by simp [ADDR_STR_HMAC_OPAD])), hopad1]
      have hinner2 : readBytes m2 ADDR_STR_TMP 64 = inner := by
        rw [readBytes_frame hfr2 (Or.inr (by simp [ADDR_STR_TMP])), hrb1]
      obtain ⟨m3, hup3, hst3, hsz3, hfr3⟩ :=
        fnSha512StreamUpdate_verified ADDR_STR_HMAC_OPAD 128 (by simp [ADDR_STR_HMAC_OPAD])
          (Or.inr (by simp [ADDR_STR_HMAC_OPAD])) m2 [] (hmacPad 128 (Spec.block p sk 1) 0x5c#8)
          (by simp [ADDR_STR_HMAC_OPAD]; omega) (by decide) hopad2 hst2
      have hinner3 : readBytes m3 ADDR_STR_TMP 64 = inner := by
        rw [readBytes_frame2 hfr3 (Or.inr (by simp [ADDR_STR_TMP])) (Or.inr (by simp [ADDR_STR_TMP])), hinner2]
      have hst3' : Sha512StreamState m3 (hmacPad 128 (Spec.block p sk 1) 0x5c#8) := by simpa using hst3
      obtain ⟨m4, hup4, hst4, hsz4, hfr4⟩ :=
        fnSha512StreamUpdate_verified ADDR_STR_TMP 64 (by simp [ADDR_STR_TMP])
          (Or.inr (by simp [ADDR_STR_TMP])) m3 (hmacPad 128 (Spec.block p sk 1) 0x5c#8) inner
          (by simp [ADDR_STR_TMP]; omega) (by rw [hopadLen]; decide) hinner3 hst3'
      have hinnerLen : inner.length = 64 := Wasm.ProofSha512.sha512_len _
      have hlen4 : (hmacPad 128 (Spec.block p sk 1) 0x5c#8 ++ inner).length = 192 := by
        simp [hopadLen, hinnerLen]
      obtain ⟨m5, hfin5, hrb5, hc5, hsz5, hfr5⟩ :=
        fnSha512StreamFinal_verified ADDR_HASH_OUT (by simp [ADDR_HASH_OUT])
          (by simp [ADDR_HASH_OUT]) m4 (hmacPad 128 (Spec.block p sk 1) 0x5c#8 ++ inner)
          (by simp [ADDR_HASH_OUT]; omega) hst4
      obtain ⟨m6, hcp6, hsz6, hfr6, hrb6⟩ :=
        memCopy_ok (m := m5) (dst := ADDR_SLH_R) (src := ADDR_HASH_OUT) (len := p.n)
          (by simp [ADDR_HASH_OUT]; omega) (by simp [ADDR_SLH_R]; omega)
      have hrb6' : readBytes m6 ADDR_SLH_R p.n = (Spec.hmacSha512 (Spec.block p sk 1) (rand ++ fullMsg)).take p.n := by
        rw [hrb6, ← readBytes_take_eq m5 ADDR_HASH_OUT 64 p.n (by omega), hrb5]
        rw [hmacSha512_eq_pads (by omega)]
        simp [inner, hfullEq, List.append_assoc]
      have hfrAll : MemEqOutside mem m6 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same
          (memEqOutside2_widen hfr1 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE])
            (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE]))
          (memEqOutside_trans_same
            (memEqOutside_widen hfr2 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE]))
            (memEqOutside_trans_same
              (memEqOutside2_widen hfr3 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE])
                (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE]))
              (memEqOutside_trans_same
                (memEqOutside2_widen hfr4 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE])
                  (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE]))
                (memEqOutside_trans_same
                  (memEqOutside2_widen hfr5 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE])
                    (by simp [FULL_SCRATCH_BASE, ADDR_HASH_OUT]) (by simp [ADDR_HASH_OUT, IO_BASE]))
                  (memEqOutside_widen hfr6 (by simp [FULL_SCRATCH_BASE, ADDR_SLH_R]) (by simp [ADDR_SLH_R, IO_BASE]; omega))))))
      have hbranch : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
          [.localGet 3, prfFinalBranchInstr]
          .normal { stack := [], locals := locs3, mem := m6 }
          ([.br false, .br false] ++
            sha512StreamFinalTrace ((128 + p.n + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 128) ADDR_STR_TMP ++
            sha512StreamInitTrace ++
            sha512StreamUpdateTrace 0 ADDR_STR_HMAC_OPAD 128 ++
            sha512StreamUpdateTrace 0 ADDR_STR_TMP 64 ++
            sha512StreamFinalTrace 64 ADDR_HASH_OUT ++
            [.copy ADDR_SLH_R ADDR_HASH_OUT p.n]) := by
        have hl3 : locs3[3]? = some (.i32 0#32) := by simp [locs3, locs2, locs1, locs0, hfamBit]
        have hl2 : locs3[2]? = some (.i32 (BitVec.ofNat 32 p.n)) := by simp [locs3, locs2, locs1, locs0]
        apply step_localGet hl3
        simp only [prfFinalBranchInstr]
        apply steps_if_false_normal
        apply step_localGet hl2; apply step_u32; apply step_i32Eq
        rw [hnNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply steps_if_false_normal
        have hc1 : Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
            [u32 ADDR_STR_TMP, .call FN_SHA512_STREAM_FINAL]
            .normal { stack := [], locals := locs3, mem := m1 }
            (sha512StreamFinalTrace ((128 + p.n + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 128) ADDR_STR_TMP) := by
          apply step_u32; rw [← htotLen]; exact hfin1 [] locs3
        have hc2 : Steps slhDsaModule { stack := [], locals := locs3, mem := m1 }
            [.call FN_SHA512_STREAM_INIT] .normal { stack := [], locals := locs3, mem := m2 }
            sha512StreamInitTrace := hinit2 [] locs3
        have hc3 : Steps slhDsaModule { stack := [], locals := locs3, mem := m2 }
            [u32 ADDR_STR_HMAC_OPAD, u32 128, .call FN_SHA512_STREAM_UPDATE]
            .normal { stack := [], locals := locs3, mem := m3 }
            (sha512StreamUpdateTrace 0 ADDR_STR_HMAC_OPAD 128) := by
          apply step_u32; apply step_u32; exact hup3 [] locs3
        have hc4 : Steps slhDsaModule { stack := [], locals := locs3, mem := m3 }
            [u32 ADDR_STR_TMP, u32 64, .call FN_SHA512_STREAM_UPDATE]
            .normal { stack := [], locals := locs3, mem := m4 }
            (sha512StreamUpdateTrace 0 ADDR_STR_TMP 64) := by
          apply step_u32; apply step_u32; simpa [hopadLen] using hup4 [] locs3
        have hc5 : Steps slhDsaModule { stack := [], locals := locs3, mem := m4 }
            [u32 ADDR_HASH_OUT, .call FN_SHA512_STREAM_FINAL]
            .normal { stack := [], locals := locs3, mem := m5 }
            (sha512StreamFinalTrace 64 ADDR_HASH_OUT) := by
          apply step_u32; simpa [hlen4] using hfin5 [] locs3
        have hc6 : Steps slhDsaModule { stack := [], locals := locs3, mem := m5 }
            [u32 ADDR_SLH_R, u32 ADDR_HASH_OUT, .localGet 2, .memoryCopy]
            .normal { stack := [], locals := locs3, mem := m6 }
            [.copy ADDR_SLH_R ADDR_HASH_OUT p.n] := by
          apply step_u32; apply step_u32; apply step_localGet hl2
          have hpn32 : (BitVec.ofNat 32 p.n).toNat = p.n := bv32_toNat_lt (by omega)
          have hcp6' : memCopy m5 (BitVec.ofNat 32 ADDR_SLH_R).toNat (BitVec.ofNat 32 ADDR_HASH_OUT).toNat (BitVec.ofNat 32 p.n).toNat = .ok m6 := by
            rw [hpn32]; simpa [ADDR_SLH_R, ADDR_HASH_OUT] using hcp6
          simpa [ADDR_SLH_R, ADDR_HASH_OUT, hpn32] using step_memoryCopy hcp6' (steps_nil _ _)
        simpa [List.append_assoc] using
          steps_append (steps_append (steps_append (steps_append (steps_append hc1 hc2) hc3) hc4) hc5) hc6
      have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          fnSlhPrfmsgFinal.body .normal { stack := [], locals := locs3, mem := m6 }
          (prfFinalTrace pid ctx.length useCtx msg.length) := by
        have htot := steps_append hpre hbranch
        simpa [fnSlhPrfmsgFinal, prfFinalBranchInstr, prfFinalTrace, hp_eq, base, hfam, hn16, List.append_assoc] using htot
      refine ⟨m6, ?_, hc5.preserve hfr6 (by simp [FULL_SCRATCH_BASE, ADDR_SLH_R]), by omega, hfrAll, ?_⟩
      · exact runsExport_of_steps (args := [pid].map (fun n => .i32 (BitVec.ofNat 32 n)))
          (resVals := []) (rest := [])
          slhDsaModule_export_prfmsg_final slhDsaModule_func_prfmsg_final
          rfl (Or.inl rfl) hbody rfl rfl
      · simp only [PrfDoneInv, Spec.PRFmsg, hp_eq, hfam, hn16, ↓reduceIte]
        exact hrb6'


/-! ## 8. `slh_hmsg_init` (FN 37) -/

def hmsgInitTrace (pid rPtr pkPtr ctxPtr ctxLen useCtx useSavedR : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  let pkSeedPtr := if useSavedR = 0 then pkPtr else pkPtr + p.n * 2
  let pkRootPtr := if useSavedR = 0 then pkPtr + p.n else pkPtr + p.n * 3
  [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] ++
  (if useSavedR = 0 then [.br false, .copy ADDR_SLH_R rPtr p.n] else [.br true]) ++
  [.copy ADDR_STR_MGF_SEED ADDR_SLH_R p.n,
   .copy (ADDR_STR_MGF_SEED + p.n) pkSeedPtr p.n] ++
  match p.family with
  | .shake =>
    [.br true] ++
    shake256StreamInitTrace ++
    shake256StreamUpdateTrace 0 ADDR_SLH_R p.n ++
    shake256StreamUpdateTrace (p.n % 136) pkSeedPtr p.n ++
    shake256StreamUpdateTrace ((2 * p.n) % 136) pkRootPtr p.n ++
    ctxUpdateTraceShake (3 * p.n) ctxPtr ctxLen useCtx
  | .sha2 =>
    if p.n = 16 then
      [.br false, .br true] ++
      sha256StreamInitTrace ++
      sha256StreamUpdateTrace 0 ADDR_SLH_R 16 ++
      sha256StreamUpdateTrace 16 pkSeedPtr 16 ++
      sha256StreamUpdateTrace 32 pkRootPtr 16 ++
      ctxUpdateTraceSha256 48 ctxPtr ctxLen useCtx
    else
      [.br false, .br false] ++
      sha512StreamInitTrace ++
      sha512StreamUpdateTrace 0 ADDR_SLH_R p.n ++
      sha512StreamUpdateTrace (p.n % 128) pkSeedPtr p.n ++
      sha512StreamUpdateTrace ((2 * p.n) % 128) pkRootPtr p.n ++
      ctxUpdateTraceSha512 (3 * p.n) ctxPtr ctxLen useCtx

def hmsgInitSignTrace (pid ctxLen useCtx : Nat) : List WasmLeak :=
  hmsgInitTrace pid 0 IO_SK IO_CTX ctxLen useCtx 1

def hmsgInitVerifyTrace (pid ctxLen useCtx : Nat) : List WasmLeak :=
  hmsgInitTrace pid IO_SIG IO_PK IO_CTX ctxLen useCtx 0

private def hmsgInitHashBranchInstr : Instr :=
  .ifElse [
    .call FN_SHAKE256_STREAM_INIT,
    u32 ADDR_SLH_R, .localGet 8, .call FN_SHAKE256_STREAM_UPDATE,
    .localGet 10, .localGet 8, .call FN_SHAKE256_STREAM_UPDATE,
    .localGet 11, .localGet 8, .call FN_SHAKE256_STREAM_UPDATE,
    .localGet 5, .ifElse [
      u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
      u32 (ADDR_STR_TMP + 1), .localGet 4, .i32Store8 0,
      u32 ADDR_STR_TMP, u32 2, .call FN_SHAKE256_STREAM_UPDATE,
      .localGet 3, .localGet 4, .call FN_SHAKE256_STREAM_UPDATE
    ] []
  ] [
    .localGet 8, u32 16, .i32Eq, .ifElse [
      .call FN_SHA256_STREAM_INIT,
      u32 ADDR_SLH_R, .localGet 8, .call FN_SHA256_STREAM_UPDATE,
      .localGet 10, .localGet 8, .call FN_SHA256_STREAM_UPDATE,
      .localGet 11, .localGet 8, .call FN_SHA256_STREAM_UPDATE,
      .localGet 5, .ifElse [
        u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
        u32 (ADDR_STR_TMP + 1), .localGet 4, .i32Store8 0,
        u32 ADDR_STR_TMP, u32 2, .call FN_SHA256_STREAM_UPDATE,
        .localGet 3, .localGet 4, .call FN_SHA256_STREAM_UPDATE
      ] []
    ] [
      .call FN_SHA512_STREAM_INIT,
      u32 ADDR_SLH_R, .localGet 8, .call FN_SHA512_STREAM_UPDATE,
      .localGet 10, .localGet 8, .call FN_SHA512_STREAM_UPDATE,
      .localGet 11, .localGet 8, .call FN_SHA512_STREAM_UPDATE,
      .localGet 5, .ifElse [
        u32 ADDR_STR_TMP, u32 0, .i32Store8 0,
        u32 (ADDR_STR_TMP + 1), .localGet 4, .i32Store8 0,
        u32 ADDR_STR_TMP, u32 2, .call FN_SHA512_STREAM_UPDATE,
        .localGet 3, .localGet 4, .call FN_SHA512_STREAM_UPDATE
      ] []
    ]
  ]

theorem fnSlhHmsgInit_verified (pid rPtr pkPtr ctxPtr useCtx useSavedR : Nat)
    (hpid : pid < 12) (mem : Mem) (r pkSeed pkRoot ctx : Spec.Bytes)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (huse : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hsaved : useSavedR = 0 ∨ useSavedR = 1)
    (hrLen : r.length = (paramOfId pid).n)
    (hpsLen : pkSeed.length = (paramOfId pid).n)
    (hprLen : pkRoot.length = (paramOfId pid).n)
    (hctxPtrLo : IO_BASE ≤ ctxPtr) (hctxPtrHi : ctxPtr + ctx.length ≤ mem.size)
    (hpkPtrLo : IO_BASE ≤ pkPtr) (hpkPtrHi : pkPtr + 4 * (paramOfId pid).n ≤ mem.size)
    (hrPtrBound : useSavedR = 0 → IO_BASE ≤ rPtr ∧ rPtr + (paramOfId pid).n ≤ mem.size)
    (hrBytes : if useSavedR = 0 then readBytes mem rPtr (paramOfId pid).n = r
               else readBytes mem ADDR_SLH_R (paramOfId pid).n = r)
    (hpsBytes : readBytes mem (if useSavedR = 0 then pkPtr else pkPtr + (paramOfId pid).n * 2) (paramOfId pid).n = pkSeed)
    (hprBytes : readBytes mem (if useSavedR = 0 then pkPtr + (paramOfId pid).n else pkPtr + (paramOfId pid).n * 3) (paramOfId pid).n = pkRoot)
    (hctxBytes : useCtx = 1 → readBytes mem ctxPtr ctx.length = ctx) :
    ∃ mem',
      RunsExport slhDsaModule "slh_hmsg_init"
        ([pid, rPtr, pkPtr, ctxPtr, ctx.length, useCtx, useSavedR].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (hmsgInitTrace pid rPtr pkPtr ctxPtr ctx.length useCtx useSavedR) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      StreamHmsgInv pid r pkSeed pkRoot ctx useCtx [] mem' := by
  let p := paramOfId pid
  have hp_eq : paramOfId pid = p := rfl
  have hprops := paramOfId_stream_props hpid
  simp only [hp_eq] at hprops hrLen hpsLen hprLen hpkPtrHi hrPtrBound hrBytes hpsBytes hprBytes
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hbase32 : base < 2 ^ 32 := by simp only [base, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hrow := hconst.2.2 pid hpid
  have hNLoad : memLoad32LE mem (base + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) := hrow.2.1
  have hFamLoad : memLoad32LE mem (base + P_OFF_FAMILY) = .ok (BitVec.ofNat 32 (familyBit p)) := hrow.1
  have hnBound : p.n ≤ 32 := by rcases hprops.1 with h | h | h <;> omega
  have hctxBound : ctx.length ≤ 255 := by
    rcases huse with ⟨_, rfl⟩ | ⟨_, h⟩
    · simp
    · exact h
  let pkSeedPtr := if useSavedR = 0 then pkPtr else pkPtr + p.n * 2
  let pkRootPtr := if useSavedR = 0 then pkPtr + p.n else pkPtr + p.n * 3
  have hpsLo : IO_BASE ≤ pkSeedPtr := by simp only [pkSeedPtr]; split <;> omega
  have hprLo : IO_BASE ≤ pkRootPtr := by simp only [pkRootPtr]; split <;> omega
  have hpsHi : pkSeedPtr + p.n ≤ 4 * 65536 := by simp only [pkSeedPtr]; split <;> omega
  have hprHi : pkRootPtr + p.n ≤ 4 * 65536 := by simp only [pkRootPtr]; split <;> omega
  let locs0 : Array Val :=
    #[.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 rPtr), .i32 (BitVec.ofNat 32 pkPtr),
      .i32 (BitVec.ofNat 32 ctxPtr), .i32 (BitVec.ofNat 32 ctx.length), .i32 (BitVec.ofNat 32 useCtx),
      .i32 (BitVec.ofNat 32 useSavedR), .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32]
  have hargs : ([pid, rPtr, pkPtr, ctxPtr, ctx.length, useCtx, useSavedR].map (fun n => Val.i32 (BitVec.ofNat 32 n)) ++
      fnSlhHmsgInit.locals.map defaultVal).toArray = locs0 := rfl
  let locs1 := locs0.set! 7 (.i32 (BitVec.ofNat 32 base))
  let locs2 := locs1.set! 8 (.i32 (BitVec.ofNat 32 p.n))
  let locs3 := locs2.set! 9 (.i32 (BitVec.ofNat 32 (familyBit p)))
  let locs4 := (locs3.set! 10 (.i32 (BitVec.ofNat 32 pkSeedPtr))).set! 11 (.i32 (BitVec.ofNat 32 pkRootPtr))
  have hpre : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      (setParamBase 0 7 ++ loadParam32 7 P_OFF_N ++ [.localSet 8] ++
       loadParam32 7 P_OFF_FAMILY ++ [.localSet 9])
      .normal { stack := [], locals := locs3, mem := mem }
      [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
    have hp1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 7) .normal { stack := [], locals := locs1, mem := mem } [] :=
      steps_setParamBase (by simp [locs0]) (by simp [locs0])
    have hp2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
        (loadParam32 7 P_OFF_N ++ [.localSet 8] ++ loadParam32 7 P_OFF_FAMILY ++ [.localSet 9])
        .normal { stack := [], locals := locs3, mem := mem }
        [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4] := by
      simp only [loadParam32, List.cons_append, List.nil_append]
      have hl7_1 : locs1[7]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs1, locs0]
      have hl7_2 : locs2[7]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs2, locs1, locs0]
      apply step_localGet hl7_1; apply step_i32Load_off hbase32 hNLoad
      apply step_localSet (by simp [locs1, locs0])
      apply step_localGet hl7_2; apply step_i32Load_off hbase32 hFamLoad
      apply step_localSet (by simp [locs2, locs1, locs0])
      exact steps_nil _ _
    simpa [List.append_assoc] using steps_append0 hp1 hp2
  -- Phase 1: useSavedR branch -> mA, locs4 with ADDR_SLH_R = r
  have hphase1 : ∃ mA,
      Steps slhDsaModule { stack := [], locals := locs3, mem := mem }
        [.localGet 6, .ifElse [
          .localGet 2, .localGet 8, u32 2, .i32Mul, .i32Add, .localSet 10,
          .localGet 2, .localGet 8, u32 3, .i32Mul, .i32Add, .localSet 11
        ] [
          u32 ADDR_SLH_R, .localGet 1, .localGet 8, .memoryCopy,
          .localGet 2, .localSet 10,
          .localGet 2, .localGet 8, .i32Add, .localSet 11
        ]]
        .normal { stack := [], locals := locs4, mem := mA }
        (if useSavedR = 0 then [.br false, .copy ADDR_SLH_R rPtr p.n] else [.br true]) ∧
      mA.size = 4 * 65536 ∧
      MemEqOutside mem mA FULL_SCRATCH_BASE IO_BASE ∧
      readBytes mA ADDR_SLH_R p.n = r := by
    rcases hsaved with rfl | rfl
    · have ⟨hrLo, hrHi⟩ := hrPtrBound rfl
      obtain ⟨mA, hcpA, hszA, hfrA, hrbA⟩ :=
        memCopy_ok (m := mem) (dst := ADDR_SLH_R) (src := rPtr) (len := p.n)
          (by omega) (by simp [ADDR_SLH_R]; omega)
      refine ⟨mA, ?_, by omega,
        memEqOutside_widen hfrA (by simp [FULL_SCRATCH_BASE, ADDR_SLH_R]) (by simp [ADDR_SLH_R, IO_BASE]; omega),
        by rw [hrbA]; simpa using hrBytes⟩
      have hl6 : locs3[6]? = some (.i32 0#32) := by simp [locs3, locs2, locs1, locs0]
      have hl1 : locs3[1]? = some (.i32 (BitVec.ofNat 32 rPtr)) := by simp [locs3, locs2, locs1, locs0]
      have hl2 : locs3[2]? = some (.i32 (BitVec.ofNat 32 pkPtr)) := by simp [locs3, locs2, locs1, locs0]
      have hl8 : locs3[8]? = some (.i32 (BitVec.ofNat 32 p.n)) := by simp [locs3, locs2, locs1, locs0]
      simp only [↓reduceIte]
      apply step_localGet hl6
      apply steps_if_false_normal
      apply step_u32; apply step_localGet hl1; apply step_localGet hl8
      have hrp32 : (BitVec.ofNat 32 rPtr).toNat = rPtr := bv32_toNat_lt (by omega)
      have hpn32 : (BitVec.ofNat 32 p.n).toNat = p.n := bv32_toNat_lt (by omega)
      have hcpA' : memCopy mem (BitVec.ofNat 32 ADDR_SLH_R).toNat (BitVec.ofNat 32 rPtr).toNat (BitVec.ofNat 32 p.n).toNat = .ok mA := by
        rw [hrp32, hpn32]; simpa [ADDR_SLH_R] using hcpA
      have hstCp : Steps slhDsaModule
          { stack := [.i32 (BitVec.ofNat 32 p.n), .i32 (BitVec.ofNat 32 rPtr), .i32 (BitVec.ofNat 32 ADDR_SLH_R)],
            locals := locs3, mem := mem }
          [.memoryCopy] .normal { stack := [], locals := locs3, mem := mA } [.copy ADDR_SLH_R rPtr p.n] := by
        simpa [ADDR_SLH_R, hrp32, hpn32] using step_memoryCopy hcpA' (steps_nil _ _)
      have hstSet : Steps slhDsaModule { stack := [], locals := locs3, mem := mA }
          [.localGet 2, .localSet 10, .localGet 2, .localGet 8, .i32Add, .localSet 11]
          .normal { stack := [], locals := locs4, mem := mA } [] := by
        apply step_localGet hl2
        apply step_localSet (by simp [locs3, locs2, locs1, locs0])
        have hl2' : (locs3.set! 10 (.i32 (BitVec.ofNat 32 pkPtr)))[2]? = some (.i32 (BitVec.ofNat 32 pkPtr)) := by
          simp [locs3, locs2, locs1, locs0]
        have hl8' : (locs3.set! 10 (.i32 (BitVec.ofNat 32 pkPtr)))[8]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
          simp [locs3, locs2, locs1, locs0]
        apply step_localGet hl2'; apply step_localGet hl8'; apply step_i32Add; rw [bv32_add]
        apply step_localSet (by simp [locs3, locs2, locs1, locs0])
        simpa [locs4, pkSeedPtr, pkRootPtr] using steps_nil slhDsaModule { stack := [], locals := locs4, mem := mA }
      simpa using steps_append hstCp hstSet
    · refine ⟨mem, ?_, hsz, ⟨rfl, fun _ _ _ _ => rfl⟩, by simpa using hrBytes⟩
      have hl6 : locs3[6]? = some (.i32 1#32) := by simp [locs3, locs2, locs1, locs0]
      have hl2 : locs3[2]? = some (.i32 (BitVec.ofNat 32 pkPtr)) := by simp [locs3, locs2, locs1, locs0]
      have hl8 : locs3[8]? = some (.i32 (BitVec.ofNat 32 p.n)) := by simp [locs3, locs2, locs1, locs0]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      apply step_localGet hl6
      apply steps_if_true_normal (by decide)
      apply step_localGet hl2; apply step_localGet hl8; apply step_u32
      apply step_i32Mul; rw [bv32_mul]; apply step_i32Add; rw [bv32_add]
      apply step_localSet (by simp [locs3, locs2, locs1, locs0])
      have hl2' : (locs3.set! 10 (.i32 (BitVec.ofNat 32 (pkPtr + p.n * 2))))[2]? = some (.i32 (BitVec.ofNat 32 pkPtr)) := by
        simp [locs3, locs2, locs1, locs0]
      have hl8' : (locs3.set! 10 (.i32 (BitVec.ofNat 32 (pkPtr + p.n * 2))))[8]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
        simp [locs3, locs2, locs1, locs0]
      apply step_localGet hl2'; apply step_localGet hl8'; apply step_u32
      apply step_i32Mul; rw [bv32_mul]; apply step_i32Add; rw [bv32_add]
      apply step_localSet (by simp [locs3, locs2, locs1, locs0])
      simpa [locs4, pkSeedPtr, pkRootPtr] using steps_nil slhDsaModule { stack := [], locals := locs4, mem := mem }
  obtain ⟨mA, hstA, hszA, hfrA, hrbRA⟩ := hphase1
  -- Phase 2: Copy ADDR_SLH_R and pkSeedPtr into ADDR_STR_MGF_SEED
  obtain ⟨mB, hcpB, hszB, hfrB, hrbB⟩ :=
    memCopy_ok (m := mA) (dst := ADDR_STR_MGF_SEED) (src := ADDR_SLH_R) (len := p.n)
      (by simp [ADDR_SLH_R]; omega) (by simp [ADDR_STR_MGF_SEED]; omega)
  obtain ⟨mC, hcpC, hszC, hfrC, hrbC⟩ :=
    memCopy_ok (m := mB) (dst := ADDR_STR_MGF_SEED + p.n) (src := pkSeedPtr) (len := p.n)
      (by omega) (by simp [ADDR_STR_MGF_SEED]; omega)
  have hfrAC : MemEqOutside mA mC ADDR_STR_MGF_SEED (ADDR_STR_MGF_SEED + 2 * p.n) :=
    memEqOutside_trans_same (memEqOutside_widen hfrB (by omega) (by omega))
      (memEqOutside_widen hfrC (by omega) (by omega))
  have hfr0C : MemEqOutside mem mC FULL_SCRATCH_BASE IO_BASE :=
    memEqOutside_trans_same hfrA
      (memEqOutside_widen hfrAC (by simp [FULL_SCRATCH_BASE, ADDR_STR_MGF_SEED])
        (by simp [ADDR_STR_MGF_SEED, IO_BASE]; omega))
  have hconstC : SlhConstantsOK mC := hconst.preserve hfr0C (by omega)
  have hrbRC : readBytes mC ADDR_SLH_R p.n = r := by
    rw [readBytes_frame hfrAC (Or.inr (by simp [ADDR_STR_MGF_SEED, ADDR_SLH_R]; omega)), hrbRA]
  have hrbPsC : readBytes mC pkSeedPtr p.n = pkSeed := by
    rw [readBytes_frame hfr0C (Or.inr (by omega)), hpsBytes]
  have hrbPrC : readBytes mC pkRootPtr p.n = pkRoot := by
    rw [readBytes_frame hfr0C (Or.inr (by omega)), hprBytes]
  have hrbSeedC : readBytes mC ADDR_STR_MGF_SEED (2 * p.n) = r ++ pkSeed := by
    have h2n : 2 * p.n = p.n + p.n := by omega
    rw [h2n, readBytes_append_split]
    have hpart1 : readBytes mC ADDR_STR_MGF_SEED p.n = r := by
      rw [readBytes_frame hfrC (Or.inl (by omega)), hrbB, hrbRA]
    have hpart2 : readBytes mC (ADDR_STR_MGF_SEED + p.n) p.n = pkSeed := by
      rw [hrbC, readBytes_frame hfrB (Or.inr (by simp [ADDR_STR_MGF_SEED, IO_BASE] at hpsLo ⊢; omega)),
          readBytes_frame hfrA (Or.inr (by omega)), hpsBytes]
    rw [hpart1, hpart2]
  have hstBC : Steps slhDsaModule { stack := [], locals := locs4, mem := mA }
      [u32 ADDR_STR_MGF_SEED, u32 ADDR_SLH_R, .localGet 8, .memoryCopy,
       u32 ADDR_STR_MGF_SEED, .localGet 8, .i32Add, .localGet 10, .localGet 8, .memoryCopy]
      .normal { stack := [], locals := locs4, mem := mC }
      [.copy ADDR_STR_MGF_SEED ADDR_SLH_R p.n, .copy (ADDR_STR_MGF_SEED + p.n) pkSeedPtr p.n] := by
    have hl8 : locs4[8]? = some (.i32 (BitVec.ofNat 32 p.n)) := by simp [locs4, locs3, locs2, locs1, locs0]
    have hl10 : locs4[10]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) := by simp [locs4, locs3, locs2, locs1, locs0]
    have hpn32 : (BitVec.ofNat 32 p.n).toNat = p.n := bv32_toNat_lt (by omega)
    have hps32 : (BitVec.ofNat 32 pkSeedPtr).toNat = pkSeedPtr := bv32_toNat_lt (by omega)
    have hdst32 : (BitVec.ofNat 32 (ADDR_STR_MGF_SEED + p.n)).toNat = ADDR_STR_MGF_SEED + p.n :=
      bv32_toNat_lt (by simp [ADDR_STR_MGF_SEED]; omega)
    have hs1 : Steps slhDsaModule { stack := [], locals := locs4, mem := mA }
        [u32 ADDR_STR_MGF_SEED, u32 ADDR_SLH_R, .localGet 8, .memoryCopy]
        .normal { stack := [], locals := locs4, mem := mB } [.copy ADDR_STR_MGF_SEED ADDR_SLH_R p.n] := by
      apply step_u32; apply step_u32; apply step_localGet hl8
      have hcpB' : memCopy mA (BitVec.ofNat 32 ADDR_STR_MGF_SEED).toNat (BitVec.ofNat 32 ADDR_SLH_R).toNat (BitVec.ofNat 32 p.n).toNat = .ok mB := by
        rw [hpn32]; simpa [ADDR_STR_MGF_SEED, ADDR_SLH_R] using hcpB
      simpa [ADDR_STR_MGF_SEED, ADDR_SLH_R, hpn32] using step_memoryCopy hcpB' (steps_nil _ _)
    have hs2 : Steps slhDsaModule { stack := [], locals := locs4, mem := mB }
        [u32 ADDR_STR_MGF_SEED, .localGet 8, .i32Add, .localGet 10, .localGet 8, .memoryCopy]
        .normal { stack := [], locals := locs4, mem := mC } [.copy (ADDR_STR_MGF_SEED + p.n) pkSeedPtr p.n] := by
      apply step_u32; apply step_localGet hl8; apply step_i32Add; rw [bv32_add]
      apply step_localGet hl10; apply step_localGet hl8
      have hcpC' : memCopy mB (BitVec.ofNat 32 (ADDR_STR_MGF_SEED + p.n)).toNat (BitVec.ofNat 32 pkSeedPtr).toNat (BitVec.ofNat 32 p.n).toNat = .ok mC := by
        rw [hdst32, hps32, hpn32]; exact hcpC
      simpa [hdst32, hps32, hpn32] using step_memoryCopy hcpC' (steps_nil _ _)
    exact steps_append hs1 hs2
  -- Phase 3: Hash family dispatch
  have hl8_4 : locs4[8]? = some (.i32 (BitVec.ofNat 32 p.n)) := by simp [locs4, locs3, locs2, locs1, locs0]
  have hl10_4 : locs4[10]? = some (.i32 (BitVec.ofNat 32 pkSeedPtr)) := by simp [locs4, locs3, locs2, locs1, locs0]
  have hl11_4 : locs4[11]? = some (.i32 (BitVec.ofNat 32 pkRootPtr)) := by simp [locs4, locs3, locs2, locs1, locs0]
  have hl5_4 : locs4[5]? = some (.i32 (BitVec.ofNat 32 useCtx)) := by simp [locs4, locs3, locs2, locs1, locs0]
  have hl3_4 : locs4[3]? = some (.i32 (BitVec.ofNat 32 ctxPtr)) := by simp [locs4, locs3, locs2, locs1, locs0]
  have hl4_4 : locs4[4]? = some (.i32 (BitVec.ofNat 32 ctx.length)) := by simp [locs4, locs3, locs2, locs1, locs0]
  cases hfam : p.family with
  | shake =>
    have hfamBit : familyBit p = 1 := hprops.2.2.2.2.2.1.mp hfam
    obtain ⟨m1, hinit, hst1, hsz1, hfr1⟩ := fnShake256StreamInit_verified mC (by omega) hconstC
    have hrbR1 : readBytes m1 ADDR_SLH_R p.n = r := by
      rw [readBytes_frame hfr1 (Or.inr (by simp [ADDR_STR_KECCAK_POS, ADDR_SLH_R])), hrbRC]
    obtain ⟨m2, hup1, hst2, hsz2, hfr2⟩ :=
      fnShake256StreamUpdate_verified ADDR_SLH_R p.n m1 [] r hst1
        (by simp [ADDR_SLH_R]; omega) (by simp [ADDR_SLH_R]; omega)
        (Or.inr (by simp [ADDR_SLH_R])) (Or.inr (by simp [ADDR_STR_KECCAK_POS, ADDR_SLH_R]))
        (by simp; omega) hrbR1
    have hfrC2 : MemEqOutside mC m2 FULL_SCRATCH_BASE 16940 :=
      memEqOutside_trans_same
        (memEqOutside_widen hfr1 (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]) (by simp [ADDR_STR_KECCAK_POS]))
        (memEqOutside2_widen hfr2 (by omega) (by omega)
          (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]) (by simp [ADDR_STR_KECCAK_POS]))
    have hrbPs2 : readBytes m2 pkSeedPtr p.n = pkSeed := by
      rw [readBytes_frame hfrC2 (Or.inr (by simp [IO_BASE] at hpsLo; omega)), hrbPsC]
    have hst2' : Shake256StreamState m2 r := by simpa using hst2
    obtain ⟨m3, hup2, hst3, hsz3, hfr3⟩ :=
      fnShake256StreamUpdate_verified pkSeedPtr p.n m2 r pkSeed hst2'
        (by omega) (by omega) (Or.inr (by simp [IO_BASE] at hpsLo; omega))
        (Or.inr (by simp [ADDR_STR_KECCAK_POS, IO_BASE] at hpsLo ⊢; omega))
        (by omega) hrbPs2
    have hfrC3 : MemEqOutside mC m3 FULL_SCRATCH_BASE 16940 :=
      memEqOutside_trans_same hfrC2
        (memEqOutside2_widen hfr3 (by omega) (by omega)
          (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]) (by simp [ADDR_STR_KECCAK_POS]))
    have hrbPr3 : readBytes m3 pkRootPtr p.n = pkRoot := by
      rw [readBytes_frame hfrC3 (Or.inr (by simp [IO_BASE] at hprLo; omega)), hrbPrC]
    have hlen3 : (r ++ pkSeed).length = 2 * p.n := by simp [hrLen, hpsLen]; omega
    obtain ⟨m4, hup3, hst4, hsz4, hfr4⟩ :=
      fnShake256StreamUpdate_verified pkRootPtr p.n m3 (r ++ pkSeed) pkRoot hst3
        (by omega) (by omega) (Or.inr (by simp [IO_BASE] at hprLo; omega))
        (Or.inr (by simp [ADDR_STR_KECCAK_POS, IO_BASE] at hprLo ⊢; omega))
        (by rw [hlen3]; omega) hrbPr3
    have hfrC4 : MemEqOutside mC m4 FULL_SCRATCH_BASE 16940 :=
      memEqOutside_trans_same hfrC3
        (memEqOutside2_widen hfr4 (by omega) (by omega)
          (by simp [FULL_SCRATCH_BASE, ADDR_STR_KECCAK_A]) (by simp [ADDR_STR_KECCAK_POS]))
    have hfr04 : MemEqOutside mem m4 FULL_SCRATCH_BASE IO_BASE :=
      memEqOutside_trans_same hfr0C (memEqOutside_widen hfrC4 (by omega) (by simp [IO_BASE]))
    have hctx4 : useCtx = 1 → readBytes m4 ctxPtr ctx.length = ctx := by
      intro hu; rw [readBytes_frame hfr04 (Or.inr (by omega)), hctxBytes hu]
    have hlen4 : (r ++ pkSeed ++ pkRoot).length = 3 * p.n := by simp [hrLen, hpsLen, hprLen]; omega
    obtain ⟨m5, hctxSt, hsz5, hfr5, hst5⟩ :=
      steps_ctxUpdate_shake (useCtxLoc := 5) (ctxPtrLoc := 3) (ctxLenLoc := 4)
        (stk := []) (locs := locs4) (mem := m4) (acc := r ++ pkSeed ++ pkRoot) (ctx := ctx)
        (ctxPtr := ctxPtr) (useCtx := useCtx) huse hl5_4 hl3_4 hl4_4
        (by omega) (by simp [IO_BASE] at hctxPtrLo; omega) (by omega) hctx4 hst4 (by rw [hlen4]; omega)
    have hfrC5 : MemEqOutside2 mC m5 FULL_SCRATCH_BASE 16940 ADDR_STR_TMP (ADDR_STR_TMP + 2) := by
      refine ⟨by omega, fun i hi1 hi2 hmC hm5 => ?_⟩
      have hm4 : i < m4.size := by omega
      exact (hfrC4.2 i hi1 hmC hm4).trans (hfr5.2 i hi1 hi2 hm4 hm5)
    have hfrAll : MemEqOutside mem m5 FULL_SCRATCH_BASE IO_BASE :=
      memEqOutside_trans_same hfr04
        (memEqOutside2_widen hfr5 (by omega) (by simp [IO_BASE])
          (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE]))
    have hrbR5 : readBytes m5 ADDR_SLH_R p.n = r := by
      rw [readBytes_frame2 hfrC5 (Or.inr (by simp [ADDR_SLH_R])) (Or.inr (by simp [ADDR_STR_TMP, ADDR_SLH_R])), hrbRC]
    have hrbSeed5 : readBytes m5 ADDR_STR_MGF_SEED (2 * p.n) = r ++ pkSeed := by
      rw [readBytes_frame2 hfrC5 (Or.inr (by simp [ADDR_STR_MGF_SEED])) (Or.inr (by simp [ADDR_STR_TMP, ADDR_STR_MGF_SEED])), hrbSeedC]
    have hhash : Steps slhDsaModule { stack := [], locals := locs4, mem := mC }
        [.localGet 9, hmsgInitHashBranchInstr]
        .normal { stack := [], locals := locs4, mem := m5 }
        ([.br true] ++ shake256StreamInitTrace ++
          shake256StreamUpdateTrace 0 ADDR_SLH_R p.n ++
          shake256StreamUpdateTrace (p.n % 136) pkSeedPtr p.n ++
          shake256StreamUpdateTrace ((2 * p.n) % 136) pkRootPtr p.n ++
          ctxUpdateTraceShake (3 * p.n) ctxPtr ctx.length useCtx) := by
      have hl9 : locs4[9]? = some (.i32 1#32) := by simp [locs4, locs3, locs2, locs1, locs0, hfamBit]
      apply step_localGet hl9
      simp only [hmsgInitHashBranchInstr]
      apply steps_if_true_normal (by decide)
      have hc1 := hinit [] locs4
      have hc2 : Steps slhDsaModule { stack := [], locals := locs4, mem := m1 }
          [u32 ADDR_SLH_R, .localGet 8, .call FN_SHAKE256_STREAM_UPDATE]
          .normal { stack := [], locals := locs4, mem := m2 }
          (shake256StreamUpdateTrace 0 ADDR_SLH_R p.n) := by
        apply step_u32; apply step_localGet hl8_4; exact hup1 [] locs4
      have hc3 : Steps slhDsaModule { stack := [], locals := locs4, mem := m2 }
          [.localGet 10, .localGet 8, .call FN_SHAKE256_STREAM_UPDATE]
          .normal { stack := [], locals := locs4, mem := m3 }
          (shake256StreamUpdateTrace (p.n % 136) pkSeedPtr p.n) := by
        apply step_localGet hl10_4; apply step_localGet hl8_4; simpa [hrLen] using hup2 [] locs4
      have hc4 : Steps slhDsaModule { stack := [], locals := locs4, mem := m3 }
          [.localGet 11, .localGet 8, .call FN_SHAKE256_STREAM_UPDATE]
          .normal { stack := [], locals := locs4, mem := m4 }
          (shake256StreamUpdateTrace ((2 * p.n) % 136) pkRootPtr p.n) := by
        apply step_localGet hl11_4; apply step_localGet hl8_4; simpa [hlen3] using hup3 [] locs4
      have hc5 : Steps slhDsaModule { stack := [], locals := locs4, mem := m4 }
          (ctxUpdateInstrs 5 3 4 FN_SHAKE256_STREAM_UPDATE)
          .normal { stack := [], locals := locs4, mem := m5 }
          (ctxUpdateTraceShake (3 * p.n) ctxPtr ctx.length useCtx) := by
        rw [hlen4] at hctxSt; exact hctxSt
      simpa [ctxUpdateInstrs, List.append_assoc] using
        steps_append (steps_append (steps_append (steps_append hc1 hc2) hc3) hc4) hc5
    have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        fnSlhHmsgInit.body .normal { stack := [], locals := locs4, mem := m5 }
        (hmsgInitTrace pid rPtr pkPtr ctxPtr ctx.length useCtx useSavedR) := by
      have htot := steps_append (steps_append (steps_append hpre hstA) hstBC) hhash
      simpa [fnSlhHmsgInit, hmsgInitHashBranchInstr, hmsgInitTrace, hp_eq, base, pkSeedPtr, pkRootPtr, hfam, List.append_assoc] using htot
    refine ⟨m5, ?_, hst5.2.1, hsz5, hfrAll, ?_⟩
    · exact runsExport_of_steps
        (args := [pid, rPtr, pkPtr, ctxPtr, ctx.length, useCtx, useSavedR].map (fun n => .i32 (BitVec.ofNat 32 n)))
        (resVals := []) (rest := [])
        slhDsaModule_export_hmsg_init slhDsaModule_func_hmsg_init
        rfl (Or.inl rfl) hbody rfl rfl
    · simp only [StreamHmsgInv, hp_eq, hfam]
      exact ⟨hrLen, hpsLen, hprLen, hrbR5, hrbSeed5, by simpa [List.append_assoc] using hst5⟩
  | sha2 =>
    have hfamBit : familyBit p = 0 := hprops.2.2.2.2.2.2.mp hfam
    by_cases hn16 : p.n = 16
    · obtain ⟨m1, hinit, hst1, hsz1, hfr1⟩ := fnSha256StreamInit_verified mC (by omega) hconstC
      have hrbR1 : readBytes m1 ADDR_SLH_R 16 = r := by
        rw [readBytes_frame hfr1 (Or.inr (by simp [ADDR_SLH_R])), ← hn16, hrbRC]
      obtain ⟨m2, hup1, hst2, hsz2, hfr2⟩ :=
        fnSha256StreamUpdate_verified ADDR_SLH_R 16 (by simp [ADDR_SLH_R])
          (Or.inr (by simp [ADDR_SLH_R])) m1 [] r (by simp [ADDR_SLH_R]; omega) (by decide) hrbR1 hst1
      have hfrC2 : MemEqOutside mC m2 FULL_SCRATCH_BASE 16496 :=
        memEqOutside_trans_same (memEqOutside_widen hfr1 (by simp [FULL_SCRATCH_BASE]) (by omega)) hfr2
      have hrbPs2 : readBytes m2 pkSeedPtr 16 = pkSeed := by
        rw [readBytes_frame hfrC2 (Or.inr (by simp [IO_BASE] at hpsLo; omega)), ← hn16, hrbPsC]
      have hst2' : Sha256StreamState m2 r := by simpa using hst2
      obtain ⟨m3, hup2, hst3, hsz3, hfr3⟩ :=
        fnSha256StreamUpdate_verified pkSeedPtr 16 (by omega)
          (Or.inr (by simp [IO_BASE] at hpsLo; omega)) m2 r pkSeed
          (by omega) (by omega) hrbPs2 hst2'
      have hfrC3 : MemEqOutside mC m3 FULL_SCRATCH_BASE 16496 := memEqOutside_trans_same hfrC2 hfr3
      have hrbPr3 : readBytes m3 pkRootPtr 16 = pkRoot := by
        rw [readBytes_frame hfrC3 (Or.inr (by simp [IO_BASE] at hprLo; omega)), ← hn16, hrbPrC]
      have hlen3 : (r ++ pkSeed).length = 32 := by simp [hrLen, hpsLen, hn16]
      obtain ⟨m4, hup3, hst4, hsz4, hfr4⟩ :=
        fnSha256StreamUpdate_verified pkRootPtr 16 (by omega)
          (Or.inr (by simp [IO_BASE] at hprLo; omega)) m3 (r ++ pkSeed) pkRoot
          (by omega) (by rw [hlen3]; decide) hrbPr3 hst3
      have hfrC4 : MemEqOutside mC m4 FULL_SCRATCH_BASE 16496 := memEqOutside_trans_same hfrC3 hfr4
      have hfr04 : MemEqOutside mem m4 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr0C (memEqOutside_widen hfrC4 (by omega) (by simp [IO_BASE]))
      have hctx4 : useCtx = 1 → readBytes m4 ctxPtr ctx.length = ctx := by
        intro hu; rw [readBytes_frame hfr04 (Or.inr (by omega)), hctxBytes hu]
      have hlen4 : (r ++ pkSeed ++ pkRoot).length = 48 := by simp [hrLen, hpsLen, hprLen, hn16]
      obtain ⟨m5, hctxSt, hsz5, hfr5, hst5⟩ :=
        steps_ctxUpdate_sha256 (useCtxLoc := 5) (ctxPtrLoc := 3) (ctxLenLoc := 4)
          (stk := []) (locs := locs4) (mem := m4) (acc := r ++ pkSeed ++ pkRoot) (ctx := ctx)
          (ctxPtr := ctxPtr) (useCtx := useCtx) huse hl5_4 hl3_4 hl4_4
          (by omega) (by simp [IO_BASE] at hctxPtrLo; omega) (by omega) hctx4 hst4 (by rw [hlen4]; omega)
      have hfrC5 : MemEqOutside2 mC m5 FULL_SCRATCH_BASE 16496 ADDR_STR_TMP (ADDR_STR_TMP + 2) := by
        refine ⟨by omega, fun i hi1 hi2 hmC hm5 => ?_⟩
        have hm4 : i < m4.size := by omega
        exact (hfrC4.2 i hi1 hmC hm4).trans (hfr5.2 i hi1 hi2 hm4 hm5)
      have hfrAll : MemEqOutside mem m5 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr04
          (memEqOutside2_widen hfr5 (by omega) (by simp [IO_BASE])
            (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE]))
      have hrbR5 : readBytes m5 ADDR_SLH_R 16 = r := by
        rw [readBytes_frame2 hfrC5 (Or.inr (by simp [ADDR_SLH_R])) (Or.inr (by simp [ADDR_STR_TMP, ADDR_SLH_R])), ← hn16, hrbRC]
      have hrbSeed5 : readBytes m5 ADDR_STR_MGF_SEED (2 * 16) = r ++ pkSeed := by
        rw [readBytes_frame2 hfrC5 (Or.inr (by simp [ADDR_STR_MGF_SEED])) (Or.inr (by simp [ADDR_STR_TMP, ADDR_STR_MGF_SEED])), ← hn16, hrbSeedC]
      have hhash : Steps slhDsaModule { stack := [], locals := locs4, mem := mC }
          [.localGet 9, hmsgInitHashBranchInstr]
          .normal { stack := [], locals := locs4, mem := m5 }
          ([.br false, .br true] ++ sha256StreamInitTrace ++
            sha256StreamUpdateTrace 0 ADDR_SLH_R 16 ++
            sha256StreamUpdateTrace 16 pkSeedPtr 16 ++
            sha256StreamUpdateTrace 32 pkRootPtr 16 ++
            ctxUpdateTraceSha256 48 ctxPtr ctx.length useCtx) := by
        have hl9 : locs4[9]? = some (.i32 0#32) := by simp [locs4, locs3, locs2, locs1, locs0, hfamBit]
        have hl8' : locs4[8]? = some (.i32 16#32) := by simpa [hn16] using hl8_4
        apply step_localGet hl9
        simp only [hmsgInitHashBranchInstr]
        apply steps_if_false_normal
        apply step_localGet hl8'; apply step_u32; apply step_i32Eq
        simp only [beq_self_eq_true, ↓reduceIte]
        apply steps_if_true_normal (by decide)
        have hc1 := hinit [] locs4
        have hc2 : Steps slhDsaModule { stack := [], locals := locs4, mem := m1 }
            [u32 ADDR_SLH_R, .localGet 8, .call FN_SHA256_STREAM_UPDATE]
            .normal { stack := [], locals := locs4, mem := m2 }
            (sha256StreamUpdateTrace 0 ADDR_SLH_R 16) := by
          apply step_u32; apply step_localGet hl8'; exact hup1 [] locs4
        have hc3 : Steps slhDsaModule { stack := [], locals := locs4, mem := m2 }
            [.localGet 10, .localGet 8, .call FN_SHA256_STREAM_UPDATE]
            .normal { stack := [], locals := locs4, mem := m3 }
            (sha256StreamUpdateTrace 16 pkSeedPtr 16) := by
          apply step_localGet hl10_4; apply step_localGet hl8'; simpa [hrLen, hn16] using hup2 [] locs4
        have hc4 : Steps slhDsaModule { stack := [], locals := locs4, mem := m3 }
            [.localGet 11, .localGet 8, .call FN_SHA256_STREAM_UPDATE]
            .normal { stack := [], locals := locs4, mem := m4 }
            (sha256StreamUpdateTrace 32 pkRootPtr 16) := by
          apply step_localGet hl11_4; apply step_localGet hl8'; simpa [hlen3] using hup3 [] locs4
        have hc5 : Steps slhDsaModule { stack := [], locals := locs4, mem := m4 }
            (ctxUpdateInstrs 5 3 4 FN_SHA256_STREAM_UPDATE)
            .normal { stack := [], locals := locs4, mem := m5 }
            (ctxUpdateTraceSha256 48 ctxPtr ctx.length useCtx) := by
          rw [hlen4] at hctxSt; exact hctxSt
        simpa [ctxUpdateInstrs, List.append_assoc] using
          steps_append (steps_append (steps_append (steps_append hc1 hc2) hc3) hc4) hc5
      have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          fnSlhHmsgInit.body .normal { stack := [], locals := locs4, mem := m5 }
          (hmsgInitTrace pid rPtr pkPtr ctxPtr ctx.length useCtx useSavedR) := by
        have htot := steps_append (steps_append (steps_append hpre hstA) hstBC) hhash
        simpa [fnSlhHmsgInit, hmsgInitHashBranchInstr, hmsgInitTrace, hp_eq, base, pkSeedPtr, pkRootPtr, hfam, hn16, List.append_assoc] using htot
      refine ⟨m5, ?_, hst5.2.1, hsz5, hfrAll, ?_⟩
      · exact runsExport_of_steps
          (args := [pid, rPtr, pkPtr, ctxPtr, ctx.length, useCtx, useSavedR].map (fun n => .i32 (BitVec.ofNat 32 n)))
          (resVals := []) (rest := [])
          slhDsaModule_export_hmsg_init slhDsaModule_func_hmsg_init
          rfl (Or.inl rfl) hbody rfl rfl
      · simp only [StreamHmsgInv, hp_eq, hfam, hn16, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, hrbR5, hrbSeed5, by simpa [List.append_assoc] using hst5⟩
    · -- SHA-512 branch
      have hnNe : (BitVec.ofNat 32 p.n == BitVec.ofNat 32 16) = false := by
        rcases bv32_eq_16_iff (by omega : p.n < 2 ^ 32) with ⟨_, heq⟩ | ⟨h0, _⟩
        · exact absurd heq hn16
        · cases hbeq : (BitVec.ofNat 32 p.n == BitVec.ofNat 32 16)
          · rfl
          · simp [hbeq] at h0
      obtain ⟨m1, hinit, hst1, hsz1, hfr1⟩ := fnSha512StreamInit_verified mC (by omega) hconstC
      have hrbR1 : readBytes m1 ADDR_SLH_R p.n = r := by
        rw [readBytes_frame hfr1 (Or.inr (by simp [ADDR_SLH_R])), hrbRC]
      obtain ⟨m2, hup1, hst2, hsz2, hfr2⟩ :=
        fnSha512StreamUpdate_verified ADDR_SLH_R p.n (by simp [ADDR_SLH_R]; omega)
          (Or.inr (by simp [ADDR_SLH_R])) m1 [] r (by simp [ADDR_SLH_R]; omega) (by simp; omega) hrbR1 hst1
      have hfrC2 : MemEqOutside mC m2 FULL_SCRATCH_BASE 16720 :=
        memEqOutside_trans_same (memEqOutside_widen hfr1 (by simp [FULL_SCRATCH_BASE]) (by omega))
          (memEqOutside2_widen hfr2 (by simp [FULL_SCRATCH_BASE]) (by omega) (by simp [FULL_SCRATCH_BASE]) (by omega))
      have hrbPs2 : readBytes m2 pkSeedPtr p.n = pkSeed := by
        rw [readBytes_frame hfrC2 (Or.inr (by simp [IO_BASE] at hpsLo; omega)), hrbPsC]
      have hst2' : Sha512StreamState m2 r := by simpa using hst2
      obtain ⟨m3, hup2, hst3, hsz3, hfr3⟩ :=
        fnSha512StreamUpdate_verified pkSeedPtr p.n (by omega)
          (Or.inr (by simp [IO_BASE] at hpsLo; omega)) m2 r pkSeed
          (by omega) (by omega) hrbPs2 hst2'
      have hfrC3 : MemEqOutside mC m3 FULL_SCRATCH_BASE 16720 :=
        memEqOutside_trans_same hfrC2
          (memEqOutside2_widen hfr3 (by simp [FULL_SCRATCH_BASE]) (by omega) (by simp [FULL_SCRATCH_BASE]) (by omega))
      have hrbPr3 : readBytes m3 pkRootPtr p.n = pkRoot := by
        rw [readBytes_frame hfrC3 (Or.inr (by simp [IO_BASE] at hprLo; omega)), hrbPrC]
      have hlen3 : (r ++ pkSeed).length = 2 * p.n := by simp [hrLen, hpsLen]; omega
      obtain ⟨m4, hup3, hst4, hsz4, hfr4⟩ :=
        fnSha512StreamUpdate_verified pkRootPtr p.n (by omega)
          (Or.inr (by simp [IO_BASE] at hprLo; omega)) m3 (r ++ pkSeed) pkRoot
          (by omega) (by rw [hlen3]; omega) hrbPr3 hst3
      have hfrC4 : MemEqOutside mC m4 FULL_SCRATCH_BASE 16720 :=
        memEqOutside_trans_same hfrC3
          (memEqOutside2_widen hfr4 (by simp [FULL_SCRATCH_BASE]) (by omega) (by simp [FULL_SCRATCH_BASE]) (by omega))
      have hfr04 : MemEqOutside mem m4 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr0C (memEqOutside_widen hfrC4 (by omega) (by simp [IO_BASE]))
      have hctx4 : useCtx = 1 → readBytes m4 ctxPtr ctx.length = ctx := by
        intro hu; rw [readBytes_frame hfr04 (Or.inr (by omega)), hctxBytes hu]
      have hlen4 : (r ++ pkSeed ++ pkRoot).length = 3 * p.n := by simp [hrLen, hpsLen, hprLen]; omega
      obtain ⟨m5, hctxSt, hsz5, hfr5, hst5⟩ :=
        steps_ctxUpdate_sha512 (useCtxLoc := 5) (ctxPtrLoc := 3) (ctxLenLoc := 4)
          (stk := []) (locs := locs4) (mem := m4) (acc := r ++ pkSeed ++ pkRoot) (ctx := ctx)
          (ctxPtr := ctxPtr) (useCtx := useCtx) huse hl5_4 hl3_4 hl4_4
          (by omega) (by simp [IO_BASE] at hctxPtrLo; omega) (by omega) hctx4 hst4 (by rw [hlen4]; omega)
      have hfrC5 : MemEqOutside2 mC m5 FULL_SCRATCH_BASE 16720 ADDR_STR_TMP (ADDR_STR_TMP + 2) := by
        refine ⟨by omega, fun i hi1 hi2 hmC hm5 => ?_⟩
        have hm4 : i < m4.size := by omega
        exact (hfrC4.2 i hi1 hmC hm4).trans (hfr5.2 i hi1 hi2 hm4 hm5)
      have hfrAll : MemEqOutside mem m5 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfr04
          (memEqOutside2_widen hfr5 (by omega) (by simp [IO_BASE])
            (by simp [FULL_SCRATCH_BASE, ADDR_STR_TMP]) (by simp [ADDR_STR_TMP, IO_BASE]))
      have hrbR5 : readBytes m5 ADDR_SLH_R p.n = r := by
        rw [readBytes_frame2 hfrC5 (Or.inr (by simp [ADDR_SLH_R])) (Or.inr (by simp [ADDR_STR_TMP, ADDR_SLH_R])), hrbRC]
      have hrbSeed5 : readBytes m5 ADDR_STR_MGF_SEED (2 * p.n) = r ++ pkSeed := by
        rw [readBytes_frame2 hfrC5 (Or.inr (by simp [ADDR_STR_MGF_SEED])) (Or.inr (by simp [ADDR_STR_TMP, ADDR_STR_MGF_SEED])), hrbSeedC]
      have hhash : Steps slhDsaModule { stack := [], locals := locs4, mem := mC }
          [.localGet 9, hmsgInitHashBranchInstr]
          .normal { stack := [], locals := locs4, mem := m5 }
          ([.br false, .br false] ++ sha512StreamInitTrace ++
            sha512StreamUpdateTrace 0 ADDR_SLH_R p.n ++
            sha512StreamUpdateTrace (p.n % 128) pkSeedPtr p.n ++
            sha512StreamUpdateTrace ((2 * p.n) % 128) pkRootPtr p.n ++
            ctxUpdateTraceSha512 (3 * p.n) ctxPtr ctx.length useCtx) := by
        have hl9 : locs4[9]? = some (.i32 0#32) := by simp [locs4, locs3, locs2, locs1, locs0, hfamBit]
        apply step_localGet hl9
        simp only [hmsgInitHashBranchInstr]
        apply steps_if_false_normal
        apply step_localGet hl8_4; apply step_u32; apply step_i32Eq
        rw [hnNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply steps_if_false_normal
        have hc1 := hinit [] locs4
        have hc2 : Steps slhDsaModule { stack := [], locals := locs4, mem := m1 }
            [u32 ADDR_SLH_R, .localGet 8, .call FN_SHA512_STREAM_UPDATE]
            .normal { stack := [], locals := locs4, mem := m2 }
            (sha512StreamUpdateTrace 0 ADDR_SLH_R p.n) := by
          apply step_u32; apply step_localGet hl8_4; exact hup1 [] locs4
        have hc3 : Steps slhDsaModule { stack := [], locals := locs4, mem := m2 }
            [.localGet 10, .localGet 8, .call FN_SHA512_STREAM_UPDATE]
            .normal { stack := [], locals := locs4, mem := m3 }
            (sha512StreamUpdateTrace (p.n % 128) pkSeedPtr p.n) := by
          apply step_localGet hl10_4; apply step_localGet hl8_4; simpa [hrLen] using hup2 [] locs4
        have hc4 : Steps slhDsaModule { stack := [], locals := locs4, mem := m3 }
            [.localGet 11, .localGet 8, .call FN_SHA512_STREAM_UPDATE]
            .normal { stack := [], locals := locs4, mem := m4 }
            (sha512StreamUpdateTrace ((2 * p.n) % 128) pkRootPtr p.n) := by
          apply step_localGet hl11_4; apply step_localGet hl8_4; simpa [hlen3] using hup3 [] locs4
        have hc5 : Steps slhDsaModule { stack := [], locals := locs4, mem := m4 }
            (ctxUpdateInstrs 5 3 4 FN_SHA512_STREAM_UPDATE)
            .normal { stack := [], locals := locs4, mem := m5 }
            (ctxUpdateTraceSha512 (3 * p.n) ctxPtr ctx.length useCtx) := by
          rw [hlen4] at hctxSt; exact hctxSt
        simpa [ctxUpdateInstrs, List.append_assoc] using
          steps_append (steps_append (steps_append (steps_append hc1 hc2) hc3) hc4) hc5
      have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          fnSlhHmsgInit.body .normal { stack := [], locals := locs4, mem := m5 }
          (hmsgInitTrace pid rPtr pkPtr ctxPtr ctx.length useCtx useSavedR) := by
        have htot := steps_append (steps_append (steps_append hpre hstA) hstBC) hhash
        simpa [fnSlhHmsgInit, hmsgInitHashBranchInstr, hmsgInitTrace, hp_eq, base, pkSeedPtr, pkRootPtr, hfam, hn16, List.append_assoc] using htot
      refine ⟨m5, ?_, hst5.2.1, hsz5, hfrAll, ?_⟩
      · exact runsExport_of_steps
          (args := [pid, rPtr, pkPtr, ctxPtr, ctx.length, useCtx, useSavedR].map (fun n => .i32 (BitVec.ofNat 32 n)))
          (resVals := []) (rest := [])
          slhDsaModule_export_hmsg_init slhDsaModule_func_hmsg_init
          rfl (Or.inl rfl) hbody rfl rfl
      · simp only [StreamHmsgInv, hp_eq, hfam, hn16, ↓reduceIte]
        exact ⟨hrLen, hpsLen, hprLen, hrbR5, hrbSeed5, by simpa [List.append_assoc] using hst5⟩

theorem fnSlhHmsgInit_sign_verified (pid : Nat) (hpid : pid < 12) (mem : Mem)
    (r sk ctx : Spec.Bytes) (useCtx : Nat)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (huse : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hrLen : r.length = (paramOfId pid).n)
    (hskLen : sk.length = 4 * (paramOfId pid).n)
    (hprfDone : PrfDoneInv pid r mem)
    (hskBytes : readBytes mem IO_SK (4 * (paramOfId pid).n) = sk)
    (hctxBytes : useCtx = 1 → readBytes mem IO_CTX ctx.length = ctx) :
    ∃ mem',
      RunsExport slhDsaModule "slh_hmsg_init"
        ([pid, 0, IO_SK, IO_CTX, ctx.length, useCtx, 1].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (hmsgInitSignTrace pid ctx.length useCtx) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      StreamHmsgInv pid r (Spec.block (paramOfId pid) sk 2) (Spec.block (paramOfId pid) sk 3) ctx useCtx [] mem' := by
  have hprops := paramOfId_stream_props hpid
  have hnBound : (paramOfId pid).n ≤ 32 := by rcases hprops.1 with h | h | h <;> omega
  have hctxBound : ctx.length ≤ 255 := by
    rcases huse with ⟨_, rfl⟩ | ⟨_, h⟩
    · simp
    · exact h
  have hpsBytes : readBytes mem (IO_SK + (paramOfId pid).n * 2) (paramOfId pid).n = Spec.block (paramOfId pid) sk 2 := by
    rw [← hskBytes]
    have h := readBytes_block mem (paramOfId pid) IO_SK (4 * (paramOfId pid).n) 2 (by omega)
    simpa [Nat.mul_comm] using h.symm
  have hprBytes : readBytes mem (IO_SK + (paramOfId pid).n * 3) (paramOfId pid).n = Spec.block (paramOfId pid) sk 3 := by
    rw [← hskBytes]
    have h := readBytes_block mem (paramOfId pid) IO_SK (4 * (paramOfId pid).n) 3 (by omega)
    simpa [Nat.mul_comm] using h.symm
  exact fnSlhHmsgInit_verified pid 0 IO_SK IO_CTX useCtx 1 hpid mem
    r (Spec.block (paramOfId pid) sk 2) (Spec.block (paramOfId pid) sk 3) ctx
    hconst hsz huse (Or.inr rfl) hrLen
    (by simp [Spec.block]; omega) (by simp [Spec.block]; omega)
    (by simp [IO_BASE, IO_CTX]) (by simp [IO_CTX]; omega)
    (by simp [IO_BASE, IO_SK]) (by simp [IO_SK]; omega)
    (fun h => by cases h)
    (by simpa [PrfDoneInv] using hprfDone)
    (by simpa using hpsBytes) (by simpa using hprBytes) hctxBytes

theorem fnSlhHmsgInit_verify_verified (pid : Nat) (hpid : pid < 12) (mem : Mem)
    (pk sig ctx : Spec.Bytes) (useCtx : Nat)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (huse : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hpkLen : pk.length = 2 * (paramOfId pid).n)
    (hsigLen : sig.length = (paramOfId pid).sigBytes)
    (hpkBytes : readBytes mem IO_PK (2 * (paramOfId pid).n) = pk)
    (hsigBytes : readBytes mem IO_SIG (paramOfId pid).sigBytes = sig)
    (hctxBytes : useCtx = 1 → readBytes mem IO_CTX ctx.length = ctx) :
    ∃ mem',
      RunsExport slhDsaModule "slh_hmsg_init"
        ([pid, IO_SIG, IO_PK, IO_CTX, ctx.length, useCtx, 0].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (hmsgInitVerifyTrace pid ctx.length useCtx) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      StreamHmsgInv pid (sig.take (paramOfId pid).n)
        (Spec.block (paramOfId pid) pk 0) (Spec.block (paramOfId pid) pk 1) ctx useCtx [] mem' := by
  have hprops := paramOfId_stream_props hpid
  have hnBound : (paramOfId pid).n ≤ 32 := by rcases hprops.1 with h | h | h <;> omega
  have hsigGeN : (paramOfId pid).n ≤ (paramOfId pid).sigBytes := by
    have hcases : pid = 0 ∨ pid = 1 ∨ pid = 2 ∨ pid = 3 ∨ pid = 4 ∨ pid = 5 ∨
                  pid = 6 ∨ pid = 7 ∨ pid = 8 ∨ pid = 9 ∨ pid = 10 ∨ pid = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hctxBound : ctx.length ≤ 255 := by
    rcases huse with ⟨_, rfl⟩ | ⟨_, h⟩
    · simp
    · exact h
  have hrBytes : readBytes mem IO_SIG (paramOfId pid).n = sig.take (paramOfId pid).n := by
    rw [← hsigBytes, readBytes_take_eq mem IO_SIG (paramOfId pid).sigBytes (paramOfId pid).n hsigGeN]
  have hpsBytes : readBytes mem IO_PK (paramOfId pid).n = Spec.block (paramOfId pid) pk 0 := by
    rw [← hpkBytes]
    have h := readBytes_block mem (paramOfId pid) IO_PK (2 * (paramOfId pid).n) 0 (by omega)
    simpa using h.symm
  have hprBytes : readBytes mem (IO_PK + (paramOfId pid).n) (paramOfId pid).n = Spec.block (paramOfId pid) pk 1 := by
    rw [← hpkBytes]
    have h := readBytes_block mem (paramOfId pid) IO_PK (2 * (paramOfId pid).n) 1 (by omega)
    simpa [Nat.one_mul] using h.symm
  exact fnSlhHmsgInit_verified pid IO_SIG IO_PK IO_CTX useCtx 0 hpid mem
    (sig.take (paramOfId pid).n) (Spec.block (paramOfId pid) pk 0) (Spec.block (paramOfId pid) pk 1) ctx
    hconst hsz huse (Or.inl rfl)
    (by simp [List.length_take]; omega)
    (by simp [Spec.block]; omega) (by simp [Spec.block]; omega)
    (by simp [IO_BASE, IO_CTX]) (by simp [IO_CTX]; omega)
    (by simp [IO_BASE, IO_PK]) (by simp [IO_PK]; omega)
    (fun _ => ⟨by simp [IO_BASE, IO_SIG], by simp [IO_SIG]; omega⟩)
    (by simpa using hrBytes)
    (by simpa using hpsBytes) (by simpa using hprBytes) hctxBytes

/-! ## 9. `slh_hmsg_final` (FN 38) -/

private theorem flatMap_range_length (f : Nat → Spec.Bytes) (hLen : Nat)
    (hf : ∀ c, (f c).length = hLen) (k : Nat) :
    ((List.range k).flatMap f).length = k * hLen := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hf k]
    rw [Nat.add_mul, Nat.one_mul]

private theorem mgf1_step_take (f : Nat → Spec.Bytes) (hLen l k : Nat)
    (hf : ∀ c, (f c).length = hLen) (_hk : k * hLen < l) :
    ((List.range (k + 1)).flatMap f).take l =
      ((List.range k).flatMap f).take l ++ (f k).take (min (l - k * hLen) hLen) := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.take_append]
  rw [flatMap_range_length f hLen hf k]
  congr 1
  by_cases hle : l - k * hLen ≤ hLen
  · simp [Nat.min_eq_left hle]
  · have hge : hLen ≤ l - k * hLen := by omega
    rw [Nat.min_eq_right hge, List.take_of_length_le (by rw [hf]; exact hge),
        List.take_of_length_le (by rw [hf]; exact Nat.le_refl _)]

def mgf1LoopTraceSha256 (m : Nat) : List WasmLeak :=
  let blocks := (m + 31) / 32
  wasmForTrace blocks (fun c =>
    [.store (ADDR_STR_MGF_SEED + 64) 1, .store (ADDR_STR_MGF_SEED + 65) 1,
     .store (ADDR_STR_MGF_SEED + 66) 1, .store (ADDR_STR_MGF_SEED + 67) 1] ++
    ProofSha256.sha256CoreInnerTrace 0 0 ADDR_STR_MGF_SEED 68 ADDR_HASH_OUT ++
    [.br (decide (m - c * 32 < 32)),
     .copy (ADDR_SLH_DIGEST + c * 32) ADDR_HASH_OUT (min (m - c * 32) 32)])

def mgf1LoopTraceSha512 (n m : Nat) : List WasmLeak :=
  let blocks := (m + 63) / 64
  let ptr := ADDR_STR_MGF_SEED + 2 * n + 64
  wasmForTrace blocks (fun c =>
    [.store ptr 1, .store (ptr + 1) 1, .store (ptr + 2) 1, .store (ptr + 3) 1] ++
    ProofSha512.sha512CoreInnerTrace 0 0 ADDR_STR_MGF_SEED (2 * n + 68) ADDR_HASH_OUT ++
    [.br (decide (m - c * 64 < 64)),
     .copy (ADDR_SLH_DIGEST + c * 64) ADDR_HASH_OUT (min (m - c * 64) 64)])

def hmsgFinalTrace (pid ctxLen useCtx msgLen : Nat) : List WasmLeak :=
  let p := paramOfId pid
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  let cLen := if useCtx = 0 then 0 else 2 + ctxLen
  [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4, .load (base + P_OFF_M) 4] ++
  match p.family with
  | .shake =>
    [.br true] ++ shake256StreamFinalTrace ((3 * p.n + cLen + msgLen) % 136) ADDR_SLH_DIGEST p.m
  | .sha2 =>
    if p.n = 16 then
      [.br false, .br true] ++
      sha256StreamFinalTrace ((48 + cLen + msgLen) % 64) (ADDR_STR_MGF_SEED + 32) ++
      mgf1LoopTraceSha256 p.m
    else
      [.br false, .br false] ++
      sha512StreamFinalTrace ((3 * p.n + cLen + msgLen) % 128) (ADDR_STR_MGF_SEED + 2 * p.n) ++
      mgf1LoopTraceSha512 p.n p.m

private def hmsgFinalBranchInstr : Instr :=
  .ifElse [
    u32 ADDR_SLH_DIGEST, .localGet 4, .call FN_SHAKE256_STREAM_FINAL
  ] [
    .localGet 2, u32 16, .i32Eq, .ifElse (
      [u32 (ADDR_STR_MGF_SEED + 32), .call FN_SHA256_STREAM_FINAL,
       .localGet 4, u32 31, .i32Add, u32 32, .i32DivU, .localSet 6,
       u32 (ADDR_STR_MGF_SEED + 64), .localSet 7] ++
      wasmFor 5 [.localGet 6] (
        storeBE32 7 5 ++
        [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, u32 68, u32 ADDR_HASH_OUT, .call FN_SHA256_CORE_INNER,
         .localGet 4, .localGet 5, u32 32, .i32Mul, .i32Sub, .localSet 8,
         .localGet 8, u32 32, .i32LtU,
         .ifElse [.localGet 8, .localSet 9] [u32 32, .localSet 9],
         u32 ADDR_SLH_DIGEST, .localGet 5, u32 32, .i32Mul, .i32Add,
         u32 ADDR_HASH_OUT, .localGet 9, .memoryCopy]
      )
    ) (
      [u32 ADDR_STR_MGF_SEED, .localGet 2, u32 1, .i32Shl, .i32Add, .call FN_SHA512_STREAM_FINAL,
       .localGet 4, u32 63, .i32Add, u32 64, .i32DivU, .localSet 6,
       u32 ADDR_STR_MGF_SEED, .localGet 2, u32 1, .i32Shl, .i32Add, u32 64, .i32Add, .localSet 7] ++
      wasmFor 5 [.localGet 6] (
        storeBE32 7 5 ++
        [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, .localGet 2, u32 1, .i32Shl, u32 68, .i32Add,
         u32 ADDR_HASH_OUT, .call FN_SHA512_CORE_INNER,
         .localGet 4, .localGet 5, u32 64, .i32Mul, .i32Sub, .localSet 8,
         .localGet 8, u32 64, .i32LtU,
         .ifElse [.localGet 8, .localSet 9] [u32 64, .localSet 9],
         u32 ADDR_SLH_DIGEST, .localGet 5, u32 64, .i32Mul, .i32Add,
         u32 ADDR_HASH_OUT, .localGet 9, .memoryCopy]
      )
    )
  ]

private theorem steps_mgf1Loop_sha256 {mem : Mem} {locs : Array Val}
    {mLen : Nat} {seed : Spec.Bytes}
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (hmLo : 1 ≤ mLen) (hmHi : mLen ≤ 49)
    (hlocSz : locs.size = 10)
    (hlM : locs[4]? = some (.i32 (BitVec.ofNat 32 mLen)))
    (hlBlk : locs[6]? = some (.i32 (BitVec.ofNat 32 ((mLen + 31) / 32))))
    (hlPtr : locs[7]? = some (.i32 (BitVec.ofNat 32 (ADDR_STR_MGF_SEED + 64))))
    (hseedLen : seed.length = 64)
    (hseedBytes : readBytes mem ADDR_STR_MGF_SEED 64 = seed) :
    ∃ locs' mem',
      Steps slhDsaModule { stack := [], locals := locs, mem := mem }
        (wasmFor 5 [.localGet 6] (
          storeBE32 7 5 ++
          [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, u32 68, u32 ADDR_HASH_OUT, .call FN_SHA256_CORE_INNER,
           .localGet 4, .localGet 5, u32 32, .i32Mul, .i32Sub, .localSet 8,
           .localGet 8, u32 32, .i32LtU,
           .ifElse [.localGet 8, .localSet 9] [u32 32, .localSet 9],
           u32 ADDR_SLH_DIGEST, .localGet 5, u32 32, .i32Mul, .i32Add,
           u32 ADDR_HASH_OUT, .localGet 9, .memoryCopy]
        ))
        .normal { stack := [], locals := locs', mem := mem' }
        (mgf1LoopTraceSha256 mLen) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      (∀ i, ADDR_SLH_R ≤ i → i < ADDR_SLH_R + 32 → ∀ (h1 : i < mem.size) (h2 : i < mem'.size), mem[i] = mem'[i]) ∧
      readBytes mem' ADDR_SLH_DIGEST mLen = Spec.mgf1 Spec.sha256 32 seed mLen := by
  let blocks := (mLen + 31) / 32
  let f : Nat → Spec.Bytes := fun c => Spec.sha256 (seed ++ Spec.toByte c 4)
  have hfLen : ∀ c, (f c).length = 32 := fun c => Wasm.ProofSha256.sha256_len _
  let Inv : Nat → Array Val → Mem → Prop := fun k ls m =>
    ls[4]? = some (.i32 (BitVec.ofNat 32 mLen)) ∧
    ls[6]? = some (.i32 (BitVec.ofNat 32 blocks)) ∧
    ls[7]? = some (.i32 (BitVec.ofNat 32 (ADDR_STR_MGF_SEED + 64))) ∧
    SlhConstantsOK m ∧
    m.size = 4 * 65536 ∧
    MemEqOutside mem m FULL_SCRATCH_BASE IO_BASE ∧
    (∀ i, ADDR_SLH_R ≤ i → i < ADDR_SLH_R + 32 → ∀ (h1 : i < mem.size) (h2 : i < m.size), mem[i] = m[i]) ∧
    readBytes m ADDR_STR_MGF_SEED 64 = seed ∧
    readBytes m ADDR_SLH_DIGEST (min (k * 32) mLen) = ((List.range k).flatMap f).take mLen
  have hloop := steps_wasmFor_explicit (mod := slhDsaModule) (idx := 5) (bound := [.localGet 6])
    (body := storeBE32 7 5 ++
      [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, u32 68, u32 ADDR_HASH_OUT, .call FN_SHA256_CORE_INNER,
       .localGet 4, .localGet 5, u32 32, .i32Mul, .i32Sub, .localSet 8,
       .localGet 8, u32 32, .i32LtU,
       .ifElse [.localGet 8, .localSet 9] [u32 32, .localSet 9],
       u32 ADDR_SLH_DIGEST, .localGet 5, u32 32, .i32Mul, .i32Add,
       u32 ADDR_HASH_OUT, .localGet 9, .memoryCopy])
    (n := blocks) (nLocals := 10) (stk := []) (by simp only [blocks]; omega) (by decide)
    (fun c =>
      [.store (ADDR_STR_MGF_SEED + 64) 1, .store (ADDR_STR_MGF_SEED + 65) 1,
       .store (ADDR_STR_MGF_SEED + 66) 1, .store (ADDR_STR_MGF_SEED + 67) 1] ++
      ProofSha256.sha256CoreInnerTrace 0 0 ADDR_STR_MGF_SEED 68 ADDR_HASH_OUT ++
      [.br (decide (mLen - c * 32 < 32)),
       .copy (ADDR_SLH_DIGEST + c * 32) ADDR_HASH_OUT (min (mLen - c * 32) 32)])
    Inv
    (by intro k _ ls m hinv _; exact step_localGet hinv.2.1 (steps_nil _ _))
    (by
      intro c hc ls m hinv hlsSz hlc
      rcases hinv with ⟨hl4, hl6, hl7, hcm, hmsz, hfrM, hpresR, hseedM, hdigM⟩
      have hcLt : c * 32 < mLen := by simp only [blocks] at hc; omega
      have hrem : mLen - c * 32 > 0 := by omega
      have hc32 : (BitVec.ofNat 32 c).toNat = c := bv32_toNat_lt (by omega)
      -- Step 1: storeBE32 7 5
      obtain ⟨m1, hbe, hsz1, hfr1, hrbC1⟩ :=
        steps_storeBE32 (mod := slhDsaModule) (ptrLoc := 7) (valLoc := 5)
          (ptr := ADDR_STR_MGF_SEED + 64) (stk := []) (locs := ls) (mem := m) (w := BitVec.ofNat 32 c)
          (by simp [ADDR_STR_MGF_SEED]) (by simp [ADDR_STR_MGF_SEED]; omega) hl7 hlc
      have hseed1 : readBytes m1 ADDR_STR_MGF_SEED 68 = seed ++ Spec.toByte c 4 := by
        have h68 : (68 : Nat) = 64 + 4 := rfl
        rw [h68, readBytes_append_split, readBytes_frame hfr1 (Or.inl (by omega)), hseedM, hrbC1, hc32]
      have hcm1 : SlhConstantsOK m1 := hcm.preserve hfr1 (by simp [FULL_SCRATCH_BASE, ADDR_STR_MGF_SEED])
      -- Step 2: FN_SHA256_CORE_INNER
      obtain ⟨m2, hcore, hsz2, hfr2, hrbOut2⟩ :=
        slh_sha256_core_inner ADDR_STR_MGF_SEED 68 ADDR_HASH_OUT
          (by simp [ADDR_TAIL256, ADDR_STR_MGF_SEED]) (by simp [ADDR_STR_MGF_SEED]) (by decide)
          (by simp [ADDR_TAIL256, ADDR_HASH_OUT]) (by simp [ADDR_HASH_OUT])
          m1 (seed ++ Spec.toByte c 4) hcm1.1 (by simp [hseedLen, Spec.toByte]) hseed1
          (by simp [ADDR_STR_MGF_SEED]; omega) (by simp [ADDR_HASH_OUT]; omega)
      -- Step 3: rem & take & memoryCopy
      let rem := mLen - c * 32
      let take := min rem 32
      let ls1 := ls.set! 8 (.i32 (BitVec.ofNat 32 rem))
      let ls2 := ls1.set! 9 (.i32 (BitVec.ofNat 32 take))
      obtain ⟨m3, hcp3, hsz3, hfr3, hrbCp3⟩ :=
        memCopy_ok (m := m2) (dst := ADDR_SLH_DIGEST + c * 32) (src := ADDR_HASH_OUT) (len := take)
          (by simp [ADDR_HASH_OUT]; omega) (by simp [ADDR_SLH_DIGEST]; omega)
      have hfr03 : MemEqOutside mem m3 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfrM
          (memEqOutside_trans_same
            (memEqOutside_widen hfr1 (by simp [FULL_SCRATCH_BASE, ADDR_STR_MGF_SEED]) (by simp [ADDR_STR_MGF_SEED, IO_BASE]))
            (memEqOutside_trans_same
              (memEqOutside2_widen hfr2 (by simp [FULL_SCRATCH_BASE, ADDR_ST256]) (by simp [ADDR_TAIL256, IO_BASE])
                (by simp [FULL_SCRATCH_BASE, ADDR_HASH_OUT]) (by simp [ADDR_HASH_OUT, IO_BASE]))
              (memEqOutside_widen hfr3 (by simp [FULL_SCRATCH_BASE, ADDR_SLH_DIGEST]; omega) (by simp [ADDR_SLH_DIGEST, IO_BASE]; omega))))
      have hpresR' : ∀ i, ADDR_SLH_R ≤ i → i < ADDR_SLH_R + 32 → ∀ (h1 : i < mem.size) (h2 : i < m3.size), mem[i] = m3[i] := by
        intro i hi1 hi2 hm0 hm3
        have hm' : i < m.size := by omega
        have hm1 : i < m1.size := by omega
        have hm2 : i < m2.size := by omega
        have e0 := hpresR i hi1 hi2 hm0 hm'
        have e1 := hfr1.2 i (Or.inr (by simp [ADDR_STR_MGF_SEED, ADDR_SLH_R] at hi1 ⊢; omega)) hm' hm1
        have e2 := hfr2.2 i (Or.inr (by simp [ADDR_TAIL256, ADDR_SLH_R] at hi1 ⊢; omega))
          (Or.inl (by simp [ADDR_HASH_OUT, ADDR_SLH_R] at hi2 ⊢; omega)) hm1 hm2
        have e3 := hfr3.2 i (Or.inl (by simp [ADDR_SLH_DIGEST, ADDR_SLH_R] at hi2 ⊢; omega)) hm2 hm3
        exact e0.trans (e1.trans (e2.trans e3))
      have hseed3 : readBytes m3 ADDR_STR_MGF_SEED 64 = seed := by
        rw [readBytes_frame hfr3 (Or.inl (by simp [ADDR_STR_MGF_SEED, ADDR_SLH_DIGEST]; omega)),
            readBytes_frame2 hfr2 (Or.inr (by simp [ADDR_TAIL256, ADDR_STR_MGF_SEED]))
              (Or.inl (by simp [ADDR_STR_MGF_SEED, ADDR_HASH_OUT])),
            readBytes_frame hfr1 (Or.inl (by omega)), hseedM]
      have hdig3 : readBytes m3 ADDR_SLH_DIGEST (min ((c + 1) * 32) mLen) = ((List.range (c + 1)).flatMap f).take mLen := by
        have hmin1 : min (c * 32) mLen = c * 32 := Nat.min_eq_left (by omega)
        have hmin2 : min ((c + 1) * 32) mLen = c * 32 + take := by simp only [take, rem]; omega
        rw [hmin2, readBytes_append_split]
        have hp1 : readBytes m3 ADDR_SLH_DIGEST (c * 32) = ((List.range c).flatMap f).take mLen := by
          rw [readBytes_frame hfr3 (Or.inl (by omega)),
              readBytes_frame2 hfr2 (Or.inr (by simp [ADDR_TAIL256, ADDR_SLH_DIGEST]))
                (Or.inl (by simp [ADDR_SLH_DIGEST, ADDR_HASH_OUT]; omega)),
              readBytes_frame hfr1 (Or.inr (by simp [ADDR_STR_MGF_SEED, ADDR_SLH_DIGEST])),
              ← hmin1, hdigM]
        have hp2 : readBytes m3 (ADDR_SLH_DIGEST + c * 32) take = (f c).take take := by
          rw [hrbCp3, ← readBytes_take_eq m2 ADDR_HASH_OUT 32 take (by simp only [take]; omega), hrbOut2]
        rw [hp1, hp2, mgf1_step_take f 32 mLen c hfLen hcLt]
      have hstBody : Steps slhDsaModule { stack := [], locals := ls, mem := m1 }
          [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, u32 68, u32 ADDR_HASH_OUT, .call FN_SHA256_CORE_INNER,
           .localGet 4, .localGet 5, u32 32, .i32Mul, .i32Sub, .localSet 8,
           .localGet 8, u32 32, .i32LtU,
           .ifElse [.localGet 8, .localSet 9] [u32 32, .localSet 9],
           u32 ADDR_SLH_DIGEST, .localGet 5, u32 32, .i32Mul, .i32Add,
           u32 ADDR_HASH_OUT, .localGet 9, .memoryCopy]
          .normal { stack := [], locals := ls2, mem := m3 }
          (ProofSha256.sha256CoreInnerTrace 0 0 ADDR_STR_MGF_SEED 68 ADDR_HASH_OUT ++
           [.br (decide (mLen - c * 32 < 32)),
            .copy (ADDR_SLH_DIGEST + c * 32) ADDR_HASH_OUT (min (mLen - c * 32) 32)]) := by
        have hstCore : Steps slhDsaModule { stack := [], locals := ls, mem := m1 }
            [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, u32 68, u32 ADDR_HASH_OUT, .call FN_SHA256_CORE_INNER]
            .normal { stack := [], locals := ls, mem := m2 }
            (ProofSha256.sha256CoreInnerTrace 0 0 ADDR_STR_MGF_SEED 68 ADDR_HASH_OUT) := by
          apply step_u32; apply step_u32; apply step_u32; apply step_u32; apply step_u32
          exact hcore [] ls
        have hstRem : Steps slhDsaModule { stack := [], locals := ls, mem := m2 }
            [.localGet 4, .localGet 5, u32 32, .i32Mul, .i32Sub, .localSet 8]
            .normal { stack := [], locals := ls1, mem := m2 } [] := by
          apply step_localGet hl4; apply step_localGet hlc; apply step_u32
          apply step_i32Mul; rw [bv32_mul]; apply step_i32Sub
          have hsub : BitVec.ofNat 32 mLen - BitVec.ofNat 32 (c * 32) = BitVec.ofNat 32 rem := by
            apply BitVec.eq_of_toNat_eq
            have h1 : (BitVec.ofNat 32 mLen).toNat = mLen := bv32_toNat_lt (by omega)
            have h2 : (BitVec.ofNat 32 (c * 32)).toNat = c * 32 := bv32_toNat_lt (by omega)
            have h3 : (BitVec.ofNat 32 rem).toNat = rem := bv32_toNat_lt (by omega)
            rw [BitVec.toNat_sub, h1, h2, h3]; omega
          rw [hsub]; apply step_localSet (by omega); exact steps_nil _ _
        have hstTake : Steps slhDsaModule { stack := [], locals := ls1, mem := m2 }
            [.localGet 8, u32 32, .i32LtU, .ifElse [.localGet 8, .localSet 9] [u32 32, .localSet 9]]
            .normal { stack := [], locals := ls2, mem := m2 }
            [.br (decide (rem < 32))] := by
          have hl8_1 : ls1[8]? = some (.i32 (BitVec.ofNat 32 rem)) := by
            simp only [ls1]; rw [getElem?_set!_eq (by omega)]
          have hrem32 : (BitVec.ofNat 32 rem).toNat = rem := bv32_toNat_lt (by omega)
          have h32 : (32#32).toNat = 32 := rfl
          apply step_localGet hl8_1; apply step_u32; apply step_i32LtU
          rw [hrem32, h32]
          by_cases hlt : rem < 32
          · have htk : take = rem := Nat.min_eq_left (by omega)
            simp only [hlt, ↓reduceIte, decide_true]
            apply steps_if_true_normal (by decide)
            apply step_localGet hl8_1; apply step_localSet (by simp [ls1, hlsSz])
            simpa [ls2, htk] using steps_nil slhDsaModule { stack := [], locals := ls2, mem := m2 }
          · have htk : take = 32 := Nat.min_eq_right (by omega)
            simp only [hlt, ↓reduceIte, decide_false]
            apply steps_if_false_normal
            apply step_u32; apply step_localSet (by simp [ls1, hlsSz])
            simpa [ls2, htk] using steps_nil slhDsaModule { stack := [], locals := ls2, mem := m2 }
        have hstCopy : Steps slhDsaModule { stack := [], locals := ls2, mem := m2 }
            [u32 ADDR_SLH_DIGEST, .localGet 5, u32 32, .i32Mul, .i32Add,
             u32 ADDR_HASH_OUT, .localGet 9, .memoryCopy]
            .normal { stack := [], locals := ls2, mem := m3 }
            [.copy (ADDR_SLH_DIGEST + c * 32) ADDR_HASH_OUT take] := by
          have hl5_2 : ls2[5]? = some (.i32 (BitVec.ofNat 32 c)) := by
            simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hlc
          have hl9_2 : ls2[9]? = some (.i32 (BitVec.ofNat 32 take)) := by
            simp only [ls2]; rw [getElem?_set!_eq (by simp [ls1, hlsSz])]
          have hdst32 : (BitVec.ofNat 32 (ADDR_SLH_DIGEST + c * 32)).toNat = ADDR_SLH_DIGEST + c * 32 :=
            bv32_toNat_lt (by simp [ADDR_SLH_DIGEST]; omega)
          have htk32 : (BitVec.ofNat 32 take).toNat = take := bv32_toNat_lt (by simp only [take]; omega)
          apply step_u32; apply step_localGet hl5_2; apply step_u32
          apply step_i32Mul; rw [bv32_mul]; apply step_i32Add; rw [bv32_add]
          apply step_u32; apply step_localGet hl9_2
          have hcp3' : memCopy m2 (BitVec.ofNat 32 (ADDR_SLH_DIGEST + c * 32)).toNat
              (BitVec.ofNat 32 ADDR_HASH_OUT).toNat (BitVec.ofNat 32 take).toNat = .ok m3 := by
            rw [hdst32, htk32]; simpa [ADDR_HASH_OUT] using hcp3
          simpa [hdst32, ADDR_HASH_OUT, htk32] using step_memoryCopy hcp3' (steps_nil _ _)
        simpa [List.append_assoc] using steps_append hstCore (steps_append0 hstRem (steps_append hstTake hstCopy))
      have hstAll := steps_append hbe hstBody
      refine ⟨ls2, m3, ?_, by simp [ls2, ls1, hlsSz], ?_, ?_, ?_, ?_,
        hconst.preserve hfr03 (by omega),
        by omega, hfr03, hpresR', hseed3, hdig3⟩
      · simpa [ADDR_STR_MGF_SEED, List.append_assoc] using hstAll
      · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hlc
      · rw [getElem?_set!_ne (by decide)]; simp only [ls2, ls1]
        rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl4
      · rw [getElem?_set!_ne (by decide)]; simp only [ls2, ls1]
        rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl6
      · rw [getElem?_set!_ne (by decide)]; simp only [ls2, ls1]
        rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl7)
    hlocSz
    ⟨by rw [getElem?_set!_ne (by decide)]; exact hlM,
     by rw [getElem?_set!_ne (by decide)]; exact hlBlk,
     by rw [getElem?_set!_ne (by decide)]; exact hlPtr,
     hconst, hsz, ⟨rfl, fun _ _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, hseedBytes, by simp [readBytes]⟩
  obtain ⟨locs', mem', hst, _, _, _, _, _, hcm', hsz', hfr', hpresR', _, hdig'⟩ := hloop
  have hminEnd : min (blocks * 32) mLen = mLen := Nat.min_eq_right (by simp only [blocks]; omega)
  rw [hminEnd] at hdig'
  refine ⟨locs', mem', hst, hcm', hsz', hfr', hpresR', ?_⟩
  simpa [Spec.mgf1, blocks, f] using hdig'

private theorem steps_mgf1Loop_sha512 {mem : Mem} {locs : Array Val}
    {n mLen : Nat} {seed : Spec.Bytes}
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (hn : n = 24 ∨ n = 32) (hmLo : 1 ≤ mLen) (hmHi : mLen ≤ 49)
    (hlocSz : locs.size = 10)
    (hlN : locs[2]? = some (.i32 (BitVec.ofNat 32 n)))
    (hlM : locs[4]? = some (.i32 (BitVec.ofNat 32 mLen)))
    (hlBlk : locs[6]? = some (.i32 (BitVec.ofNat 32 ((mLen + 63) / 64))))
    (hlPtr : locs[7]? = some (.i32 (BitVec.ofNat 32 (ADDR_STR_MGF_SEED + 2 * n + 64))))
    (hseedLen : seed.length = 2 * n + 64)
    (hseedBytes : readBytes mem ADDR_STR_MGF_SEED (2 * n + 64) = seed) :
    ∃ locs' mem',
      Steps slhDsaModule { stack := [], locals := locs, mem := mem }
        (wasmFor 5 [.localGet 6] (
          storeBE32 7 5 ++
          [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, .localGet 2, u32 1, .i32Shl, u32 68, .i32Add,
           u32 ADDR_HASH_OUT, .call FN_SHA512_CORE_INNER,
           .localGet 4, .localGet 5, u32 64, .i32Mul, .i32Sub, .localSet 8,
           .localGet 8, u32 64, .i32LtU,
           .ifElse [.localGet 8, .localSet 9] [u32 64, .localSet 9],
           u32 ADDR_SLH_DIGEST, .localGet 5, u32 64, .i32Mul, .i32Add,
           u32 ADDR_HASH_OUT, .localGet 9, .memoryCopy]
        ))
        .normal { stack := [], locals := locs', mem := mem' }
        (mgf1LoopTraceSha512 n mLen) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      (∀ i, ADDR_SLH_R ≤ i → i < ADDR_SLH_R + 32 → ∀ (h1 : i < mem.size) (h2 : i < mem'.size), mem[i] = mem'[i]) ∧
      readBytes mem' ADDR_SLH_DIGEST mLen = Spec.mgf1 Spec.sha512 64 seed mLen := by
  let blocks := (mLen + 63) / 64
  let ptr := ADDR_STR_MGF_SEED + 2 * n + 64
  let f : Nat → Spec.Bytes := fun c => Spec.sha512 (seed ++ Spec.toByte c 4)
  have hfLen : ∀ c, (f c).length = 64 := fun c => Wasm.ProofSha512.sha512_len _
  have hshl : BitVec.ofNat 32 n <<< ((1#32).toNat % 32) = BitVec.ofNat 32 (2 * n) := by
    rcases hn with rfl | rfl <;> decide
  let Inv : Nat → Array Val → Mem → Prop := fun k ls m =>
    ls[2]? = some (.i32 (BitVec.ofNat 32 n)) ∧
    ls[4]? = some (.i32 (BitVec.ofNat 32 mLen)) ∧
    ls[6]? = some (.i32 (BitVec.ofNat 32 blocks)) ∧
    ls[7]? = some (.i32 (BitVec.ofNat 32 ptr)) ∧
    SlhConstantsOK m ∧
    m.size = 4 * 65536 ∧
    MemEqOutside mem m FULL_SCRATCH_BASE IO_BASE ∧
    (∀ i, ADDR_SLH_R ≤ i → i < ADDR_SLH_R + 32 → ∀ (h1 : i < mem.size) (h2 : i < m.size), mem[i] = m[i]) ∧
    readBytes m ADDR_STR_MGF_SEED (2 * n + 64) = seed ∧
    readBytes m ADDR_SLH_DIGEST (min (k * 64) mLen) = ((List.range k).flatMap f).take mLen
  have hloop := steps_wasmFor_explicit (mod := slhDsaModule) (idx := 5) (bound := [.localGet 6])
    (body := storeBE32 7 5 ++
      [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, .localGet 2, u32 1, .i32Shl, u32 68, .i32Add,
       u32 ADDR_HASH_OUT, .call FN_SHA512_CORE_INNER,
       .localGet 4, .localGet 5, u32 64, .i32Mul, .i32Sub, .localSet 8,
       .localGet 8, u32 64, .i32LtU,
       .ifElse [.localGet 8, .localSet 9] [u32 64, .localSet 9],
       u32 ADDR_SLH_DIGEST, .localGet 5, u32 64, .i32Mul, .i32Add,
       u32 ADDR_HASH_OUT, .localGet 9, .memoryCopy])
    (n := blocks) (nLocals := 10) (stk := []) (by simp only [blocks]; omega) (by decide)
    (fun c =>
      [.store ptr 1, .store (ptr + 1) 1, .store (ptr + 2) 1, .store (ptr + 3) 1] ++
      ProofSha512.sha512CoreInnerTrace 0 0 ADDR_STR_MGF_SEED (2 * n + 68) ADDR_HASH_OUT ++
      [.br (decide (mLen - c * 64 < 64)),
       .copy (ADDR_SLH_DIGEST + c * 64) ADDR_HASH_OUT (min (mLen - c * 64) 64)])
    Inv
    (by intro k _ ls m hinv _; exact step_localGet hinv.2.2.1 (steps_nil _ _))
    (by
      intro c hc ls m hinv hlsSz hlc
      rcases hinv with ⟨hl2, hl4, hl6, hl7, hcm, hmsz, hfrM, hpresR, hseedM, hdigM⟩
      have hcLt : c * 64 < mLen := by simp only [blocks] at hc; omega
      have hc32 : (BitVec.ofNat 32 c).toNat = c := bv32_toNat_lt (by omega)
      obtain ⟨m1, hbe, hsz1, hfr1, hrbC1⟩ :=
        steps_storeBE32 (mod := slhDsaModule) (ptrLoc := 7) (valLoc := 5)
          (ptr := ptr) (stk := []) (locs := ls) (mem := m) (w := BitVec.ofNat 32 c)
          (by simp only [ptr, ADDR_STR_MGF_SEED]; omega)
          (by simp only [ptr, ADDR_STR_MGF_SEED]; omega) hl7 hlc
      have hseed1 : readBytes m1 ADDR_STR_MGF_SEED (2 * n + 68) = seed ++ Spec.toByte c 4 := by
        have hlen : 2 * n + 68 = (2 * n + 64) + 4 := by omega
        rw [hlen, readBytes_append_split, readBytes_frame hfr1 (Or.inl (by simp only [ptr]; omega)),
            hseedM, (by simp only [ptr, Nat.add_assoc] : ADDR_STR_MGF_SEED + (2 * n + 64) = ptr), hrbC1, hc32]
      have hcm1 : SlhConstantsOK m1 := hcm.preserve hfr1 (by simp only [FULL_SCRATCH_BASE, ptr, ADDR_STR_MGF_SEED]; omega)
      obtain ⟨m2, hcore, hsz2, hfr2, hrbOut2⟩ :=
        slh_sha512_core_inner ADDR_STR_MGF_SEED (2 * n + 68) ADDR_HASH_OUT
          (by simp [ADDR_TAIL512, ADDR_STR_MGF_SEED]) (by simp [ADDR_STR_MGF_SEED]; omega) (by omega)
          (by simp [ADDR_TAIL512, ADDR_HASH_OUT]) (by simp [ADDR_HASH_OUT])
          m1 (seed ++ Spec.toByte c 4) hcm1.1 (by simp [hseedLen, Spec.toByte]) hseed1
          (by simp [ADDR_STR_MGF_SEED]; omega) (by simp [ADDR_HASH_OUT]; omega)
      let rem := mLen - c * 64
      let take := min rem 64
      let ls1 := ls.set! 8 (.i32 (BitVec.ofNat 32 rem))
      let ls2 := ls1.set! 9 (.i32 (BitVec.ofNat 32 take))
      obtain ⟨m3, hcp3, hsz3, hfr3, hrbCp3⟩ :=
        memCopy_ok (m := m2) (dst := ADDR_SLH_DIGEST + c * 64) (src := ADDR_HASH_OUT) (len := take)
          (by simp [ADDR_HASH_OUT]; omega) (by simp [ADDR_SLH_DIGEST]; omega)
      have hfr03 : MemEqOutside mem m3 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same hfrM
          (memEqOutside_trans_same
            (memEqOutside_widen hfr1 (by simp only [FULL_SCRATCH_BASE, ptr, ADDR_STR_MGF_SEED]; omega)
              (by simp only [ptr, ADDR_STR_MGF_SEED, IO_BASE]; omega))
            (memEqOutside_trans_same
              (memEqOutside2_widen hfr2 (by simp [FULL_SCRATCH_BASE, ADDR_ST512]) (by simp [ADDR_TAIL512, IO_BASE])
                (by simp [FULL_SCRATCH_BASE, ADDR_HASH_OUT]) (by simp [ADDR_HASH_OUT, IO_BASE]))
              (memEqOutside_widen hfr3 (by simp [FULL_SCRATCH_BASE, ADDR_SLH_DIGEST]; omega) (by simp [ADDR_SLH_DIGEST, IO_BASE]; omega))))
      have hpresR' : ∀ i, ADDR_SLH_R ≤ i → i < ADDR_SLH_R + 32 → ∀ (h1 : i < mem.size) (h2 : i < m3.size), mem[i] = m3[i] := by
        intro i hi1 hi2 hm0 hm3
        have hm' : i < m.size := by omega
        have hm1 : i < m1.size := by omega
        have hm2 : i < m2.size := by omega
        have e0 := hpresR i hi1 hi2 hm0 hm'
        have e1 := hfr1.2 i (Or.inr (by simp only [ptr, ADDR_STR_MGF_SEED, ADDR_SLH_R] at hi1 ⊢; omega)) hm' hm1
        have e2 := hfr2.2 i (Or.inr (by simp [ADDR_TAIL512, ADDR_SLH_R] at hi1 ⊢; omega))
          (Or.inl (by simp [ADDR_HASH_OUT, ADDR_SLH_R] at hi2 ⊢; omega)) hm1 hm2
        have e3 := hfr3.2 i (Or.inl (by simp [ADDR_SLH_DIGEST, ADDR_SLH_R] at hi2 ⊢; omega)) hm2 hm3
        exact e0.trans (e1.trans (e2.trans e3))
      have hseed3 : readBytes m3 ADDR_STR_MGF_SEED (2 * n + 64) = seed := by
        rw [readBytes_frame hfr3 (Or.inl (by simp [ADDR_STR_MGF_SEED, ADDR_SLH_DIGEST]; omega)),
            readBytes_frame2 hfr2 (Or.inr (by simp [ADDR_TAIL512, ADDR_STR_MGF_SEED]))
              (Or.inl (by simp [ADDR_STR_MGF_SEED, ADDR_HASH_OUT]; omega)),
            readBytes_frame hfr1 (Or.inl (by simp only [ptr]; omega)), hseedM]
      have hdig3 : readBytes m3 ADDR_SLH_DIGEST (min ((c + 1) * 64) mLen) = ((List.range (c + 1)).flatMap f).take mLen := by
        have hmin1 : min (c * 64) mLen = c * 64 := Nat.min_eq_left (by omega)
        have hmin2 : min ((c + 1) * 64) mLen = c * 64 + take := by simp only [take, rem]; omega
        rw [hmin2, readBytes_append_split]
        have hp1 : readBytes m3 ADDR_SLH_DIGEST (c * 64) = ((List.range c).flatMap f).take mLen := by
          rw [readBytes_frame hfr3 (Or.inl (by omega)),
              readBytes_frame2 hfr2 (Or.inr (by simp [ADDR_TAIL512, ADDR_SLH_DIGEST]))
                (Or.inl (by simp [ADDR_SLH_DIGEST, ADDR_HASH_OUT]; omega)),
              readBytes_frame hfr1 (Or.inr (by simp only [ptr, ADDR_STR_MGF_SEED, ADDR_SLH_DIGEST]; omega)),
              ← hmin1, hdigM]
        have hp2 : readBytes m3 (ADDR_SLH_DIGEST + c * 64) take = (f c).take take := by
          rw [hrbCp3, ← readBytes_take_eq m2 ADDR_HASH_OUT 64 take (by simp only [take]; omega), hrbOut2]
        rw [hp1, hp2, mgf1_step_take f 64 mLen c hfLen hcLt]
      have hstBody : Steps slhDsaModule { stack := [], locals := ls, mem := m1 }
          [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, .localGet 2, u32 1, .i32Shl, u32 68, .i32Add,
           u32 ADDR_HASH_OUT, .call FN_SHA512_CORE_INNER,
           .localGet 4, .localGet 5, u32 64, .i32Mul, .i32Sub, .localSet 8,
           .localGet 8, u32 64, .i32LtU,
           .ifElse [.localGet 8, .localSet 9] [u32 64, .localSet 9],
           u32 ADDR_SLH_DIGEST, .localGet 5, u32 64, .i32Mul, .i32Add,
           u32 ADDR_HASH_OUT, .localGet 9, .memoryCopy]
          .normal { stack := [], locals := ls2, mem := m3 }
          (ProofSha512.sha512CoreInnerTrace 0 0 ADDR_STR_MGF_SEED (2 * n + 68) ADDR_HASH_OUT ++
           [.br (decide (mLen - c * 64 < 64)),
            .copy (ADDR_SLH_DIGEST + c * 64) ADDR_HASH_OUT (min (mLen - c * 64) 64)]) := by
        have hstCore : Steps slhDsaModule { stack := [], locals := ls, mem := m1 }
            [u32 0, u32 0, u32 ADDR_STR_MGF_SEED, .localGet 2, u32 1, .i32Shl, u32 68, .i32Add,
             u32 ADDR_HASH_OUT, .call FN_SHA512_CORE_INNER]
            .normal { stack := [], locals := ls, mem := m2 }
            (ProofSha512.sha512CoreInnerTrace 0 0 ADDR_STR_MGF_SEED (2 * n + 68) ADDR_HASH_OUT) := by
          apply step_u32; apply step_u32; apply step_u32
          apply step_localGet hl2; apply step_u32; apply step_i32Shl; rw [hshl]
          apply step_u32; apply step_i32Add; rw [bv32_add]
          apply step_u32; exact hcore [] ls
        have hstRem : Steps slhDsaModule { stack := [], locals := ls, mem := m2 }
            [.localGet 4, .localGet 5, u32 64, .i32Mul, .i32Sub, .localSet 8]
            .normal { stack := [], locals := ls1, mem := m2 } [] := by
          apply step_localGet hl4; apply step_localGet hlc; apply step_u32
          apply step_i32Mul; rw [bv32_mul]; apply step_i32Sub
          have hsub : BitVec.ofNat 32 mLen - BitVec.ofNat 32 (c * 64) = BitVec.ofNat 32 rem := by
            apply BitVec.eq_of_toNat_eq
            have h1 : (BitVec.ofNat 32 mLen).toNat = mLen := bv32_toNat_lt (by omega)
            have h2 : (BitVec.ofNat 32 (c * 64)).toNat = c * 64 := bv32_toNat_lt (by omega)
            have h3 : (BitVec.ofNat 32 rem).toNat = rem := bv32_toNat_lt (by omega)
            rw [BitVec.toNat_sub, h1, h2, h3]; omega
          rw [hsub]; apply step_localSet (by omega); exact steps_nil _ _
        have hstTake : Steps slhDsaModule { stack := [], locals := ls1, mem := m2 }
            [.localGet 8, u32 64, .i32LtU, .ifElse [.localGet 8, .localSet 9] [u32 64, .localSet 9]]
            .normal { stack := [], locals := ls2, mem := m2 }
            [.br (decide (rem < 64))] := by
          have hl8_1 : ls1[8]? = some (.i32 (BitVec.ofNat 32 rem)) := by
            simp only [ls1]; rw [getElem?_set!_eq (by omega)]
          have hrem32 : (BitVec.ofNat 32 rem).toNat = rem := bv32_toNat_lt (by omega)
          have h64 : (64#32).toNat = 64 := rfl
          apply step_localGet hl8_1; apply step_u32; apply step_i32LtU
          rw [hrem32, h64]
          by_cases hlt : rem < 64
          · have htk : take = rem := Nat.min_eq_left (by omega)
            simp only [hlt, ↓reduceIte, decide_true]
            apply steps_if_true_normal (by decide)
            apply step_localGet hl8_1; apply step_localSet (by simp [ls1, hlsSz])
            simpa [ls2, htk] using steps_nil slhDsaModule { stack := [], locals := ls2, mem := m2 }
          · have htk : take = 64 := Nat.min_eq_right (by omega)
            simp only [hlt, ↓reduceIte, decide_false]
            apply steps_if_false_normal
            apply step_u32; apply step_localSet (by simp [ls1, hlsSz])
            simpa [ls2, htk] using steps_nil slhDsaModule { stack := [], locals := ls2, mem := m2 }
        have hstCopy : Steps slhDsaModule { stack := [], locals := ls2, mem := m2 }
            [u32 ADDR_SLH_DIGEST, .localGet 5, u32 64, .i32Mul, .i32Add,
             u32 ADDR_HASH_OUT, .localGet 9, .memoryCopy]
            .normal { stack := [], locals := ls2, mem := m3 }
            [.copy (ADDR_SLH_DIGEST + c * 64) ADDR_HASH_OUT take] := by
          have hl5_2 : ls2[5]? = some (.i32 (BitVec.ofNat 32 c)) := by
            simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hlc
          have hl9_2 : ls2[9]? = some (.i32 (BitVec.ofNat 32 take)) := by
            simp only [ls2]; rw [getElem?_set!_eq (by simp [ls1, hlsSz])]
          have hdst32 : (BitVec.ofNat 32 (ADDR_SLH_DIGEST + c * 64)).toNat = ADDR_SLH_DIGEST + c * 64 :=
            bv32_toNat_lt (by simp [ADDR_SLH_DIGEST]; omega)
          have htk32 : (BitVec.ofNat 32 take).toNat = take := bv32_toNat_lt (by simp only [take]; omega)
          apply step_u32; apply step_localGet hl5_2; apply step_u32
          apply step_i32Mul; rw [bv32_mul]; apply step_i32Add; rw [bv32_add]
          apply step_u32; apply step_localGet hl9_2
          have hcp3' : memCopy m2 (BitVec.ofNat 32 (ADDR_SLH_DIGEST + c * 64)).toNat
              (BitVec.ofNat 32 ADDR_HASH_OUT).toNat (BitVec.ofNat 32 take).toNat = .ok m3 := by
            rw [hdst32, htk32]; simpa [ADDR_HASH_OUT] using hcp3
          simpa [hdst32, ADDR_HASH_OUT, htk32] using step_memoryCopy hcp3' (steps_nil _ _)
        simpa [List.append_assoc] using steps_append hstCore (steps_append0 hstRem (steps_append hstTake hstCopy))
      have hstAll := steps_append hbe hstBody
      refine ⟨ls2, m3, ?_, by simp [ls2, ls1, hlsSz], ?_, ?_, ?_, ?_, ?_,
        hconst.preserve hfr03 (by omega),
        by omega, hfr03, hpresR', hseed3, hdig3⟩
      · simpa [ptr, List.append_assoc] using hstAll
      · simp only [ls2, ls1]; rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hlc
      · rw [getElem?_set!_ne (by decide)]; simp only [ls2, ls1]
        rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl2
      · rw [getElem?_set!_ne (by decide)]; simp only [ls2, ls1]
        rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl4
      · rw [getElem?_set!_ne (by decide)]; simp only [ls2, ls1]
        rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl6
      · rw [getElem?_set!_ne (by decide)]; simp only [ls2, ls1]
        rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hl7)
    hlocSz
    ⟨by rw [getElem?_set!_ne (by decide)]; exact hlN,
     by rw [getElem?_set!_ne (by decide)]; exact hlM,
     by rw [getElem?_set!_ne (by decide)]; exact hlBlk,
     by rw [getElem?_set!_ne (by decide)]; exact hlPtr,
     hconst, hsz, ⟨rfl, fun _ _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, hseedBytes, by simp [readBytes]⟩
  obtain ⟨locs', mem', hst, _, _, _, _, _, _, hcm', hsz', hfr', hpresR', _, hdig'⟩ := hloop
  have hminEnd : min (blocks * 64) mLen = mLen := Nat.min_eq_right (by simp only [blocks]; omega)
  rw [hminEnd] at hdig'
  refine ⟨locs', mem', hst, hcm', hsz', hfr', hpresR', ?_⟩
  simpa [Spec.mgf1, blocks, f] using hdig'

theorem fnSlhHmsgFinal_verified (pid : Nat) (hpid : pid < 12) (mem : Mem)
    (r pkSeed pkRoot ctx msg : Spec.Bytes) (useCtx : Nat)
    (hconst : SlhConstantsOK mem) (hsz : mem.size = 4 * 65536)
    (huse : useCtx = 0 ∧ ctx = [] ∨ useCtx = 1 ∧ ctx.length ≤ 255)
    (hmsgMax : msg.length < 2 ^ 56)
    (hinv : StreamHmsgInv pid r pkSeed pkRoot ctx useCtx msg mem) :
    let p := paramOfId pid
    let fullMsg := if useCtx = 0 then msg else Spec.withContext msg ctx
    ∃ mem',
      RunsExport slhDsaModule "slh_hmsg_final"
        ([pid].map (fun n => .i32 (BitVec.ofNat 32 n)))
        mem [] mem' (hmsgFinalTrace pid ctx.length useCtx msg.length) ∧
      SlhConstantsOK mem' ∧
      mem'.size = 4 * 65536 ∧
      MemEqOutside mem mem' FULL_SCRATCH_BASE IO_BASE ∧
      HmsgDoneInv pid r (Spec.Hmsg p r pkSeed pkRoot fullMsg) mem' := by
  intro p fullMsg
  have hp_eq : paramOfId pid = p := rfl
  have _ := huse
  have _ := hmsgMax
  have hprops := paramOfId_stream_props hpid
  simp only [hp_eq] at hprops
  let base := ADDR_PARAMS + pid * PARAM_STRIDE
  have hbase32 : base < 2 ^ 32 := by simp only [base, ADDR_PARAMS, PARAM_STRIDE]; omega
  have hrow := hconst.2.2 pid hpid
  have hNLoad : memLoad32LE mem (base + P_OFF_N) = .ok (BitVec.ofNat 32 p.n) := hrow.2.1
  have hFamLoad : memLoad32LE mem (base + P_OFF_FAMILY) = .ok (BitVec.ofNat 32 (familyBit p)) := hrow.1
  have hMLoad : memLoad32LE mem (base + P_OFF_M) = .ok (BitVec.ofNat 32 p.m) := hrow.2.2.2.2.2.2.2.1
  simp only [StreamHmsgInv, hp_eq] at hinv
  rcases hinv with ⟨hrLen, hpsLen, hprLen, hrbR0, hrbSeed0, hst⟩
  have hfullEq : ctxPrefix useCtx ctx ++ msg = fullMsg := ctxPrefix_append_eq useCtx ctx msg
  have hctxLen : (ctxPrefix useCtx ctx).length = if useCtx = 0 then 0 else 2 + ctx.length :=
    ctxPrefix_length useCtx ctx
  have hnBound : p.n ≤ 32 := by rcases hprops.1 with h | h | h <;> omega
  have hmLo : 1 ≤ p.m := hprops.2.1
  have hmHi : p.m ≤ 49 := hprops.2.2.1
  let locs0 : Array Val :=
    #[.i32 (BitVec.ofNat 32 pid), .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32,
      .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32]
  have hargs : ([pid].map (fun n => Val.i32 (BitVec.ofNat 32 n)) ++
      fnSlhHmsgFinal.locals.map defaultVal).toArray = locs0 := rfl
  let locs1 := locs0.set! 1 (.i32 (BitVec.ofNat 32 base))
  let locs2 := locs1.set! 2 (.i32 (BitVec.ofNat 32 p.n))
  let locs3 := locs2.set! 3 (.i32 (BitVec.ofNat 32 (familyBit p)))
  let locs4 := locs3.set! 4 (.i32 (BitVec.ofNat 32 p.m))
  have hpre : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
      (setParamBase 0 1 ++ loadParam32 1 P_OFF_N ++ [.localSet 2] ++
       loadParam32 1 P_OFF_FAMILY ++ [.localSet 3] ++ loadParam32 1 P_OFF_M ++ [.localSet 4])
      .normal { stack := [], locals := locs4, mem := mem }
      [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4, .load (base + P_OFF_M) 4] := by
    have hp1 : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        (setParamBase 0 1) .normal { stack := [], locals := locs1, mem := mem } [] :=
      steps_setParamBase (by simp [locs0]) (by simp [locs0])
    have hp2 : Steps slhDsaModule { stack := [], locals := locs1, mem := mem }
        (loadParam32 1 P_OFF_N ++ [.localSet 2] ++ loadParam32 1 P_OFF_FAMILY ++ [.localSet 3] ++
         loadParam32 1 P_OFF_M ++ [.localSet 4])
        .normal { stack := [], locals := locs4, mem := mem }
        [.load (base + P_OFF_N) 4, .load (base + P_OFF_FAMILY) 4, .load (base + P_OFF_M) 4] := by
      simp only [loadParam32, List.cons_append, List.nil_append]
      have hl1_1 : locs1[1]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs1, locs0]
      have hl1_2 : locs2[1]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs2, locs1, locs0]
      have hl1_3 : locs3[1]? = some (.i32 (BitVec.ofNat 32 base)) := by simp [locs3, locs2, locs1, locs0]
      apply step_localGet hl1_1; apply step_i32Load_off hbase32 hNLoad
      apply step_localSet (by simp [locs1, locs0])
      apply step_localGet hl1_2; apply step_i32Load_off hbase32 hFamLoad
      apply step_localSet (by simp [locs2, locs1, locs0])
      apply step_localGet hl1_3; apply step_i32Load_off hbase32 hMLoad
      apply step_localSet (by simp [locs3, locs2, locs1, locs0])
      exact steps_nil _ _
    simpa [List.append_assoc] using steps_append0 hp1 hp2
  cases hfam : p.family with
  | shake =>
    have hfamBit : familyBit p = 1 := hprops.2.2.2.2.2.1.mp hfam
    rw [hfam] at hst
    have htotLen : (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ msg)).length =
        3 * p.n + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length := by
      simp [hrLen, hpsLen, hprLen, hctxLen]; omega
    obtain ⟨m1, hfin, hrb1, hc1, hsz1, hfr1⟩ :=
      fnShake256StreamFinal_verified ADDR_SLH_DIGEST p.m mem
        (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ msg)) hst
        (by simp [ADDR_STR_KECCAK_POS, ADDR_SLH_DIGEST])
        (by simp [ADDR_SLH_DIGEST]; omega) (by simp [ADDR_SLH_DIGEST]; omega)
    have hrbR1 : readBytes m1 ADDR_SLH_R p.n = r := by
      rw [readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_STR_KECCAK_POS, ADDR_SLH_R]))
            (Or.inl (by simp [ADDR_SLH_R, ADDR_SLH_DIGEST]; omega)), hrbR0]
    have hbranch : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
        [.localGet 3, hmsgFinalBranchInstr]
        .normal { stack := [], locals := locs4, mem := m1 }
        ([.br true] ++ shake256StreamFinalTrace
          ((3 * p.n + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 136) ADDR_SLH_DIGEST p.m) := by
      have hl3 : locs4[3]? = some (.i32 1#32) := by simp [locs4, locs3, locs2, locs1, locs0, hfamBit]
      have hl4 : locs4[4]? = some (.i32 (BitVec.ofNat 32 p.m)) := by simp [locs4, locs3, locs2, locs1, locs0]
      apply step_localGet hl3
      simp only [hmsgFinalBranchInstr]
      apply steps_if_true_normal (by decide)
      apply step_u32; apply step_localGet hl4
      rw [← htotLen]; exact hfin [] locs4
    have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
        fnSlhHmsgFinal.body .normal { stack := [], locals := locs4, mem := m1 }
        (hmsgFinalTrace pid ctx.length useCtx msg.length) := by
      have htot := steps_append hpre hbranch
      simpa [fnSlhHmsgFinal, hmsgFinalBranchInstr, hmsgFinalTrace, hp_eq, base, hfam, List.append_assoc] using htot
    refine ⟨m1, ?_, hc1, by omega,
      memEqOutside2_widen hfr1 (by omega) (by simp [ADDR_STR_KECCAK_POS, IO_BASE])
        (by simp [FULL_SCRATCH_BASE, ADDR_SLH_DIGEST]) (by simp [ADDR_SLH_DIGEST, IO_BASE]; omega),
      ?_⟩
    · exact runsExport_of_steps (args := [pid].map (fun n => .i32 (BitVec.ofNat 32 n)))
        (resVals := []) (rest := [])
        slhDsaModule_export_hmsg_final slhDsaModule_func_hmsg_final
        rfl (Or.inl rfl) hbody rfl rfl
    · simp only [HmsgDoneInv, Spec.Hmsg, hp_eq, hfam]
      exact ⟨hrbR1, by simpa [hfullEq] using hrb1⟩
  | sha2 =>
    have hfamBit : familyBit p = 0 := hprops.2.2.2.2.2.2.mp hfam
    rw [hfam] at hst
    by_cases hn16 : p.n = 16
    · simp only [hn16, ↓reduceIte] at hst
      have htotLen : (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ msg)).length =
          48 + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length := by
        simp [hrLen, hpsLen, hprLen, hctxLen, hn16]; omega
      let h := Spec.sha256 (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ msg))
      obtain ⟨m1, hfin1, hrbH1, hc1, hsz1, hfr1⟩ :=
        fnSha256StreamFinal_verified (ADDR_STR_MGF_SEED + 32) (by simp [ADDR_STR_MGF_SEED])
          (Or.inr (by simp [ADDR_STR_MGF_SEED])) mem
          (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ msg))
          (by simp [ADDR_STR_MGF_SEED]; omega) hst
      have hrbR1 : readBytes m1 ADDR_SLH_R 16 = r := by
        rw [readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_SLH_R]))
              (Or.inr (by simp [ADDR_STR_MGF_SEED, ADDR_SLH_R])), ← hn16, hrbR0]
      have hseed1 : readBytes m1 ADDR_STR_MGF_SEED 64 = r ++ pkSeed ++ h := by
        have h64 : (64 : Nat) = 32 + 32 := rfl
        have h32 : readBytes mem ADDR_STR_MGF_SEED 32 = r ++ pkSeed := by
          rw [hn16] at hrbSeed0; exact hrbSeed0
        rw [h64, readBytes_append_split,
            readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_STR_MGF_SEED])) (Or.inl (by omega)),
            h32, hrbH1]
      have hseedLen : (r ++ pkSeed ++ h).length = 64 := by
        simp [h, hrLen, hpsLen, hn16, Wasm.ProofSha256.sha256_len]
      let blocks := (p.m + 31) / 32
      let locs5 := (locs4.set! 6 (.i32 (BitVec.ofNat 32 blocks))).set! 7 (.i32 (BitVec.ofNat 32 (ADDR_STR_MGF_SEED + 64)))
      obtain ⟨locs6, m2, hloop, hc2, hsz2, hfr2, hpresR2, hdig2⟩ :=
        steps_mgf1Loop_sha256 (locs := locs5) hc1 (by omega) hmLo hmHi
          (by simp [locs5, locs4, locs3, locs2, locs1, locs0])
          (by simp [locs5, locs4, locs3, locs2, locs1, locs0])
          (by simp [locs5, locs4, locs3, locs2, locs1, locs0, blocks])
          (by simp [locs5, locs4, locs3, locs2, locs1, locs0])
          hseedLen hseed1
      have hrbR2 : readBytes m2 ADDR_SLH_R 16 = r := by
        have hlenR : r.length = 16 := by omega
        have hrbR1' : readBytes m1 ADDR_SLH_R r.length = r := by rwa [hlenR]
        rw [← hlenR]
        apply readBytes_eq_of_memLoad8
        intro j hj
        have hlt1 : ADDR_SLH_R + j < m1.size := by simp [ADDR_SLH_R]; omega
        have hlt2 : ADDR_SLH_R + j < m2.size := by omega
        have heq := hpresR2 (ADDR_SLH_R + j) (by omega) (by omega) hlt1 hlt2
        have h1 := memLoad8_of_readBytes (hbound := by simp [ADDR_SLH_R]; omega) hrbR1' hj
        simp only [memLoad8, hlt1, ↓reduceDIte, Except.ok.injEq] at h1
        simp [memLoad8, hlt2, ← heq, h1]
      have hfrAll : MemEqOutside mem m2 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same
          (memEqOutside2_widen hfr1 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE])
            (by simp [FULL_SCRATCH_BASE, ADDR_STR_MGF_SEED]) (by simp [ADDR_STR_MGF_SEED, IO_BASE]))
          hfr2
      have hbranch : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
          [.localGet 3, hmsgFinalBranchInstr]
          .normal { stack := [], locals := locs6, mem := m2 }
          ([.br false, .br true] ++
            sha256StreamFinalTrace ((48 + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 64) (ADDR_STR_MGF_SEED + 32) ++
            mgf1LoopTraceSha256 p.m) := by
        have hl3 : locs4[3]? = some (.i32 0#32) := by simp [locs4, locs3, locs2, locs1, locs0, hfamBit]
        have hl2 : locs4[2]? = some (.i32 16#32) := by simp [locs4, locs3, locs2, locs1, locs0, hn16]
        have hl4 : locs4[4]? = some (.i32 (BitVec.ofNat 32 p.m)) := by simp [locs4, locs3, locs2, locs1, locs0]
        apply step_localGet hl3
        simp only [hmsgFinalBranchInstr]
        apply steps_if_false_normal
        apply step_localGet hl2; apply step_u32; apply step_i32Eq
        simp only [beq_self_eq_true, ↓reduceIte]
        apply steps_if_true_normal (by decide)
        have hsetup : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
            [u32 (ADDR_STR_MGF_SEED + 32), .call FN_SHA256_STREAM_FINAL,
             .localGet 4, u32 31, .i32Add, u32 32, .i32DivU, .localSet 6,
             u32 (ADDR_STR_MGF_SEED + 64), .localSet 7]
            .normal { stack := [], locals := locs5, mem := m1 }
            (sha256StreamFinalTrace ((48 + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 64) (ADDR_STR_MGF_SEED + 32)) := by
          have hs1 : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
              [u32 (ADDR_STR_MGF_SEED + 32), .call FN_SHA256_STREAM_FINAL]
              .normal { stack := [], locals := locs4, mem := m1 }
              (sha256StreamFinalTrace ((48 + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 64) (ADDR_STR_MGF_SEED + 32)) := by
            apply step_u32; rw [← htotLen]; exact hfin1 [] locs4
          have hs2 : Steps slhDsaModule { stack := [], locals := locs4, mem := m1 }
              [.localGet 4, u32 31, .i32Add, u32 32, .i32DivU, .localSet 6,
               u32 (ADDR_STR_MGF_SEED + 64), .localSet 7]
              .normal { stack := [], locals := locs5, mem := m1 } [] := by
            apply step_localGet hl4; apply step_u32; apply step_i32Add; rw [bv32_add]
            apply step_u32; apply step_i32DivU (by decide)
            have hdiv : BitVec.ofNat 32 (p.m + 31) / 32#32 = BitVec.ofNat 32 blocks := by
              apply BitVec.eq_of_toNat_eq
              have h1 : (BitVec.ofNat 32 (p.m + 31)).toNat = p.m + 31 := bv32_toNat_lt (by omega)
              have h2 : (BitVec.ofNat 32 blocks).toNat = blocks := bv32_toNat_lt (by simp only [blocks]; omega)
              rw [BitVec.toNat_udiv, h1, h2]; rfl
            rw [hdiv]; apply step_localSet (by simp [locs4, locs3, locs2, locs1, locs0])
            apply step_u32; apply step_localSet (by simp [locs4, locs3, locs2, locs1, locs0])
            exact steps_nil _ _
          simpa using steps_append hs1 hs2
        simpa [List.append_assoc] using steps_append hsetup hloop
      have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          fnSlhHmsgFinal.body .normal { stack := [], locals := locs6, mem := m2 }
          (hmsgFinalTrace pid ctx.length useCtx msg.length) := by
        have htot := steps_append hpre hbranch
        simpa [fnSlhHmsgFinal, hmsgFinalBranchInstr, hmsgFinalTrace, hp_eq, base, hfam, hn16, List.append_assoc] using htot
      refine ⟨m2, ?_, hc2, hsz2, hfrAll, ?_⟩
      · exact runsExport_of_steps (args := [pid].map (fun n => .i32 (BitVec.ofNat 32 n)))
          (resVals := []) (rest := [])
          slhDsaModule_export_hmsg_final slhDsaModule_func_hmsg_final
          rfl (Or.inl rfl) hbody rfl rfl
      · simp only [HmsgDoneInv, Spec.Hmsg, hp_eq, hfam, hn16, ↓reduceIte]
        exact ⟨hrbR2, by simpa [h, hfullEq, List.append_assoc] using hdig2⟩
    · -- SHA-512 branch
      simp only [hn16, ↓reduceIte] at hst
      have hn24_32 : p.n = 24 ∨ p.n = 32 := by
        rcases hprops.1 with h | h | h
        · exact absurd h hn16
        · exact Or.inl h
        · exact Or.inr h
      have hnNe : (BitVec.ofNat 32 p.n == BitVec.ofNat 32 16) = false := by
        rcases bv32_eq_16_iff (by omega : p.n < 2 ^ 32) with ⟨_, heq⟩ | ⟨h0, _⟩
        · exact absurd heq hn16
        · cases hbeq : (BitVec.ofNat 32 p.n == BitVec.ofNat 32 16)
          · rfl
          · simp [hbeq] at h0
      have hshl : BitVec.ofNat 32 p.n <<< ((1#32).toNat % 32) = BitVec.ofNat 32 (2 * p.n) := by
        rcases hn24_32 with h | h <;> rw [h] <;> decide
      have htotLen : (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ msg)).length =
          3 * p.n + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length := by
        simp [hrLen, hpsLen, hprLen, hctxLen]; omega
      let h := Spec.sha512 (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ msg))
      obtain ⟨m1, hfin1, hrbH1, hc1, hsz1, hfr1⟩ :=
        fnSha512StreamFinal_verified (ADDR_STR_MGF_SEED + 2 * p.n)
          (by simp [ADDR_STR_MGF_SEED]; omega) (by simp [ADDR_STR_MGF_SEED]; omega) mem
          (r ++ pkSeed ++ pkRoot ++ (ctxPrefix useCtx ctx ++ msg))
          (by simp [ADDR_STR_MGF_SEED]; omega) hst
      have hrbR1 : readBytes m1 ADDR_SLH_R p.n = r := by
        rw [readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_SLH_R]))
              (Or.inr (by simp [ADDR_STR_MGF_SEED, ADDR_SLH_R]; omega)), hrbR0]
      have hseed1 : readBytes m1 ADDR_STR_MGF_SEED (2 * p.n + 64) = r ++ pkSeed ++ h := by
        rw [readBytes_append_split,
            readBytes_frame2 hfr1 (Or.inr (by simp [ADDR_STR_MGF_SEED])) (Or.inl (by omega)),
            hrbSeed0, hrbH1]
      have hseedLen : (r ++ pkSeed ++ h).length = 2 * p.n + 64 := by
        simp [h, hrLen, hpsLen, Wasm.ProofSha512.sha512_len]; omega
      let blocks := (p.m + 63) / 64
      let locs5 := (locs4.set! 6 (.i32 (BitVec.ofNat 32 blocks))).set! 7 (.i32 (BitVec.ofNat 32 (ADDR_STR_MGF_SEED + 2 * p.n + 64)))
      obtain ⟨locs6, m2, hloop, hc2, hsz2, hfr2, hpresR2, hdig2⟩ :=
        steps_mgf1Loop_sha512 (locs := locs5) hc1 (by omega) hn24_32 hmLo hmHi
          (by simp [locs5, locs4, locs3, locs2, locs1, locs0])
          (by simp [locs5, locs4, locs3, locs2, locs1, locs0])
          (by simp [locs5, locs4, locs3, locs2, locs1, locs0])
          (by simp [locs5, locs4, locs3, locs2, locs1, locs0, blocks])
          (by simp [locs5, locs4, locs3, locs2, locs1, locs0])
          hseedLen hseed1
      have hrbR2 : readBytes m2 ADDR_SLH_R p.n = r := by
        have hrbR1' : readBytes m1 ADDR_SLH_R r.length = r := by rwa [hrLen]
        rw [← hrLen]
        apply readBytes_eq_of_memLoad8
        intro j hj
        have hlt1 : ADDR_SLH_R + j < m1.size := by simp [ADDR_SLH_R]; omega
        have hlt2 : ADDR_SLH_R + j < m2.size := by omega
        have heq := hpresR2 (ADDR_SLH_R + j) (by omega) (by omega) hlt1 hlt2
        have h1 := memLoad8_of_readBytes (hbound := by simp [ADDR_SLH_R]; omega) hrbR1' hj
        simp only [memLoad8, hlt1, ↓reduceDIte, Except.ok.injEq] at h1
        simp [memLoad8, hlt2, ← heq, h1]
      have hfrAll : MemEqOutside mem m2 FULL_SCRATCH_BASE IO_BASE :=
        memEqOutside_trans_same
          (memEqOutside2_widen hfr1 (by simp [FULL_SCRATCH_BASE]) (by simp [IO_BASE])
            (by simp [FULL_SCRATCH_BASE, ADDR_STR_MGF_SEED]; omega) (by simp [ADDR_STR_MGF_SEED, IO_BASE]; omega))
          hfr2
      have hbranch : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
          [.localGet 3, hmsgFinalBranchInstr]
          .normal { stack := [], locals := locs6, mem := m2 }
          ([.br false, .br false] ++
            sha512StreamFinalTrace ((3 * p.n + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 128) (ADDR_STR_MGF_SEED + 2 * p.n) ++
            mgf1LoopTraceSha512 p.n p.m) := by
        have hl3 : locs4[3]? = some (.i32 0#32) := by simp [locs4, locs3, locs2, locs1, locs0, hfamBit]
        have hl2 : locs4[2]? = some (.i32 (BitVec.ofNat 32 p.n)) := by simp [locs4, locs3, locs2, locs1, locs0]
        have hl4 : locs4[4]? = some (.i32 (BitVec.ofNat 32 p.m)) := by simp [locs4, locs3, locs2, locs1, locs0]
        apply step_localGet hl3
        simp only [hmsgFinalBranchInstr]
        apply steps_if_false_normal
        apply step_localGet hl2; apply step_u32; apply step_i32Eq
        rw [hnNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply steps_if_false_normal
        have hsetup : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
            [u32 ADDR_STR_MGF_SEED, .localGet 2, u32 1, .i32Shl, .i32Add, .call FN_SHA512_STREAM_FINAL,
             .localGet 4, u32 63, .i32Add, u32 64, .i32DivU, .localSet 6,
             u32 ADDR_STR_MGF_SEED, .localGet 2, u32 1, .i32Shl, .i32Add, u32 64, .i32Add, .localSet 7]
            .normal { stack := [], locals := locs5, mem := m1 }
            (sha512StreamFinalTrace ((3 * p.n + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 128) (ADDR_STR_MGF_SEED + 2 * p.n)) := by
          have hs1 : Steps slhDsaModule { stack := [], locals := locs4, mem := mem }
              [u32 ADDR_STR_MGF_SEED, .localGet 2, u32 1, .i32Shl, .i32Add, .call FN_SHA512_STREAM_FINAL]
              .normal { stack := [], locals := locs4, mem := m1 }
              (sha512StreamFinalTrace ((3 * p.n + (if useCtx = 0 then 0 else 2 + ctx.length) + msg.length) % 128) (ADDR_STR_MGF_SEED + 2 * p.n)) := by
            apply step_u32; apply step_localGet hl2; apply step_u32; apply step_i32Shl; rw [hshl]
            apply step_i32Add; rw [bv32_add]; rw [← htotLen]; exact hfin1 [] locs4
          have hs2 : Steps slhDsaModule { stack := [], locals := locs4, mem := m1 }
              [.localGet 4, u32 63, .i32Add, u32 64, .i32DivU, .localSet 6,
               u32 ADDR_STR_MGF_SEED, .localGet 2, u32 1, .i32Shl, .i32Add, u32 64, .i32Add, .localSet 7]
              .normal { stack := [], locals := locs5, mem := m1 } [] := by
            apply step_localGet hl4; apply step_u32; apply step_i32Add; rw [bv32_add]
            apply step_u32; apply step_i32DivU (by decide)
            have hdiv : BitVec.ofNat 32 (p.m + 63) / 64#32 = BitVec.ofNat 32 blocks := by
              apply BitVec.eq_of_toNat_eq
              have h1 : (BitVec.ofNat 32 (p.m + 63)).toNat = p.m + 63 := bv32_toNat_lt (by omega)
              have h2 : (BitVec.ofNat 32 blocks).toNat = blocks := bv32_toNat_lt (by simp only [blocks]; omega)
              rw [BitVec.toNat_udiv, h1, h2]; rfl
            rw [hdiv]; apply step_localSet (by simp [locs4, locs3, locs2, locs1, locs0])
            have hl2' : (locs4.set! 6 (.i32 (BitVec.ofNat 32 blocks)))[2]? = some (.i32 (BitVec.ofNat 32 p.n)) := by
              simp [locs4, locs3, locs2, locs1, locs0]
            apply step_u32; apply step_localGet hl2'; apply step_u32; apply step_i32Shl; rw [hshl]
            apply step_i32Add; rw [bv32_add]; apply step_u32; apply step_i32Add; rw [bv32_add]
            apply step_localSet (by simp [locs4, locs3, locs2, locs1, locs0])
            exact steps_nil _ _
          simpa using steps_append hs1 hs2
        simpa [List.append_assoc] using steps_append hsetup hloop
      have hbody : Steps slhDsaModule { stack := [], locals := locs0, mem := mem }
          fnSlhHmsgFinal.body .normal { stack := [], locals := locs6, mem := m2 }
          (hmsgFinalTrace pid ctx.length useCtx msg.length) := by
        have htot := steps_append hpre hbranch
        simpa [fnSlhHmsgFinal, hmsgFinalBranchInstr, hmsgFinalTrace, hp_eq, base, hfam, hn16, List.append_assoc] using htot
      refine ⟨m2, ?_, hc2, hsz2, hfrAll, ?_⟩
      · exact runsExport_of_steps (args := [pid].map (fun n => .i32 (BitVec.ofNat 32 n)))
          (resVals := []) (rest := [])
          slhDsaModule_export_hmsg_final slhDsaModule_func_hmsg_final
          rfl (Or.inl rfl) hbody rfl rfl
      · simp only [HmsgDoneInv, Spec.Hmsg, hp_eq, hfam, hn16, ↓reduceIte]
        exact ⟨hrbR2, by simpa [h, hfullEq, List.append_assoc] using hdig2⟩

end Wasm.ProofSlhStream
