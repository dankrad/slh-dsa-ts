import Wasm.Rules
import Wasm.ProofHelpers
import Spec.Sha256

/-!
# Wasm Proof: SHA-256, HMAC-SHA-256, and bytes_equal_core

Proves functional correctness, explicit constant-time trace independence,
memory isolation, ConstantsOK preservation, and ScratchZero for three exports
in primitivesModule: sha256_core, hmac_sha256_core, and bytes_equal_core.
-/

namespace Wasm.ProofSha256

open Wasm Wasm.Rules Wasm.ProofHelpers Wasm.PrimitivesModule Spec

/-! ## 1. Module Lookup and Pure Spec Helpers -/

private theorem sha256_export_lookup :
    lookupExport primitivesModule "sha256_core" = some FN_SHA256_CORE := by
  simp [lookupExport, primitivesModule, FN_SHA256_CORE]

private theorem hmac256_export_lookup :
    lookupExport primitivesModule "hmac_sha256_core" = some FN_HMAC_SHA256_CORE := by
  simp [lookupExport, primitivesModule, FN_HMAC_SHA256_CORE]

private theorem bytes_equal_export_lookup :
    lookupExport primitivesModule "bytes_equal_core" = some FN_BYTES_EQUAL_CORE := by
  simp [lookupExport, primitivesModule, FN_BYTES_EQUAL_CORE]

private theorem sha256_core_fn_lookup :
    primitivesModule.funcs[FN_SHA256_CORE]? = some fnSha256Core := by
  simp [primitivesModule, FN_SHA256_CORE]

private theorem sha256_core_inner_fn_lookup :
    primitivesModule.funcs[FN_SHA256_CORE_INNER]? = some fnSha256CoreInner := by
  simp [primitivesModule, FN_SHA256_CORE_INNER]

private theorem sha256_compress_fn_lookup :
    primitivesModule.funcs[FN_SHA256_COMPRESS]? = some fnSha256Compress := by
  simp [primitivesModule, FN_SHA256_COMPRESS]

private theorem hmac_sha256_fn_lookup :
    primitivesModule.funcs[FN_HMAC_SHA256_CORE]? = some fnHmacSha256Core := by
  simp [primitivesModule, FN_HMAC_SHA256_CORE]

private theorem bytes_equal_fn_lookup :
    primitivesModule.funcs[FN_BYTES_EQUAL_CORE]? = some fnBytesEqualCore := by
  simp [primitivesModule, FN_BYTES_EQUAL_CORE]

private theorem blockWords_len (block : Bytes) : (SHA256.blockWords block).length = 16 := by
  simp [SHA256.blockWords]

private theorem scheduleStep_len (w : List SHA256.Word) :
    (SHA256.scheduleStep w).length = w.length + 1 := by
  simp [SHA256.scheduleStep]

private theorem schedule_repeat_len (block : Bytes) (k : Nat) :
    (Nat.repeat SHA256.scheduleStep k (SHA256.blockWords block)).length = 16 + k := by
  induction k with
  | zero => simp [Nat.repeat, blockWords_len]
  | succ k ih =>
    change (SHA256.scheduleStep (Nat.repeat SHA256.scheduleStep k (SHA256.blockWords block))).length = 16 + (k + 1)
    rw [scheduleStep_len, ih]; omega

private theorem schedule_len (block : Bytes) : (SHA256.schedule block).length = 64 := by
  simpa [SHA256.schedule] using schedule_repeat_len block 48

private theorem compress_len (st : List SHA256.Word) (block : Bytes) :
    (SHA256.compress st block).length = 8 := by
  simp [SHA256.compress]

private theorem sha256_pad_tail_decomp (prefix_ msg : Bytes)
    (hpre : prefix_.length = 0 ∨ prefix_.length = 64)
    (htot : 8 * (prefix_.length + msg.length) < 2 ^ 64) :
    let fullBlocks := msg.length / 64
    let rem := msg.length % 64
    let tailLen := if rem < 56 then 64 else 128
    let tail := msg.drop (64 * fullBlocks) ++ [0x80#8] ++
      List.replicate (tailLen - rem - 9) 0#8 ++
      Spec.toByte (8 * (prefix_.length + msg.length)) 8
    SHA256.pad (prefix_ ++ msg) = prefix_ ++ msg.take (64 * fullBlocks) ++ tail ∧
    tail.length = tailLen ∧
    (SHA256.pad (prefix_ ++ msg)).length / 64 =
      prefix_.length / 64 + fullBlocks + (if rem < 56 then 1 else 2) := by
  intro fullBlocks rem tailLen tail
  have _ := htot
  have hmod : (prefix_ ++ msg).length % 64 = rem := by
    simp only [List.length_append, rem]
    rcases hpre with hp | hp <;> omega
  have hzero : (119 - (prefix_.length + msg.length) % 64) % 64 = tailLen - rem - 9 := by
    have hm : (prefix_.length + msg.length) % 64 = rem := by
      simpa [List.length_append] using hmod
    rw [hm]
    simp only [tailLen, rem]
    split <;> omega
  have htake : msg = msg.take (64 * fullBlocks) ++ msg.drop (64 * fullBlocks) :=
    (List.take_append_drop (64 * fullBlocks) msg).symm
  have hpad : SHA256.pad (prefix_ ++ msg) = prefix_ ++ msg.take (64 * fullBlocks) ++ tail := by
    unfold SHA256.pad
    rw [List.length_append, hzero]
    have hpm : prefix_ ++ msg = prefix_ ++ (msg.take (64 * fullBlocks) ++ msg.drop (64 * fullBlocks)) :=
      congrArg (prefix_ ++ ·) htake
    rw [hpm]
    simp only [tail, List.append_assoc]
  have htlen : tail.length = tailLen := by
    simp only [tail, List.length_append, List.length_drop, List.length_cons, List.length_nil,
      List.length_replicate, Spec.toByte, List.length_map, List.length_range, tailLen, fullBlocks, rem]
    split <;> omega
  have hplen : (SHA256.pad (prefix_ ++ msg)).length / 64 =
      prefix_.length / 64 + fullBlocks + (if rem < 56 then 1 else 2) := by
    rw [hpad, List.length_append, List.length_append, htlen, List.length_take]
    have hle : 64 * fullBlocks ≤ msg.length := Nat.mul_div_le msg.length 64
    rw [Nat.min_eq_left hle]
    simp only [tailLen]
    rcases hpre with hp | hp <;> (split <;> omega)
  exact ⟨hpad, htlen, hplen⟩

private theorem list_drop_take_append_middle {α : Type} (a b c : List α) (off len : Nat)
    (h1 : a.length ≤ off) (h2 : off + len ≤ a.length + b.length) :
    ((a ++ b ++ c).drop off).take len = (b.drop (off - a.length)).take len := by
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le h1, List.nil_append,
      List.drop_append, List.take_append_of_le_length]
  rw [List.length_drop]; omega

private theorem foldl_range_add_congr {α : Type} (f g : α → Nat → α) (base n : Nat) (init : α)
    (h : ∀ st k, k < n → f st (base + k) = g st k) :
    ((List.range n).map (base + ·)).foldl f init = (List.range n).foldl g init := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [ih init (fun st k hk => h st k (by omega)), h _ n (by omega)]

private theorem sha256_fold_decomp (prefix_ msg : Bytes)
    (hpre : prefix_.length = 0 ∨ prefix_.length = 64)
    (htot : 8 * (prefix_.length + msg.length) < 2 ^ 64) :
    let fullBlocks := msg.length / 64
    let rem := msg.length % 64
    let tailLen := if rem < 56 then 64 else 128
    let tail := msg.drop (64 * fullBlocks) ++ [0x80#8] ++
      List.replicate (tailLen - rem - 9) 0#8 ++
      Spec.toByte (8 * (prefix_.length + msg.length)) 8
    let st0 := if prefix_.length = 64 then SHA256.compress SHA256.H0 prefix_ else SHA256.H0
    let st1 := (List.range fullBlocks).foldl
      (fun st k => SHA256.compress st ((msg.drop (64 * k)).take 64)) st0
    let st2 := SHA256.compress st1 (tail.take 64)
    let st3 := if rem < 56 then st2 else SHA256.compress st2 ((tail.drop 64).take 64)
    SHA256.sha256 (prefix_ ++ msg) = st3.flatMap (fun w => Spec.toByte w.toNat 4) := by
  intro fullBlocks rem tailLen tail st0 st1 st2 st3
  obtain ⟨hpad, htlen, hplen⟩ := sha256_pad_tail_decomp prefix_ msg hpre htot
  unfold SHA256.sha256
  dsimp only
  rw [hplen]
  have hle : 64 * fullBlocks ≤ msg.length := Nat.mul_div_le msg.length 64
  have htakeLen : (msg.take (64 * fullBlocks)).length = 64 * fullBlocks := by
    rw [List.length_take, Nat.min_eq_left hle]
  have hpreDiv : 64 * (prefix_.length / 64) = prefix_.length := by
    rcases hpre with hp | hp <;> omega
  rw [List.range_add, List.foldl_append, List.range_add, List.foldl_append]
  have hstep0 : (List.range (prefix_.length / 64)).foldl
      (fun st k => SHA256.compress st (SHA256.blockAt (SHA256.pad (prefix_ ++ msg)) k))
      SHA256.H0 = st0 := by
    rcases hpre with hp | hp
    · simp [st0, hp]
    · simp only [st0, hp, ↓reduceIte]
      have h1 : 64 / 64 = 1 := rfl
      rw [h1, List.range_one, List.foldl_cons, List.foldl_nil]
      congr 1
      unfold SHA256.blockAt
      rw [hpad, List.append_assoc]
      simp [hp]
  rw [hstep0]
  have hstep1 : ((List.range fullBlocks).map (prefix_.length / 64 + ·)).foldl
      (fun st k => SHA256.compress st (SHA256.blockAt (SHA256.pad (prefix_ ++ msg)) k))
      st0 = st1 := by
    apply foldl_range_add_congr
    intro st k hk
    congr 1
    unfold SHA256.blockAt
    rw [hpad]
    have hoff : 64 * (prefix_.length / 64 + k) = prefix_.length + 64 * k := by omega
    rw [hoff]
    rw [list_drop_take_append_middle prefix_ (msg.take (64 * fullBlocks)) tail
      (prefix_.length + 64 * k) 64 (by omega) (by rw [htakeLen]; omega)]
    rw [show prefix_.length + 64 * k - prefix_.length = 64 * k by omega]
    rw [List.drop_take, List.take_take]
    rw [Nat.min_eq_left (by omega)]
  rw [hstep1]
  have hbaseOff : (prefix_ ++ msg.take (64 * fullBlocks)).length =
      64 * (prefix_.length / 64 + fullBlocks) := by
    rw [List.length_append, htakeLen]; omega
  have hb0 : SHA256.blockAt (SHA256.pad (prefix_ ++ msg)) (prefix_.length / 64 + fullBlocks) =
      tail.take 64 := by
    unfold SHA256.blockAt
    rw [hpad, ← hbaseOff, List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _),
        List.nil_append, Nat.sub_self, List.drop_zero]
  by_cases hrem : rem < 56
  · have hif1 : (if rem < 56 then 1 else 2) = 1 := by simp [hrem]
    have hst3 : st3 = st2 := by simp [st3, hrem]
    rw [hif1, hst3, List.range_one, List.map_cons, List.map_nil,
        List.foldl_cons, List.foldl_nil, Nat.add_zero, hb0]
  · have hif2 : (if rem < 56 then 1 else 2) = 2 := by simp [hrem]
    have hst3 : st3 = SHA256.compress st2 ((tail.drop 64).take 64) := by simp [st3, hrem]
    rw [hif2, hst3]
    have hr2 : List.range 2 = [0, 1] := rfl
    rw [hr2]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.add_zero]
    have hb1 : SHA256.blockAt (SHA256.pad (prefix_ ++ msg)) (prefix_.length / 64 + fullBlocks + 1) =
        (tail.drop 64).take 64 := by
      unfold SHA256.blockAt
      rw [hpad, show 64 * (prefix_.length / 64 + fullBlocks + 1) =
        (prefix_ ++ msg.take (64 * fullBlocks)).length + 64 by rw [hbaseOff]; omega]
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
    rw [hb0, hb1]

/-! ## 2. SHA-256 State Abstraction -/

def StAt (mem : Mem) (st : List (BitVec 32)) : Prop :=
  st.length = 8 ∧ ADDR_ST256 + 32 ≤ mem.size ∧
  ∀ i, i < 8 → memLoad32LE mem (ADDR_ST256 + 4 * i) = .ok st[i]!

def WAt (mem : Mem) (w : List (BitVec 32)) (n : Nat) : Prop :=
  n ≤ w.length ∧ ADDR_W256 + 4 * n ≤ mem.size ∧
  ∀ i, i < n → memLoad32LE mem (ADDR_W256 + 4 * i) = .ok w[i]!

private theorem stAt_frame {mem1 mem2 st lo hi}
    (hst : StAt mem1 st) (hf : MemEqOutside mem1 mem2 lo hi)
    (hdisj : ADDR_ST256 + 32 ≤ lo ∨ hi ≤ ADDR_ST256) :
    StAt mem2 st := by
  rcases hst with ⟨hlen, hbound, hloads⟩
  have hszeq := hf.size_eq
  refine ⟨hlen, by omega, fun i hi8 => ?_⟩
  rw [memLoad32LE_frame hf (by
    rcases hdisj with h | h
    · left; simp [ADDR_ST256] at *; omega
    · right; simp [ADDR_ST256] at *; omega)]
  exact hloads i hi8

private theorem wAt_frame {mem1 mem2 w n lo hi}
    (hw : WAt mem1 w n) (hf : MemEqOutside mem1 mem2 lo hi)
    (hdisj : ADDR_W256 + 4 * n ≤ lo ∨ hi ≤ ADDR_W256) :
    WAt mem2 w n := by
  rcases hw with ⟨hlen, hbound, hloads⟩
  have hszeq := hf.size_eq
  refine ⟨hlen, by omega, fun i hi => ?_⟩
  rw [memLoad32LE_frame hf (by
    rcases hdisj with h | h
    · left; simp [ADDR_W256] at *; omega
    · right; simp [ADDR_W256] at *; omega)]
  exact hloads i hi

/-! ## 3. SHA-256 Compress Function -/

def loadBE32Trace (ptr : Nat) : List WasmLeak :=
  [.load ptr 1, .load (ptr + 1) 1, .load (ptr + 2) 1, .load (ptr + 3) 1]

def storeBE32Trace (ptr : Nat) : List WasmLeak :=
  [.store ptr 1, .store (ptr + 1) 1, .store (ptr + 2) 1, .store (ptr + 3) 1]

def storeBE64Trace (ptr : Nat) : List WasmLeak :=
  [.store ptr 1, .store (ptr + 1) 1, .store (ptr + 2) 1, .store (ptr + 3) 1,
   .store (ptr + 4) 1, .store (ptr + 5) 1, .store (ptr + 6) 1, .store (ptr + 7) 1]

def sha256CompressTrace (blockPtr : Nat) : List WasmLeak :=
  wasmForTrace 16 (fun k => loadBE32Trace (blockPtr + 4 * k) ++ [.store (ADDR_W256 + 4 * k) 4]) ++
  wasmForTrace 48 (fun k =>
    [.load (ADDR_W256 + 4 * (k + 16 - 15)) 4,
     .load (ADDR_W256 + 4 * (k + 16 - 2)) 4,
     .load (ADDR_W256 + 4 * (k + 16 - 7)) 4,
     .load (ADDR_W256 + 4 * (k + 16 - 16)) 4,
     .store (ADDR_W256 + 4 * (k + 16)) 4]) ++
  [.load (ADDR_ST256 + 0) 4, .load (ADDR_ST256 + 4) 4, .load (ADDR_ST256 + 8) 4, .load (ADDR_ST256 + 12) 4,
   .load (ADDR_ST256 + 16) 4, .load (ADDR_ST256 + 20) 4, .load (ADDR_ST256 + 24) 4, .load (ADDR_ST256 + 28) 4] ++
  wasmForTrace 64 (fun k => [.load (ADDR_K256 + 4 * k) 4, .load (ADDR_W256 + 4 * k) 4]) ++
  [.load (ADDR_ST256 + 0) 4, .store (ADDR_ST256 + 0) 4,
   .load (ADDR_ST256 + 4) 4, .store (ADDR_ST256 + 4) 4,
   .load (ADDR_ST256 + 8) 4, .store (ADDR_ST256 + 8) 4,
   .load (ADDR_ST256 + 12) 4, .store (ADDR_ST256 + 12) 4,
   .load (ADDR_ST256 + 16) 4, .store (ADDR_ST256 + 16) 4,
   .load (ADDR_ST256 + 20) 4, .store (ADDR_ST256 + 20) 4,
   .load (ADDR_ST256 + 24) 4, .store (ADDR_ST256 + 24) 4,
   .load (ADDR_ST256 + 28) 4, .store (ADDR_ST256 + 28) 4]

private theorem sha256_compress_init_locals (p : BitVec 32) :
    ([Val.i32 p] ++ fnSha256Compress.locals.map defaultVal).toArray =
    #[.i32 p, .i32 0#32, .i32 0#32,
      .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32,
      .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32] := by
  simp [fnSha256Compress, defaultVal]

private theorem set8_up_gets (l : Array Val) (hsz : l.size = 16)
    (v0 v1 v2 v3 v4 v5 v6 v7 idxVal : Val) :
    let l' := (((((((l.set! 3 v0).set! 4 v1).set! 5 v2).set! 6 v3).set! 7 v4).set! 8 v5).set! 9 v6).set! 10 v7
    let l'' := l'.set! 1 idxVal
    l''[3]? = some v0 ∧ l''[4]? = some v1 ∧ l''[5]? = some v2 ∧ l''[6]? = some v3 ∧
    l''[7]? = some v4 ∧ l''[8]? = some v5 ∧ l''[9]? = some v6 ∧ l''[10]? = some v7 := by
  intro l' l''
  have s3 : (l.set! 3 v0).size = 16 := by simp [hsz]
  have s4 : ((l.set! 3 v0).set! 4 v1).size = 16 := by simp [hsz]
  have s5 : (((l.set! 3 v0).set! 4 v1).set! 5 v2).size = 16 := by simp [hsz]
  have s6 : ((((l.set! 3 v0).set! 4 v1).set! 5 v2).set! 6 v3).size = 16 := by simp [hsz]
  have s7 : (((((l.set! 3 v0).set! 4 v1).set! 5 v2).set! 6 v3).set! 7 v4).size = 16 := by simp [hsz]
  have s8 : ((((((l.set! 3 v0).set! 4 v1).set! 5 v2).set! 6 v3).set! 7 v4).set! 8 v5).size = 16 := by simp [hsz]
  have s9 : (((((((l.set! 3 v0).set! 4 v1).set! 5 v2).set! 6 v3).set! 7 v4).set! 8 v5).set! 9 v6).size = 16 := by simp [hsz]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)

private theorem set8_dn_gets (l : Array Val) (hsz : l.size = 16)
    (v0 v1 v2 v3 v4 v5 v6 v7 : Val) (idxVal : Val) :
    let l' := (((((((l.set! 10 v7).set! 9 v6).set! 8 v5).set! 7 v4).set! 6 v3).set! 5 v2).set! 4 v1).set! 3 v0
    let l'' := l'.set! 1 idxVal
    l''[3]? = some v0 ∧ l''[4]? = some v1 ∧ l''[5]? = some v2 ∧ l''[6]? = some v3 ∧
    l''[7]? = some v4 ∧ l''[8]? = some v5 ∧ l''[9]? = some v6 ∧ l''[10]? = some v7 := by
  intro l' l''
  have s10 : (l.set! 10 v7).size = 16 := by simp [hsz]
  have s9  : ((l.set! 10 v7).set! 9 v6).size = 16 := by simp [hsz]
  have s8  : (((l.set! 10 v7).set! 9 v6).set! 8 v5).size = 16 := by simp [hsz]
  have s7  : ((((l.set! 10 v7).set! 9 v6).set! 8 v5).set! 7 v4).size = 16 := by simp [hsz]
  have s6  : (((((l.set! 10 v7).set! 9 v6).set! 8 v5).set! 7 v4).set! 6 v3).size = 16 := by simp [hsz]
  have s5  : ((((((l.set! 10 v7).set! 9 v6).set! 8 v5).set! 7 v4).set! 6 v3).set! 5 v2).size = 16 := by simp [hsz]
  have s4  : (((((((l.set! 10 v7).set! 9 v6).set! 8 v5).set! 7 v4).set! 6 v3).set! 5 v2).set! 4 v1).size = 16 := by simp [hsz]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
  · dsimp only [l'', l']; rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)

theorem fnSha256Compress_verified (blockPtr : Nat)
    (hBlockBase : ADDR_TAIL256 ≤ blockPtr)
    (hBlockBound : blockPtr + 64 < 2 ^ 32)
    (mem : Mem) (st : List (BitVec 32)) (block : List (BitVec 8))
    (hconst : ConstantsOK mem) (hst : StAt mem st)
    (hblen : block.length = 64) (hbytes : readBytes mem blockPtr 64 = block)
    (hmem : blockPtr + 64 ≤ mem.size) :
    ∃ mem',
      (∀ stk locs, Steps primitivesModule
        { stack := .i32 (BitVec.ofNat 32 blockPtr) :: stk, locals := locs, mem := mem }
        [.call FN_SHA256_COMPRESS]
        .normal { stack := stk, locals := locs, mem := mem' }
        (sha256CompressTrace blockPtr)) ∧
      StAt mem' (SHA256.compress st block) ∧
      mem'.size = mem.size ∧
      MemEqOutside mem mem' ADDR_ST256 ADDR_TAIL256 := by
  have hIO : IO_BASE ≤ mem.size := hconst.1
  let initLocs : Array Val := #[.i32 (BitVec.ofNat 32 blockPtr), .i32 0#32, .i32 0#32,
    .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32,
    .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32]
  -- Loop 1: Load 16 big-endian 64-bit words from blockPtr into ADDR_W256
  obtain ⟨locs1, mem1, hsteps1, hsz1, _, hinv1⟩ :=
    steps_wasmFor_explicit (mod := primitivesModule) (idx := 1)
      (bound := [u32 16])
      (body := [.localGet 0, .localGet 1, u32 4, .i32Mul, .i32Add, .localSet 2,
                u32 ADDR_W256, .localGet 1, u32 4, .i32Mul, .i32Add] ++
               loadBE32 2 ++ [.i32Store 0])
      (n := 16) (nLocals := 16) (stk := []) (locs := initLocs) (mem := mem)
      (Inv := fun k l m =>
        l[0]? = some (.i32 (BitVec.ofNat 32 blockPtr)) ∧
        MemEqOutside mem m ADDR_W256 ADDR_TAIL256 ∧
        WAt m (SHA256.blockWords block) k)
      (trIter := fun k => loadBE32Trace (blockPtr + 4 * k) ++ [.store (ADDR_W256 + 4 * k) 4])
      (by decide) (by omega)
      (fun k _ l m _ _ => steps_bound_const _ 16 [.i32 (BitVec.ofNat 32 k)] l m)
      (fun k hk l m ⟨hl0, hfr, hwat⟩ hsz hl1 => by
        have hmsz : m.size = mem.size := hfr.size_eq.symm
        have hblk : readBytes m blockPtr 64 = block := by
          rw [readBytes_frame hfr (Or.inr (by simp [ADDR_TAIL256] at hBlockBase ⊢; omega))]; exact hbytes
        have hbyte : ∀ j, j < 4 → memLoad8 m (blockPtr + 4 * k + j) = .ok block[4 * k + j]! := fun j hj => by
          have hidx : 4 * k + j < block.length := by omega
          have h1 := memLoad8_of_readBytes (m := m) (src := blockPtr) (by omega) (hblen ▸ hblk) hidx
          rw [show blockPtr + (4 * k + j) = blockPtr + 4 * k + j by omega] at h1
          rw [getElem!_pos block (4 * k + j) hidx]; exact h1
        let l1 := l.set! 2 (.i32 (BitVec.ofNat 32 (blockPtr + 4 * k)))
        have hl1_sz : l1.size = 16 := by simp [l1, hsz]
        have hl1_2 : l1[2]? = some (.i32 (BitVec.ofNat 32 (blockPtr + 4 * k))) := getElem?_set!_eq (by omega)
        have hl1_1 : l1[1]? = some (.i32 (BitVec.ofNat 32 k)) := by rw [getElem?_set!_ne (by omega)]; exact hl1
        have hl1_0 : l1[0]? = some (.i32 (BitVec.ofNat 32 blockPtr)) := by rw [getElem?_set!_ne (by omega)]; exact hl0
        have hw : SHA256.word block (4 * k) =
            block[4 * k]! ++ block[4 * k + 1]! ++ block[4 * k + 2]! ++ block[4 * k + 3]! := rfl
        obtain ⟨m', hst', hm'sz, hfr', hld'⟩ := memStore32LE_ok (m := m) (addr := ADDR_W256 + 4 * k)
          (v := SHA256.word block (4 * k)) (by simp [ADDR_W256, IO_BASE] at hIO ⊢; omega)
        have hpref : Steps primitivesModule { stack := [], locals := l, mem := m }
            [.localGet 0, .localGet 1, u32 4, .i32Mul, .i32Add, .localSet 2,
             u32 ADDR_W256, .localGet 1, u32 4, .i32Mul, .i32Add]
            .normal { stack := [.i32 (BitVec.ofNat 32 (ADDR_W256 + 4 * k))], locals := l1, mem := m } [] := by
          apply steps_addrMulLoc hl0 hl1
          apply step_localSet (by omega)
          apply steps_addrMul hl1_1
          exact steps_nil _ _
        have hbe0 : memLoad8 m (blockPtr + 4 * k) = .ok block[4 * k]! := by
          simpa only [Nat.add_zero] using hbyte 0 (by decide)
        have hbe := steps_loadBE32 (mod := primitivesModule) (ptrLoc := 2) (ptr := blockPtr + 4 * k)
          (stk := [.i32 (BitVec.ofNat 32 (ADDR_W256 + 4 * k))]) (locs := l1) (mem := m)
          (by omega) hl1_2 hbe0 (hbyte 1 (by decide)) (hbyte 2 (by decide))
          (hbyte 3 (by decide))
        have hsto : Steps primitivesModule
            { stack := [.i32 (SHA256.word block (4 * k)), .i32 (BitVec.ofNat 32 (ADDR_W256 + 4 * k))],
              locals := l1, mem := m }
            [.i32Store 0] .normal { stack := [], locals := l1, mem := m' }
            [.store (ADDR_W256 + 4 * k) 4] := by
          apply step_i32Store0 (by simp [ADDR_W256]; omega) hst'
          exact steps_nil _ _
        have hall : Steps primitivesModule { stack := [], locals := l, mem := m }
            ([.localGet 0, .localGet 1, u32 4, .i32Mul, .i32Add, .localSet 2,
              u32 ADDR_W256, .localGet 1, u32 4, .i32Mul, .i32Add] ++
             loadBE32 2 ++ [.i32Store 0])
            .normal { stack := [], locals := l1, mem := m' }
            (loadBE32Trace (blockPtr + 4 * k) ++ [.store (ADDR_W256 + 4 * k) 4]) := by
          have hbe' : Steps primitivesModule
              { stack := [.i32 (BitVec.ofNat 32 (ADDR_W256 + 4 * k))], locals := l1, mem := m }
              (loadBE32 2) .normal
              { stack := [.i32 (SHA256.word block (4 * k)), .i32 (BitVec.ofNat 32 (ADDR_W256 + 4 * k))], locals := l1, mem := m }
              (loadBE32Trace (blockPtr + 4 * k)) := by rw [hw]; exact hbe
          have h12 := steps_append0 hpref hbe'
          exact steps_append h12 hsto
        refine ⟨l1, m', hall, hl1_sz, hl1_1,
          by rw [getElem?_set!_ne (by omega)]; exact hl1_0,
          memEqOutside_trans hfr (memEqOutside_mono (by simp [ADDR_W256]) (by simp [ADDR_W256, ADDR_TAIL256]; omega) hfr'), ?_⟩
        refine ⟨by simp [blockWords_len]; omega, by simp [ADDR_W256, IO_BASE] at hIO ⊢; omega, fun i hi => ?_⟩
        have hbw : (SHA256.blockWords block)[i]! = SHA256.word block (4 * i) := by
          rw [getElem!_pos _ i (by simp [SHA256.blockWords]; omega)]
          simp [SHA256.blockWords]
        by_cases hik : i < k
        · rw [memLoad32LE_frame hfr' (Or.inl (by omega))]
          exact hwat.2.2 i hik
        · have hieq : i = k := by omega
          subst hieq; rw [hbw]; exact hld')
      (by simp [initLocs])
      ⟨by simp [initLocs], memEqOutside_refl mem _ _,
       ⟨by simp [blockWords_len], by simp [ADDR_W256, IO_BASE] at hIO ⊢; omega, fun i hi => by omega⟩⟩
  rcases hinv1 with ⟨_, hfr1, hwat1⟩
  -- Loop 2: Extend schedule from 16 words to 80 words
  obtain ⟨locs2, mem2, hsteps2, hsz2, _, hinv2⟩ :=
    steps_wasmFor_explicit (mod := primitivesModule) (idx := 1)
      (bound := [u32 48])
      (body := [
        .localGet 1, u32 16, .i32Add, .localSet 2,
        u32 ADDR_W256, .localGet 2, u32 15, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .localTee 13,
        u32 7, .i32Rotr,
        .localGet 13, u32 18, .i32Rotr, .i32Xor,
        .localGet 13, u32 3, .i32ShrU, .i32Xor, .localSet 14,
        u32 ADDR_W256, .localGet 2, u32 2, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .localTee 13,
        u32 17, .i32Rotr,
        .localGet 13, u32 19, .i32Rotr, .i32Xor,
        .localGet 13, u32 10, .i32ShrU, .i32Xor, .localSet 15,
        u32 ADDR_W256, .localGet 2, u32 4, .i32Mul, .i32Add,
        .localGet 15,
        u32 ADDR_W256, .localGet 2, u32 7, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add,
        .localGet 14, .i32Add,
        u32 ADDR_W256, .localGet 2, u32 16, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add,
        .i32Store 0])
      (n := 48) (nLocals := 16) (stk := []) (locs := locs1) (mem := mem1)
      (Inv := fun k _ m =>
        MemEqOutside mem m ADDR_W256 ADDR_TAIL256 ∧
        WAt m (Nat.repeat SHA256.scheduleStep k (SHA256.blockWords block)) (16 + k))
      (trIter := fun k =>
        [.load (ADDR_W256 + 4 * (k + 16 - 15)) 4,
         .load (ADDR_W256 + 4 * (k + 16 - 2)) 4,
         .load (ADDR_W256 + 4 * (k + 16 - 7)) 4,
         .load (ADDR_W256 + 4 * (k + 16 - 16)) 4,
         .store (ADDR_W256 + 4 * (k + 16)) 4])
      (by decide) (by omega)
      (fun k _ l m _ _ => steps_bound_const _ 48 [.i32 (BitVec.ofNat 32 k)] l m)
      (fun k hk l m ⟨hfr, hwat⟩ hsz hl1 => by
        let wk := Nat.repeat SHA256.scheduleStep k (SHA256.blockWords block)
        have hwk_len : wk.length = 16 + k := schedule_repeat_len block k
        have hmsz : m.size = mem.size := hfr.size_eq.symm
        let w15 := wk[k + 16 - 15]!
        let w2  := wk[k + 16 - 2]!
        let w7  := wk[k + 16 - 7]!
        let w16 := wk[k + 16 - 16]!
        have hld15 : memLoad32LE m (ADDR_W256 + 4 * (k + 16 - 15)) = .ok w15 := hwat.2.2 _ (by omega)
        have hld2  : memLoad32LE m (ADDR_W256 + 4 * (k + 16 - 2))  = .ok w2  := hwat.2.2 _ (by omega)
        have hld7  : memLoad32LE m (ADDR_W256 + 4 * (k + 16 - 7))  = .ok w7  := hwat.2.2 _ (by omega)
        have hld16 : memLoad32LE m (ADDR_W256 + 4 * (k + 16 - 16)) = .ok w16 := hwat.2.2 _ (by omega)
        let s0 := SHA256.ssig0 w15
        let s1 := SHA256.ssig1 w2
        let wNew := s1 + w7 + s0 + w16
        obtain ⟨m', hst', hm'sz, hfr', hldNew⟩ := memStore32LE_ok (m := m) (addr := ADDR_W256 + 4 * (k + 16))
          (v := wNew) (by simp [ADDR_W256, IO_BASE] at hIO ⊢; omega)
        let l1 := l.set! 2 (.i32 (BitVec.ofNat 32 (k + 16)))
        let l2 := l1.set! 13 (.i32 w15)
        let l3 := l2.set! 14 (.i32 s0)
        let l4 := l3.set! 13 (.i32 w2)
        let l5 := l4.set! 15 (.i32 s1)
        have hsteps : Steps primitivesModule { stack := [], locals := l, mem := m }
            [.localGet 1, u32 16, .i32Add, .localSet 2,
             u32 ADDR_W256, .localGet 2, u32 15, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .localTee 13,
             u32 7, .i32Rotr,
             .localGet 13, u32 18, .i32Rotr, .i32Xor,
             .localGet 13, u32 3, .i32ShrU, .i32Xor, .localSet 14,
             u32 ADDR_W256, .localGet 2, u32 2, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .localTee 13,
             u32 17, .i32Rotr,
             .localGet 13, u32 19, .i32Rotr, .i32Xor,
             .localGet 13, u32 10, .i32ShrU, .i32Xor, .localSet 15,
             u32 ADDR_W256, .localGet 2, u32 4, .i32Mul, .i32Add,
             .localGet 15,
             u32 ADDR_W256, .localGet 2, u32 7, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add,
             .localGet 14, .i32Add,
             u32 ADDR_W256, .localGet 2, u32 16, .i32Sub, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add,
             .i32Store 0]
            .normal { stack := [], locals := l5, mem := m' }
            [.load (ADDR_W256 + 4 * (k + 16 - 15)) 4,
             .load (ADDR_W256 + 4 * (k + 16 - 2)) 4,
             .load (ADDR_W256 + 4 * (k + 16 - 7)) 4,
             .load (ADDR_W256 + 4 * (k + 16 - 16)) 4,
             .store (ADDR_W256 + 4 * (k + 16)) 4] := by
          apply step_localGet hl1; apply step_u32; apply step_i32Add; rw [bv32_add]
          apply step_localSet (by omega)
          apply steps_addrSubMul (by omega) (by omega) (getElem?_set!_eq (by omega))
          apply step_i32Load0 (by simp [ADDR_W256]; omega) hld15
          apply step_localTee (by simp [hsz])
          apply step_u32; apply step_i32Rotr
          apply step_localGet (getElem?_set!_eq (by simp [hsz]))
          apply step_u32; apply step_i32Rotr; apply step_i32Xor
          apply step_localGet (getElem?_set!_eq (by simp [hsz]))
          apply step_u32; apply step_i32ShrU; apply step_i32Xor
          have hs0eq : w15.rotateRight ((BitVec.ofNat 32 7).toNat % 32) ^^^
              w15.rotateRight ((BitVec.ofNat 32 18).toNat % 32) ^^^
              w15 >>> ((BitVec.ofNat 32 3).toNat % 32) = s0 := rfl
          rw [hs0eq]
          apply step_localSet (by simp [hsz])
          have hl3_2 : l3[2]? = some (.i32 (BitVec.ofNat 32 (k + 16))) := by
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact getElem?_set!_eq (by omega)
          apply steps_addrSubMul (by omega) (by omega) hl3_2
          apply step_i32Load0 (by simp [ADDR_W256]; omega) hld2
          apply step_localTee (by simp [l3, l2, l1, hsz])
          apply step_u32; apply step_i32Rotr
          apply step_localGet (getElem?_set!_eq (by simp [l3, l2, l1, hsz]))
          apply step_u32; apply step_i32Rotr; apply step_i32Xor
          apply step_localGet (getElem?_set!_eq (by simp [l3, l2, l1, hsz]))
          apply step_u32; apply step_i32ShrU; apply step_i32Xor
          have hs1eq : w2.rotateRight ((BitVec.ofNat 32 17).toNat % 32) ^^^
              w2.rotateRight ((BitVec.ofNat 32 19).toNat % 32) ^^^
              w2 >>> ((BitVec.ofNat 32 10).toNat % 32) = s1 := rfl
          rw [hs1eq]
          apply step_localSet (by simp [l3, l2, l1, hsz])
          have hl5_2 : l5[2]? = some (.i32 (BitVec.ofNat 32 (k + 16))) := by
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hl3_2
          have hl5_15 : l5[15]? = some (.i32 s1) := getElem?_set!_eq (by simp [l4, l3, l2, l1, hsz])
          have hl5_14 : l5[14]? = some (.i32 s0) := by
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]
            exact getElem?_set!_eq (by simp [l2, l1, hsz])
          apply steps_addrMul hl5_2
          apply step_localGet hl5_15
          apply steps_addrSubMul (by omega) (by omega) hl5_2
          apply step_i32Load0 (by simp [ADDR_W256]; omega) hld7
          apply step_i32Add
          apply step_localGet hl5_14
          apply step_i32Add
          apply steps_addrSubMul (by omega) (by omega) hl5_2
          apply step_i32Load0 (by simp [ADDR_W256]; omega) hld16
          apply step_i32Add
          apply step_i32Store0 (by simp [ADDR_W256]; omega) hst'
          exact steps_nil _ _
        have hl5_sz : l5.size = 16 := by simp [l5, l4, l3, l2, l1, hsz]
        have hl5_1 : l5[1]? = some (.i32 (BitVec.ofNat 32 k)) := by
          rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega),
              getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]
          exact hl1
        refine ⟨l5, m', hsteps, hl5_sz, hl5_1,
          memEqOutside_trans hfr (memEqOutside_mono (by simp [ADDR_W256]) (by simp [ADDR_W256, ADDR_TAIL256]; omega) hfr'), ?_⟩
        have hstepEq : Nat.repeat SHA256.scheduleStep (k + 1) (SHA256.blockWords block) =
            wk ++ [wNew] := by
          change SHA256.scheduleStep wk = wk ++ [wNew]
          simp [SHA256.scheduleStep, hwk_len, wNew, s1, s0, w2, w7, w15, w16, Nat.add_comm]
        rw [hstepEq]
        refine ⟨by simp [hwk_len]; omega, by simp [ADDR_W256, IO_BASE] at hIO ⊢; omega, fun i hi => ?_⟩
        by_cases hik : i < 16 + k
        · rw [memLoad32LE_frame hfr' (Or.inl (by omega))]
          rw [getElem!_pos _ i (by simp [hwk_len]; omega), List.getElem_append_left (by omega),
              ← getElem!_pos wk i (by omega)]
          exact hwat.2.2 i hik
        · have hieq : i = 16 + k := by omega
          subst hieq
          rw [getElem!_pos _ (16 + k) (by simp [hwk_len]),
              List.getElem_append_right (by omega)]
          simp [hwk_len]
          simpa [Nat.add_comm] using hldNew)
      hsz1
      ⟨hfr1, hwat1⟩
  rcases hinv2 with ⟨hfr2, hwat2⟩
  have hst2 : StAt mem2 st :=
    stAt_frame hst hfr2 (Or.inl (by simp [ADDR_ST256, ADDR_W256]))
  -- Step 3: Load a..h from ADDR_ST256
  let l3 := (((((((locs2.set! 3 (.i32 st[0]!)).set! 4 (.i32 st[1]!)).set! 5 (.i32 st[2]!)).set! 6 (.i32 st[3]!)).set! 7 (.i32 st[4]!)).set! 8 (.i32 st[5]!)).set! 9 (.i32 st[6]!)).set! 10 (.i32 st[7]!)
  have hst_ld : ∀ j, j < 8 → memLoad32LE mem2 (ADDR_ST256 + 4 * j) = .ok st[j]! := hst2.2.2
  have hsteps3 : Steps primitivesModule { stack := [], locals := locs2, mem := mem2 }
      [u32 ADDR_ST256, .i32Load 0,  .localSet 3,
       u32 ADDR_ST256, .i32Load 4,  .localSet 4,
       u32 ADDR_ST256, .i32Load 8, .localSet 5,
       u32 ADDR_ST256, .i32Load 12, .localSet 6,
       u32 ADDR_ST256, .i32Load 16, .localSet 7,
       u32 ADDR_ST256, .i32Load 20, .localSet 8,
       u32 ADDR_ST256, .i32Load 24, .localSet 9,
       u32 ADDR_ST256, .i32Load 28, .localSet 10]
      .normal { stack := [], locals := l3, mem := mem2 }
      [.load (ADDR_ST256 + 0) 4, .load (ADDR_ST256 + 4) 4, .load (ADDR_ST256 + 8) 4, .load (ADDR_ST256 + 12) 4,
       .load (ADDR_ST256 + 16) 4, .load (ADDR_ST256 + 20) 4, .load (ADDR_ST256 + 24) 4, .load (ADDR_ST256 + 28) 4] := by
    apply step_u32; apply step_i32Load_off (by simp [ADDR_ST256]) (hst_ld 0 (by decide)); apply step_localSet (by omega)
    apply step_u32; apply step_i32Load_off (by simp [ADDR_ST256]) (hst_ld 1 (by decide)); apply step_localSet (by simp [hsz2])
    apply step_u32; apply step_i32Load_off (by simp [ADDR_ST256]) (hst_ld 2 (by decide)); apply step_localSet (by simp [hsz2])
    apply step_u32; apply step_i32Load_off (by simp [ADDR_ST256]) (hst_ld 3 (by decide)); apply step_localSet (by simp [hsz2])
    apply step_u32; apply step_i32Load_off (by simp [ADDR_ST256]) (hst_ld 4 (by decide)); apply step_localSet (by simp [hsz2])
    apply step_u32; apply step_i32Load_off (by simp [ADDR_ST256]) (hst_ld 5 (by decide)); apply step_localSet (by simp [hsz2])
    apply step_u32; apply step_i32Load_off (by simp [ADDR_ST256]) (hst_ld 6 (by decide)); apply step_localSet (by simp [hsz2])
    apply step_u32; apply step_i32Load_off (by simp [ADDR_ST256]) (hst_ld 7 (by decide)); apply step_localSet (by simp [hsz2])
    exact steps_nil _ _
  have hl3_sz : l3.size = 16 := by simp [l3, hsz2]
  -- Loop 4: 80 compression rounds
  let w := SHA256.schedule block
  have hconst2 : ConstantsOK mem2 := hconst.preserve hfr2 (by simp [ADDR_W256, SCRATCH_BASE])
  let rState : Nat → SHA256.State := fun k =>
    (List.range k).foldl (SHA256.round w) (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)
  obtain ⟨locs4, mem4, hsteps4, hsz4, _, hinv4⟩ :=
    steps_wasmFor_explicit (mod := primitivesModule) (idx := 1)
      (bound := [u32 64])
      (body := [
        .localGet 7, u32 6, .i32Rotr,
        .localGet 7, u32 11, .i32Rotr, .i32Xor,
        .localGet 7, u32 25, .i32Rotr, .i32Xor, .localSet 15,
        .localGet 10, .localGet 15, .i32Add,
        .localGet 7, .localGet 8, .i32And,
        .localGet 7, .i32Const 0xFFFFFFFF#32, .i32Xor, .localGet 9, .i32And, .i32Xor, .i32Add,
        u32 ADDR_K256, .localGet 1, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add,
        u32 ADDR_W256, .localGet 1, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add, .localSet 11,
        .localGet 3, u32 2, .i32Rotr,
        .localGet 3, u32 13, .i32Rotr, .i32Xor,
        .localGet 3, u32 22, .i32Rotr, .i32Xor, .localSet 14,
        .localGet 14,
        .localGet 3, .localGet 4, .i32And,
        .localGet 3, .localGet 5, .i32And, .i32Xor,
        .localGet 4, .localGet 5, .i32And, .i32Xor, .i32Add, .localSet 12,
        .localGet 9, .localSet 10,
        .localGet 8, .localSet 9,
        .localGet 7, .localSet 8,
        .localGet 6, .localGet 11, .i32Add, .localSet 7,
        .localGet 5, .localSet 6,
        .localGet 4, .localSet 5,
        .localGet 3, .localSet 4,
        .localGet 11, .localGet 12, .i32Add, .localSet 3])
      (n := 64) (nLocals := 16) (stk := []) (locs := l3) (mem := mem2)
      (Inv := fun k l m =>
        m = mem2 ∧
        let (a, b, c, d, e, f, g, h) := rState k
        l[3]? = some (.i32 a) ∧ l[4]? = some (.i32 b) ∧ l[5]? = some (.i32 c) ∧ l[6]? = some (.i32 d) ∧
        l[7]? = some (.i32 e) ∧ l[8]? = some (.i32 f) ∧ l[9]? = some (.i32 g) ∧ l[10]? = some (.i32 h))
      (trIter := fun k => [.load (ADDR_K256 + 4 * k) 4, .load (ADDR_W256 + 4 * k) 4])
      (by decide) (by omega)
      (fun k _ l m _ _ => steps_bound_const _ 64 [.i32 (BitVec.ofNat 32 k)] l m)
      (fun k hk l m ⟨hm2, hregs⟩ hsz hl1 => by
        subst m
        rcases hst_r : rState k with ⟨a, b, c, d, e, f, g, h⟩
        rw [hst_r] at hregs
        rcases hregs with ⟨la, lb, lc, ld, le, lf, lg, lh⟩
        have hK : memLoad32LE mem2 (ADDR_K256 + 4 * k) = .ok SHA256.K[k]! :=
          hconst2.2.2.1 k hk
        have hW : memLoad32LE mem2 (ADDR_W256 + 4 * k) = .ok w[k]! := hwat2.2.2 k hk
        let s1 := SHA256.bsig1 e
        let t1 := h + s1 + SHA256.ch e f g + SHA256.K[k]! + w[k]!
        let s0 := SHA256.bsig0 a
        let t2 := s0 + SHA256.maj a b c
        let lA := l.set! 15 (.i32 s1)
        let lB := lA.set! 11 (.i32 t1)
        let lC := lB.set! 14 (.i32 s0)
        let lD := lC.set! 12 (.i32 t2)
        let lE := (((((((lD.set! 10 (.i32 g)).set! 9 (.i32 f)).set! 8 (.i32 e)).set! 7 (.i32 (d + t1))).set! 6 (.i32 c)).set! 5 (.i32 b)).set! 4 (.i32 a)).set! 3 (.i32 (t1 + t2))
        have hsteps : Steps primitivesModule { stack := [], locals := l, mem := mem2 }
            [.localGet 7, u32 6, .i32Rotr,
             .localGet 7, u32 11, .i32Rotr, .i32Xor,
             .localGet 7, u32 25, .i32Rotr, .i32Xor, .localSet 15,
             .localGet 10, .localGet 15, .i32Add,
             .localGet 7, .localGet 8, .i32And,
             .localGet 7, .i32Const 0xFFFFFFFF#32, .i32Xor, .localGet 9, .i32And, .i32Xor, .i32Add,
             u32 ADDR_K256, .localGet 1, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add,
             u32 ADDR_W256, .localGet 1, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Add, .localSet 11,
             .localGet 3, u32 2, .i32Rotr,
             .localGet 3, u32 13, .i32Rotr, .i32Xor,
             .localGet 3, u32 22, .i32Rotr, .i32Xor, .localSet 14,
             .localGet 14,
             .localGet 3, .localGet 4, .i32And,
             .localGet 3, .localGet 5, .i32And, .i32Xor,
             .localGet 4, .localGet 5, .i32And, .i32Xor, .i32Add, .localSet 12,
             .localGet 9, .localSet 10,
             .localGet 8, .localSet 9,
             .localGet 7, .localSet 8,
             .localGet 6, .localGet 11, .i32Add, .localSet 7,
             .localGet 5, .localSet 6,
             .localGet 4, .localSet 5,
             .localGet 3, .localSet 4,
             .localGet 11, .localGet 12, .i32Add, .localSet 3]
            .normal { stack := [], locals := lE, mem := mem2 }
            [.load (ADDR_K256 + 4 * k) 4, .load (ADDR_W256 + 4 * k) 4] := by
          apply step_localGet le; apply step_u32; apply step_i32Rotr
          apply step_localGet le; apply step_u32; apply step_i32Rotr; apply step_i32Xor
          apply step_localGet le; apply step_u32; apply step_i32Rotr; apply step_i32Xor
          have hs1eq : e.rotateRight ((BitVec.ofNat 32 6).toNat % 32) ^^^
              e.rotateRight ((BitVec.ofNat 32 11).toNat % 32) ^^^
              e.rotateRight ((BitVec.ofNat 32 25).toNat % 32) = s1 := rfl
          rw [hs1eq]; apply step_localSet (by omega)
          apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact lh)
          apply step_localGet (getElem?_set!_eq (by omega)); apply step_i32Add
          apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact le)
          apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact lf); apply step_i32And
          apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact le)
          apply step_i32Const; apply step_i32Xor; rw [bv32_xor_allOnes]
          apply step_localGet (by rw [getElem?_set!_ne (by omega)]; exact lg); apply step_i32And; apply step_i32Xor
          change Steps _ { stack := .i32 (SHA256.ch e f g) :: .i32 (h + s1) :: _, locals := _, mem := _ } _ _ _ _
          apply step_i32Add
          have hlA_1 : lA[1]? = some (.i32 (BitVec.ofNat 32 k)) := by rw [getElem?_set!_ne (by omega)]; exact hl1
          apply steps_addrMul hlA_1
          apply step_i32Load0 (by simp [ADDR_K256]; omega) hK; apply step_i32Add
          apply steps_addrMul hlA_1
          apply step_i32Load0 (by simp [ADDR_W256]; omega) hW; apply step_i32Add
          apply step_localSet (by simp [lA, hsz])
          have hlB_3 : lB[3]? = some (.i32 a) := by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact la
          apply step_localGet hlB_3; apply step_u32; apply step_i32Rotr
          apply step_localGet hlB_3; apply step_u32; apply step_i32Rotr; apply step_i32Xor
          apply step_localGet hlB_3; apply step_u32; apply step_i32Rotr; apply step_i32Xor
          have hs0eq : a.rotateRight ((BitVec.ofNat 32 2).toNat % 32) ^^^
              a.rotateRight ((BitVec.ofNat 32 13).toNat % 32) ^^^
              a.rotateRight ((BitVec.ofNat 32 22).toNat % 32) = s0 := rfl
          rw [hs0eq]; apply step_localSet (by simp [lB, lA, hsz])
          have hlC_3 : lC[3]? = some (.i32 a) := by rw [getElem?_set!_ne (by omega)]; exact hlB_3
          have hlC_4 : lC[4]? = some (.i32 b) := by
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact lb
          have hlC_5 : lC[5]? = some (.i32 c) := by
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact lc
          apply step_localGet (getElem?_set!_eq (by simp [lB, lA, hsz]))
          apply step_localGet hlC_3; apply step_localGet hlC_4; apply step_i32And
          apply step_localGet hlC_3; apply step_localGet hlC_5; apply step_i32And; apply step_i32Xor
          apply step_localGet hlC_4; apply step_localGet hlC_5; apply step_i32And; apply step_i32Xor
          change Steps _ { stack := .i32 (SHA256.maj a b c) :: .i32 s0 :: _, locals := _, mem := _ } _ _ _ _
          apply step_i32Add; apply step_localSet (by simp [lC, lB, lA, hsz])
          have hszD : lD.size = 16 := by simp [lD, lC, lB, lA, hsz]
          have hd_get : ∀ j, j < 11 → lD[j]? = l[j]? := fun j hj => by
            simp only [lD, lC, lB, lA]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega),
                getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]
          have hlD_11 : lD[11]? = some (.i32 t1) := by
            simp only [lD, lC]
            rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]
            exact getElem?_set!_eq (by simp [lA, hsz])
          have hlD_12 : lD[12]? = some (.i32 t2) := getElem?_set!_eq (by simp [lC, lB, lA, hsz])
          apply step_localGet (by rw [hd_get 9 (by omega)]; exact lg); apply step_localSet (by rw [hszD]; omega)
          apply step_localGet (by rw [getElem?_set!_ne (by omega), hd_get 8 (by omega)]; exact lf); apply step_localSet (by simp [lC, lB, lA, hsz])
          apply step_localGet (by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), hd_get 7 (by omega)]; exact le); apply step_localSet (by simp [lC, lB, lA, hsz])
          apply step_localGet (by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), hd_get 6 (by omega)]; exact ld)
          apply step_localGet (by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hlD_11)
          apply step_i32Add; apply step_localSet (by simp [lC, lB, lA, hsz])
          apply step_localGet (by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), hd_get 5 (by omega)]; exact lc)
          apply step_localSet (by simp [lC, lB, lA, hsz])
          apply step_localGet (by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), hd_get 4 (by omega)]; exact lb)
          apply step_localSet (by simp [lC, lB, lA, hsz])
          apply step_localGet (by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), hd_get 3 (by omega)]; exact la)
          apply step_localSet (by simp [lC, lB, lA, hsz])
          apply step_localGet (by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hlD_11)
          apply step_localGet (by rw [getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega), getElem?_set!_ne (by omega)]; exact hlD_12)
          apply step_i32Add; apply step_localSet (by simp [lC, lB, lA, hsz])
          exact steps_nil _ _
        have hlE_sz : lE.size = 16 := by simp [lE, lD, lC, lB, lA, hsz]
        have hlE_1 : lE[1]? = some (.i32 (BitVec.ofNat 32 k)) := by
          simp only [lE, lD, lC, lB, lA]
          repeat rw [getElem?_set!_ne (by omega)]
          exact hl1
        have hrNext : rState (k + 1) = (t1 + t2, a, b, c, d + t1, e, f, g) := by
          simp only [rState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change SHA256.round w (rState k) k = _
          rw [hst_r]; rfl
        have hszD2 : lD.size = 16 := by simp [lD, lC, lB, lA, hsz]
        refine ⟨lE, mem2, hsteps, hlE_sz, hlE_1, rfl, ?_⟩
        rw [hrNext]
        exact set8_dn_gets lD hszD2 (.i32 (t1 + t2)) (.i32 a) (.i32 b) (.i32 c) (.i32 (d + t1)) (.i32 e) (.i32 f) (.i32 g) (.i32 (BitVec.ofNat 32 (k + 1))))
      hl3_sz
      ⟨rfl, by
        simp only [rState, List.range_zero, List.foldl_nil, l3]
        exact set8_up_gets locs2 hsz2 (.i32 st[0]!) (.i32 st[1]!) (.i32 st[2]!) (.i32 st[3]!) (.i32 st[4]!) (.i32 st[5]!) (.i32 st[6]!) (.i32 st[7]!) (.i32 0#32)⟩
  rcases hinv4 with ⟨hmem4, hregs4⟩
  subst mem4
  rcases hr64 : rState 64 with ⟨a, b, c, d, e, f, g, h⟩
  rw [hr64] at hregs4
  rcases hregs4 with ⟨la4, lb4, lc4, lregd4, le4, lf4, lg4, lh4⟩
  -- Step 5: Add a..h back into ADDR_ST256
  have hstSz : ADDR_ST256 + 32 ≤ mem2.size := hst2.2.1
  obtain ⟨m0, hs0, sz0, fr0, ld0⟩ := memStore32LE_ok (m := mem2) (addr := ADDR_ST256 + 0)  (v := st[0]! + a) (by omega)
  obtain ⟨m1, hs1, sz1, fr1, ld1⟩ := memStore32LE_ok (m := m0)   (addr := ADDR_ST256 + 4)  (v := st[1]! + b) (by omega)
  obtain ⟨m2, hs2, sz2, fr2, ld2⟩ := memStore32LE_ok (m := m1)   (addr := ADDR_ST256 + 8) (v := st[2]! + c) (by omega)
  obtain ⟨m3, hs3, sz3, fr3, ld3⟩ := memStore32LE_ok (m := m2)   (addr := ADDR_ST256 + 12) (v := st[3]! + d) (by omega)
  obtain ⟨m4, hs4, sz4, fr4, ld4⟩ := memStore32LE_ok (m := m3)   (addr := ADDR_ST256 + 16) (v := st[4]! + e) (by omega)
  obtain ⟨m5, hs5, sz5, fr5, ld5⟩ := memStore32LE_ok (m := m4)   (addr := ADDR_ST256 + 20) (v := st[5]! + f) (by omega)
  obtain ⟨m6, hs6, sz6, fr6, ld6⟩ := memStore32LE_ok (m := m5)   (addr := ADDR_ST256 + 24) (v := st[6]! + g) (by omega)
  obtain ⟨m7, hs7, sz7, fr7, ld7⟩ := memStore32LE_ok (m := m6)   (addr := ADDR_ST256 + 28) (v := st[7]! + h) (by omega)
  have hsteps5 : Steps primitivesModule { stack := [], locals := locs4, mem := mem2 }
      [u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 0,  .localGet 3,  .i32Add, .i32Store 0,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 4,  .localGet 4,  .i32Add, .i32Store 4,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 8, .localGet 5,  .i32Add, .i32Store 8,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 12, .localGet 6,  .i32Add, .i32Store 12,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 16, .localGet 7,  .i32Add, .i32Store 16,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 20, .localGet 8,  .i32Add, .i32Store 20,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 24, .localGet 9,  .i32Add, .i32Store 24,
       u32 ADDR_ST256, u32 ADDR_ST256, .i32Load 28, .localGet 10, .i32Add, .i32Store 28]
      .normal { stack := [], locals := locs4, mem := m7 }
      [.load (ADDR_ST256 + 0) 4, .store (ADDR_ST256 + 0) 4,
       .load (ADDR_ST256 + 4) 4, .store (ADDR_ST256 + 4) 4,
       .load (ADDR_ST256 + 8) 4, .store (ADDR_ST256 + 8) 4,
       .load (ADDR_ST256 + 12) 4, .store (ADDR_ST256 + 12) 4,
       .load (ADDR_ST256 + 16) 4, .store (ADDR_ST256 + 16) 4,
       .load (ADDR_ST256 + 20) 4, .store (ADDR_ST256 + 20) 4,
       .load (ADDR_ST256 + 24) 4, .store (ADDR_ST256 + 24) 4,
       .load (ADDR_ST256 + 28) 4, .store (ADDR_ST256 + 28) 4] := by
    apply step_u32; apply step_u32; apply step_i32Load_off (by simp [ADDR_ST256]) (hst_ld 0 (by decide))
    apply step_localGet la4; apply step_i32Add; apply step_i32Store_off (by simp [ADDR_ST256]) hs0
    apply step_u32; apply step_u32
    apply step_i32Load_off (by simp [ADDR_ST256]) (by rw [memLoad32LE_frame fr0 (Or.inr (by omega))]; exact hst_ld 1 (by decide))
    apply step_localGet lb4; apply step_i32Add; apply step_i32Store_off (by simp [ADDR_ST256]) hs1
    apply step_u32; apply step_u32
    apply step_i32Load_off (by simp [ADDR_ST256]) (by rw [memLoad32LE_frame fr1 (Or.inr (by omega)), memLoad32LE_frame fr0 (Or.inr (by omega))]; exact hst_ld 2 (by decide))
    apply step_localGet lc4; apply step_i32Add; apply step_i32Store_off (by simp [ADDR_ST256]) hs2
    apply step_u32; apply step_u32
    apply step_i32Load_off (by simp [ADDR_ST256]) (by rw [memLoad32LE_frame fr2 (Or.inr (by omega)), memLoad32LE_frame fr1 (Or.inr (by omega)), memLoad32LE_frame fr0 (Or.inr (by omega))]; exact hst_ld 3 (by decide))
    apply step_localGet lregd4; apply step_i32Add; apply step_i32Store_off (by simp [ADDR_ST256]) hs3
    apply step_u32; apply step_u32
    apply step_i32Load_off (by simp [ADDR_ST256]) (by rw [memLoad32LE_frame fr3 (Or.inr (by omega)), memLoad32LE_frame fr2 (Or.inr (by omega)), memLoad32LE_frame fr1 (Or.inr (by omega)), memLoad32LE_frame fr0 (Or.inr (by omega))]; exact hst_ld 4 (by decide))
    apply step_localGet le4; apply step_i32Add; apply step_i32Store_off (by simp [ADDR_ST256]) hs4
    apply step_u32; apply step_u32
    apply step_i32Load_off (by simp [ADDR_ST256]) (by rw [memLoad32LE_frame fr4 (Or.inr (by omega)), memLoad32LE_frame fr3 (Or.inr (by omega)), memLoad32LE_frame fr2 (Or.inr (by omega)), memLoad32LE_frame fr1 (Or.inr (by omega)), memLoad32LE_frame fr0 (Or.inr (by omega))]; exact hst_ld 5 (by decide))
    apply step_localGet lf4; apply step_i32Add; apply step_i32Store_off (by simp [ADDR_ST256]) hs5
    apply step_u32; apply step_u32
    apply step_i32Load_off (by simp [ADDR_ST256]) (by rw [memLoad32LE_frame fr5 (Or.inr (by omega)), memLoad32LE_frame fr4 (Or.inr (by omega)), memLoad32LE_frame fr3 (Or.inr (by omega)), memLoad32LE_frame fr2 (Or.inr (by omega)), memLoad32LE_frame fr1 (Or.inr (by omega)), memLoad32LE_frame fr0 (Or.inr (by omega))]; exact hst_ld 6 (by decide))
    apply step_localGet lg4; apply step_i32Add; apply step_i32Store_off (by simp [ADDR_ST256]) hs6
    apply step_u32; apply step_u32
    apply step_i32Load_off (by simp [ADDR_ST256]) (by rw [memLoad32LE_frame fr6 (Or.inr (by omega)), memLoad32LE_frame fr5 (Or.inr (by omega)), memLoad32LE_frame fr4 (Or.inr (by omega)), memLoad32LE_frame fr3 (Or.inr (by omega)), memLoad32LE_frame fr2 (Or.inr (by omega)), memLoad32LE_frame fr1 (Or.inr (by omega)), memLoad32LE_frame fr0 (Or.inr (by omega))]; exact hst_ld 7 (by decide))
    apply step_localGet lh4; apply step_i32Add; apply step_i32Store_off (by simp [ADDR_ST256]) hs7
    exact steps_nil _ _
  have hfr5 : MemEqOutside mem2 m7 ADDR_ST256 (ADDR_ST256 + 32) :=
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr0) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr1) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr2) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr3) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr4) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr5) <|
    memEqOutside_trans (memEqOutside_mono (by omega) (by omega) fr6)
      (memEqOutside_mono (by omega) (by omega) fr7)
  have hfrAll : MemEqOutside mem m7 ADDR_ST256 ADDR_TAIL256 :=
    memEqOutside_trans
      (memEqOutside_mono (by simp [ADDR_ST256, ADDR_W256]) (Nat.le_refl _) hfr2)
      (memEqOutside_mono (Nat.le_refl _) (by simp [ADDR_ST256, ADDR_TAIL256]) hfr5)
  have hbody : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
      fnSha256Compress.body .normal { stack := [], locals := locs4, mem := m7 }
      (sha256CompressTrace blockPtr) := by
    have h12 := steps_append hsteps1 hsteps2
    have h123 := steps_append h12 hsteps3
    have h1234 := steps_append h123 hsteps4
    have h12345 := steps_append h1234 hsteps5
    simpa [fnSha256Compress, sha256CompressTrace, List.append_assoc] using h12345
  have hstOut : StAt m7 (SHA256.compress st block) := by
    have hceq : SHA256.compress st block =
        [st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d,
         st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h] := by
      have hr64' : (List.range 64).foldl (SHA256.round (SHA256.schedule block))
          (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!) = (a, b, c, d, e, f, g, h) := hr64
      unfold SHA256.compress; dsimp only
      rw [hr64']
    rw [hceq]
    refine ⟨rfl, by omega, fun i hi => ?_⟩
    match i with
    | 0 => rw [memLoad32LE_frame fr7 (Or.inl (by omega)), memLoad32LE_frame fr6 (Or.inl (by omega)), memLoad32LE_frame fr5 (Or.inl (by omega)), memLoad32LE_frame fr4 (Or.inl (by omega)), memLoad32LE_frame fr3 (Or.inl (by omega)), memLoad32LE_frame fr2 (Or.inl (by omega)), memLoad32LE_frame fr1 (Or.inl (by omega))]; simpa using ld0
    | 1 => rw [memLoad32LE_frame fr7 (Or.inl (by omega)), memLoad32LE_frame fr6 (Or.inl (by omega)), memLoad32LE_frame fr5 (Or.inl (by omega)), memLoad32LE_frame fr4 (Or.inl (by omega)), memLoad32LE_frame fr3 (Or.inl (by omega)), memLoad32LE_frame fr2 (Or.inl (by omega))]; simpa using ld1
    | 2 => rw [memLoad32LE_frame fr7 (Or.inl (by omega)), memLoad32LE_frame fr6 (Or.inl (by omega)), memLoad32LE_frame fr5 (Or.inl (by omega)), memLoad32LE_frame fr4 (Or.inl (by omega)), memLoad32LE_frame fr3 (Or.inl (by omega))]; simpa using ld2
    | 3 => rw [memLoad32LE_frame fr7 (Or.inl (by omega)), memLoad32LE_frame fr6 (Or.inl (by omega)), memLoad32LE_frame fr5 (Or.inl (by omega)), memLoad32LE_frame fr4 (Or.inl (by omega))]; simpa using ld3
    | 4 => rw [memLoad32LE_frame fr7 (Or.inl (by omega)), memLoad32LE_frame fr6 (Or.inl (by omega)), memLoad32LE_frame fr5 (Or.inl (by omega))]; simpa using ld4
    | 5 => rw [memLoad32LE_frame fr7 (Or.inl (by omega)), memLoad32LE_frame fr6 (Or.inl (by omega))]; simpa using ld5
    | 6 => rw [memLoad32LE_frame fr7 (Or.inl (by omega))]; simpa using ld6
    | 7 => simpa using ld7
  refine ⟨m7, fun stk locs => ?_, hstOut, hfrAll.size_eq.symm, hfrAll⟩
  have hinit : ([Val.i32 (BitVec.ofNat 32 blockPtr)] ++ fnSha256Compress.locals.map defaultVal).toArray = initLocs :=
    sha256_compress_init_locals blockPtr
  have hcall := steps_call_void (mod := primitivesModule) (fIdx := FN_SHA256_COMPRESS)
    (fn := fnSha256Compress) (args := [.i32 (BitVec.ofNat 32 blockPtr)])
    (stk := stk) (locs := locs) (mem := mem) (calleeSt := { stack := [], locals := locs4, mem := m7 })
    sha256_compress_fn_lookup rfl rfl rfl (Or.inl rfl) (by rw [hinit]; exact hbody)
  simpa using hcall


/-! ## 4. fnSha256CoreInner Verification -/

private theorem set!_set!_same {α : Type} (a : Array α) (i : Nat) (v1 v2 : α) :
    (a.set! i v1).set! i v2 = a.set! i v2 := by
  apply Array.ext_getElem?
  intro idx
  by_cases hi : idx = i
  · subst hi
    by_cases hlt : idx < a.size
    · rw [getElem?_set!_eq (by simpa using hlt), getElem?_set!_eq hlt]
    · have h1 : ((a.set! idx v1).set! idx v2).size = a.size := by simp
      have h2 : (a.set! idx v2).size = a.size := by simp
      rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
  · rw [getElem?_set!_ne (Ne.symm hi), getElem?_set!_ne (Ne.symm hi), getElem?_set!_ne (Ne.symm hi)]

private theorem readBytes_slice {m : Mem} {base len off sub : Nat} {bs : Bytes}
    (hr : readBytes m base len = bs) (h : off + sub ≤ len) :
    readBytes m (base + off) sub = (bs.drop off).take sub := by
  subst hr
  apply List.ext_getElem
  · simp [readBytes]; omega
  · intro i h1 h2
    simp only [readBytes, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range, Nat.add_assoc]

private theorem readBytes_concat {m : Mem} {ptr n1 n2 : Nat} :
    readBytes m ptr (n1 + n2) = readBytes m ptr n1 ++ readBytes m (ptr + n1) n2 := by
  apply List.ext_getElem
  · simp [readBytes]
  · intro i h1 h2
    by_cases h : i < n1
    · rw [List.getElem_append_left (by simp [readBytes]; omega)]
      simp [readBytes]
    · rw [List.getElem_append_right (by simp [readBytes]; omega)]
      simp only [readBytes, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      have hidx : ptr + i = ptr + n1 + (i - n1) := by omega
      simp only [hidx]

private theorem flatMap_take_succ {α β : Type} (f : α → List β) (l : List α) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).flatMap f = (l.take k).flatMap f ++ f l[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append]
  simp

private theorem memEqOutside2_both_in {m1 m2 : Mem} {lo1 hi1 lo2 hi2 lo hi : Nat}
    (h : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (h1 : lo ≤ lo1) (h2 : hi1 ≤ hi) (h3 : lo ≤ lo2) (h4 : hi2 ≤ hi) :
    MemEqOutside m1 m2 lo hi :=
  ⟨h.size_eq, fun i ho hi1' hi2' =>
    h.eq_out i (ho.elim (fun hlt => Or.inl (by omega)) (fun hge => Or.inr (by omega)))
               (ho.elim (fun hlt => Or.inl (by omega)) (fun hge => Or.inr (by omega)))
               hi1' hi2'⟩

theorem sha256_len (bs : Bytes) : (Spec.sha256 bs).length = 32 := by
  unfold SHA256.sha256
  dsimp only
  have hfold : ∀ (n : Nat) (st : List SHA256.Word), st.length = 8 →
      ((List.range n).foldl (fun s i => SHA256.compress s (SHA256.blockAt (SHA256.pad bs) i)) st).length = 8 := by
    intro n
    induction n with
    | zero => intro st hst; simpa using hst
    | succ n ih =>
      intro st hst
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact compress_len _ _
  have hlen := hfold ((SHA256.pad bs).length / 64) SHA256.H0 (by decide)
  have hmap : ∀ (l : List SHA256.Word), (l.flatMap (fun w => Spec.toByte w.toNat 4)).length = 4 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp [Spec.toByte]; omega
  rw [hmap, hlen]

def sha256CoreInnerTrace (hasPrefix prefixPtr msgPtr msgLen outPtr : Nat) : List WasmLeak :=
  let fullBlocks := msgLen / 64
  let rem := msgLen % 64
  let tailLen := if rem < 56 then 64 else 128
  wasmForTrace 8 (fun k => [.load (ADDR_H256 + 4 * k) 4, .store (ADDR_ST256 + 4 * k) 4]) ++
  (if hasPrefix = 1 then .br true :: sha256CompressTrace prefixPtr else [.br false]) ++
  wasmForTrace fullBlocks (fun k => sha256CompressTrace (msgPtr + 64 * k)) ++
  [.fill ADDR_TAIL256 128] ++
  wasmForTrace rem (fun k =>
    [.load (msgPtr + 64 * fullBlocks + k) 1, .store (ADDR_TAIL256 + k) 1]) ++
  [.store (ADDR_TAIL256 + rem) 1,
   .br (decide (rem < 56)),
   .br (decide (hasPrefix = 1))] ++
  storeBE64Trace (ADDR_TAIL256 + tailLen - 8) ++
  sha256CompressTrace ADDR_TAIL256 ++
  (if rem < 56 then [.br false] else .br true :: sha256CompressTrace (ADDR_TAIL256 + 64)) ++
  wasmForTrace 8 (fun k =>
    .load (ADDR_ST256 + 4 * k) 4 :: storeBE32Trace (outPtr + 4 * k))

private theorem sha256_core_inner_init_locals (hasPrefix prefixPtr msgPtr msgLen outPtr : Nat) :
    ([Val.i32 (BitVec.ofNat 32 hasPrefix),
      Val.i32 (BitVec.ofNat 32 prefixPtr),
      Val.i32 (BitVec.ofNat 32 msgPtr),
      Val.i32 (BitVec.ofNat 32 msgLen),
      Val.i32 (BitVec.ofNat 32 outPtr)] ++ fnSha256CoreInner.locals.map defaultVal).toArray =
    #[.i32 (BitVec.ofNat 32 hasPrefix),
      .i32 (BitVec.ofNat 32 prefixPtr),
      .i32 (BitVec.ofNat 32 msgPtr),
      .i32 (BitVec.ofNat 32 msgLen),
      .i32 (BitVec.ofNat 32 outPtr),
      .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i64 0#64] := rfl

private theorem u64_bitlen_eq (hasPrefix msgLen : Nat) (hml : msgLen < 2 ^ 30)
    (hpre : hasPrefix = 0 ∨ hasPrefix = 1) :
    let v0 : BitVec 64 := (BitVec.ofNat 32 msgLen).zeroExtend 64
    let v1 : BitVec 64 := if hasPrefix = 1 then v0 + BitVec.ofNat 64 64 else v0
    v1 <<< ((BitVec.ofNat 64 3).toNat % 64) =
      BitVec.ofNat 64 (8 * ((if hasPrefix = 1 then 64 else 0) + msgLen)) := by
  intro v0 v1
  have hv0 : v0 = BitVec.ofNat 64 msgLen := by
    apply BitVec.eq_of_toNat_eq
    simp only [v0, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hv1 : v1 = BitVec.ofNat 64 ((if hasPrefix = 1 then 64 else 0) + msgLen) := by
    rcases hpre with rfl | rfl
    · simpa [v1] using hv0
    · simp only [v1, ↓reduceIte, hv0]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  rw [hv1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have h3 : (3 % 2 ^ 64) % 64 = 3 := by decide
  rw [h3, Nat.shiftLeft_eq]
  have hlt : ((if hasPrefix = 1 then 64 else 0) + msgLen) < 2 ^ 64 := by split <;> omega
  rw [Nat.mod_eq_of_lt hlt]
  have hmul : ((if hasPrefix = 1 then 64 else 0) + msgLen) * 2 ^ 3 =
      8 * ((if hasPrefix = 1 then 64 else 0) + msgLen) := by omega
  rw [hmul]

theorem fnSha256CoreInner_verified
    (hasPrefix prefixPtr msgPtr msgLen outPtr : Nat)
    (hHas : hasPrefix = 0 ∨ hasPrefix = 1)
    (hMsgBase : ADDR_TAIL256 + 128 ≤ msgPtr)
    (hMsgBound : msgPtr + msgLen < 2 ^ 32)
    (hMsgSmall : msgLen < 2 ^ 30)
    (hOutBase : ADDR_TAIL256 + 128 ≤ outPtr)
    (hOutBound : outPtr + 32 < 2 ^ 32)
    (mem : Mem) (prefix_ msg : Bytes)
    (hconst : ConstantsOK mem)
    (hPreCond : hasPrefix = 1 →
      ADDR_TAIL256 + 128 ≤ prefixPtr ∧ prefixPtr + 64 < 2 ^ 32 ∧
      prefixPtr + 64 ≤ mem.size ∧ prefix_.length = 64 ∧ readBytes mem prefixPtr 64 = prefix_)
    (hNoPre : hasPrefix = 0 → prefix_ = [])
    (hmlen : msg.length = msgLen)
    (hmbytes : readBytes mem msgPtr msgLen = msg)
    (hmsz : msgPtr + msgLen ≤ mem.size)
    (hosz : outPtr + 32 ≤ mem.size) :
    ∃ mem',
      (∀ stk locs,
        Steps primitivesModule
          { stack := .i32 (BitVec.ofNat 32 outPtr) :: .i32 (BitVec.ofNat 32 msgLen) ::
                     .i32 (BitVec.ofNat 32 msgPtr) :: .i32 (BitVec.ofNat 32 prefixPtr) ::
                     .i32 (BitVec.ofNat 32 hasPrefix) :: stk,
            locals := locs, mem := mem }
          [.call FN_SHA256_CORE_INNER] .normal
          { stack := stk, locals := locs, mem := mem' }
          (sha256CoreInnerTrace hasPrefix prefixPtr msgPtr msgLen outPtr)) ∧
      mem'.size = mem.size ∧
      MemEqOutside2 mem mem' ADDR_ST256 (ADDR_TAIL256 + 128) outPtr (outPtr + 32) ∧
      ConstantsOK mem' ∧
      readBytes mem' outPtr 32 = Spec.sha256 (prefix_ ++ msg) := by
  have hpreLenEq : prefix_.length = if hasPrefix = 1 then 64 else 0 := by
    rcases hHas with rfl | rfl
    · simp [hNoPre rfl]
    · simp [(hPreCond rfl).2.2.2.1]
  have hpre01 : prefix_.length = 0 ∨ prefix_.length = 64 := by
    rw [hpreLenEq]; rcases hHas with rfl | rfl <;> simp
  have htot : 8 * (prefix_.length + msg.length) < 2 ^ 64 := by
    rw [hpreLenEq, hmlen]; rcases hHas with rfl | rfl <;> (simp; omega)
  have hW_le_tail : ADDR_W256 + 256 ≤ ADDR_TAIL256 := by decide
  have hST_le_tail : ADDR_ST256 ≤ ADDR_TAIL256 := by decide
  have hmemTail : ADDR_TAIL256 + 128 ≤ mem.size :=
    Nat.le_trans hOutBase (Nat.le_trans (Nat.le_add_right _ _) hosz)
  let fullBlocks := msgLen / 64
  let rem := msgLen % 64
  let tailLen := if rem < 56 then 64 else 128
  let initLocs : Array Val :=
    #[.i32 (BitVec.ofNat 32 hasPrefix), .i32 (BitVec.ofNat 32 prefixPtr),
      .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen),
      .i32 (BitVec.ofNat 32 outPtr),
      .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i32 0#32, .i64 0#64]
  -- Step 1: Copy H0 into ADDR_ST256
  have hstep1 : ∃ locs1 mem1,
      Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
        (wasmFor 5 [u32 8] [
          u32 ADDR_ST256, .localGet 5, u32 4, .i32Mul, .i32Add,
          u32 ADDR_H256,  .localGet 5, u32 4, .i32Mul, .i32Add, .i32Load 0,
          .i32Store 0])
        .normal { stack := [], locals := locs1, mem := mem1 }
        (wasmForTrace 8 (fun k => [.load (ADDR_H256 + 4 * k) 4, .store (ADDR_ST256 + 4 * k) 4])) ∧
      locs1 = initLocs.set! 5 (.i32 (BitVec.ofNat 32 8)) ∧
      mem1.size = mem.size ∧
      MemEqOutside mem mem1 ADDR_ST256 (ADDR_ST256 + 32) ∧
      StAt mem1 SHA256.H0 := by
    let P1 : Nat → Array Val → Mem → Prop := fun k locs m =>
      locs = initLocs.set! 5 (.i32 (BitVec.ofNat 32 k)) ∧
      m.size = mem.size ∧
      MemEqOutside mem m ADDR_ST256 (ADDR_ST256 + 32) ∧
      (∀ j < k, memLoad32LE m (ADDR_ST256 + 4 * j) = .ok SHA256.H0[j]!)
    obtain ⟨locs1, mem1, hst1, _, _, hP1⟩ := steps_wasmFor_explicit
      (mod := primitivesModule) (idx := 5) (bound := [u32 8])
      (body := [u32 ADDR_ST256, .localGet 5, u32 4, .i32Mul, .i32Add,
                u32 ADDR_H256,  .localGet 5, u32 4, .i32Mul, .i32Add, .i32Load 0, .i32Store 0])
      (n := 8) (nLocals := 12) (stk := []) (locs := initLocs) (mem := mem)
      (by decide) (by decide)
      (fun k => [.load (ADDR_H256 + 4 * k) 4, .store (ADDR_ST256 + 4 * k) 4]) P1
      (fun k hk locs m hP hlsz => step_u32 (steps_nil _ _))
      (fun k hk locs m hP hlsz hli => by
        rcases hP with ⟨rfl, hmsz1, hfr1, hld1⟩
        have hconst1 : ConstantsOK m := ConstantsOK.preserve hconst hfr1 (by simp [ADDR_ST256, SCRATCH_BASE])
        have hH0 : memLoad32LE m (ADDR_H256 + 4 * k) = .ok SHA256.H0[k]! := hconst1.2.1 k hk
        obtain ⟨m', hst, hmsz', hfr', hld'⟩ := memStore32LE_ok (m := m) (addr := ADDR_ST256 + 4 * k)
          (v := SHA256.H0[k]!) (by simp [ADDR_ST256, ADDR_TAIL256] at hmemTail ⊢; omega)
        have hset_idem : (initLocs.set! 5 (.i32 (BitVec.ofNat 32 k))).set! 5 (.i32 (BitVec.ofNat 32 (k + 1))) =
            initLocs.set! 5 (.i32 (BitVec.ofNat 32 (k + 1))) := set!_set!_same _ _ _ _
        refine ⟨initLocs.set! 5 (.i32 (BitVec.ofNat 32 k)), m', ?_, hlsz, hli, hset_idem, by omega,
          memEqOutside_trans hfr1 (memEqOutside_mono (by simp [ADDR_ST256]) (by simp [ADDR_ST256]; omega) hfr'),
          fun j hj => ?_⟩
        · apply steps_addrMul hli
          apply steps_addrMul hli
          apply step_i32Load0 (by simp [ADDR_H256]; omega) hH0
          apply step_i32Store0 (by simp [ADDR_ST256]; omega) hst
          exact steps_nil _ _
        · by_cases hjk : j = k
          · subst hjk; exact hld'
          · rw [memLoad32LE_frame hfr' (by omega)]; exact hld1 j (by omega))
      rfl
      ⟨rfl, rfl, memEqOutside_refl _ _ _, fun j hj => by omega⟩
    rcases hP1 with ⟨hlocs1, hmsz1, hfr1, hld1⟩
    exact ⟨locs1, mem1, hst1, hlocs1, hmsz1, hfr1, ⟨by decide, by simp [ADDR_ST256, ADDR_TAIL256] at hmemTail ⊢; omega, hld1⟩⟩
  rcases hstep1 with ⟨locs1, mem1, hsteps1, hlocs1, hmsz1, hfr1, hst1⟩
  have hconst1 : ConstantsOK mem1 := ConstantsOK.preserve hconst hfr1 (by simp [ADDR_ST256, SCRATCH_BASE])
  -- Step 2: Optional prefix compression + fullBlocks/rem calculation
  let st0 := if prefix_.length = 64 then SHA256.compress SHA256.H0 prefix_ else SHA256.H0
  let locs2 := ((locs1.set! 6 (.i32 (BitVec.ofNat 32 fullBlocks))).set! 7 (.i32 (BitVec.ofNat 32 rem)))
  have hstep2 : ∃ mem2,
      Steps primitivesModule { stack := [], locals := locs1, mem := mem1 }
        [.localGet 0, .ifElse [.localGet 1, .call FN_SHA256_COMPRESS] [],
         .localGet 3, u32 64, .i32DivU, .localSet 6,
         .localGet 3, u32 64, .i32RemU, .localSet 7]
        .normal { stack := [], locals := locs2, mem := mem2 }
        (if hasPrefix = 1 then .br true :: sha256CompressTrace prefixPtr else [.br false]) ∧
      mem2.size = mem.size ∧
      MemEqOutside mem mem2 ADDR_ST256 ADDR_TAIL256 ∧
      StAt mem2 st0 := by
    have hget0 : locs1[0]? = some (.i32 (BitVec.ofNat 32 hasPrefix)) := by
      rw [hlocs1, getElem?_set!_ne (by decide)]; rfl
    have hget1 : locs1[1]? = some (.i32 (BitVec.ofNat 32 prefixPtr)) := by
      rw [hlocs1, getElem?_set!_ne (by decide)]; rfl
    have hget3 : locs1[3]? = some (.i32 (BitVec.ofNat 32 msgLen)) := by
      rw [hlocs1, getElem?_set!_ne (by decide)]; rfl
    have hget3' : (locs1.set! 6 (.i32 (BitVec.ofNat 32 fullBlocks)))[3]? =
        some (.i32 (BitVec.ofNat 32 msgLen)) := by rw [getElem?_set!_ne (by decide)]; exact hget3
    have hdiv_rem : ∀ m,
        Steps primitivesModule { stack := [], locals := locs1, mem := m }
          [.localGet 3, u32 64, .i32DivU, .localSet 6,
           .localGet 3, u32 64, .i32RemU, .localSet 7]
          .normal { stack := [], locals := locs2, mem := m } [] := by
      intro m
      apply step_localGet hget3
      apply step_u32
      apply step_i32DivU (by decide)
      rw [bv32_div (by omega) (by decide)]
      apply step_localSet (by simp [hlocs1, initLocs])
      apply step_localGet hget3'
      apply step_u32
      apply step_i32RemU (by decide)
      rw [bv32_rem (by omega) (by decide) (by decide)]
      apply step_localSet (by simp [hlocs1, initLocs])
      exact steps_nil _ _
    rcases hHas with hH0 | hH1
    · subst hH0
      have hst0_eq : st0 = SHA256.H0 := by simp [st0, hNoPre rfl]
      refine ⟨mem1, ?_, hmsz1, memEqOutside_mono (Nat.le_refl _) (by simp [ADDR_ST256, ADDR_TAIL256]) hfr1,
        hst0_eq ▸ hst1⟩
      simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
      have hpre_if : Steps primitivesModule { stack := [], locals := locs1, mem := mem1 }
          [.localGet 0, .ifElse [.localGet 1, .call FN_SHA256_COMPRESS] []]
          .normal { stack := [], locals := locs1, mem := mem1 } [.br false] := by
        apply step_localGet hget0
        exact steps_if_false_normal (steps_nil _ _)
      have happ := steps_append hpre_if (hdiv_rem mem1)
      simpa only [List.append_nil, List.cons_append, List.nil_append] using happ
    · subst hH1
      obtain ⟨hpb, hpbd, hpsz, hplen, hpbytes⟩ := hPreCond rfl
      have hst0_eq : st0 = SHA256.compress SHA256.H0 prefix_ := by simp [st0, hplen]
      have hpbytes1 : readBytes mem1 prefixPtr 64 = prefix_ := by
        rw [readBytes_frame hfr1 (Or.inr (by simp [ADDR_ST256, ADDR_TAIL256] at hpb ⊢; omega))]; exact hpbytes
      obtain ⟨mem2, hcomp, hst2, hmsz2, hfr2⟩ := fnSha256Compress_verified prefixPtr
        (Nat.le_trans hW_le_tail (Nat.le_trans (Nat.le_add_right _ _) hpb)) hpbd mem1 SHA256.H0 prefix_ hconst1 hst1 hplen hpbytes1 (by omega)
      refine ⟨mem2, ?_, by omega,
        memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (by simp [ADDR_ST256, ADDR_TAIL256]) hfr1) hfr2,
        hst0_eq ▸ hst2⟩
      simp only [↓reduceIte]
      have hpre_if : Steps primitivesModule { stack := [], locals := locs1, mem := mem1 }
          [.localGet 0, .ifElse [.localGet 1, .call FN_SHA256_COMPRESS] []]
          .normal { stack := [], locals := locs1, mem := mem2 } (.br true :: sha256CompressTrace prefixPtr) := by
        apply step_localGet hget0
        apply steps_if_true_normal (by decide)
        apply step_localGet hget1
        exact hcomp [] locs1
      have happ := steps_append hpre_if (hdiv_rem mem2)
      simpa only [List.append_nil, List.cons_append, List.nil_append] using happ
  rcases hstep2 with ⟨mem2, hsteps2, hmsz2, hfr2, hst2⟩
  -- Step 3: Full-block compression loop
  let st1 := (List.range fullBlocks).foldl
    (fun st k => SHA256.compress st ((msg.drop (64 * k)).take 64)) st0
  have hlocs2_sz : locs2.size = 12 := by simp [locs2, hlocs1, initLocs]
  have hstep3 : ∃ locs3 mem3,
      Steps primitivesModule { stack := [], locals := locs2, mem := mem2 }
        (wasmFor 5 [.localGet 6] [
          .localGet 2, .localGet 5, u32 64, .i32Mul, .i32Add, .call FN_SHA256_COMPRESS])
        .normal { stack := [], locals := locs3, mem := mem3 }
        (wasmForTrace fullBlocks (fun k => sha256CompressTrace (msgPtr + 64 * k))) ∧
      locs3 = locs2.set! 5 (.i32 (BitVec.ofNat 32 fullBlocks)) ∧
      mem3.size = mem.size ∧
      MemEqOutside mem mem3 ADDR_ST256 ADDR_TAIL256 ∧
      StAt mem3 st1 := by
    let P3 : Nat → Array Val → Mem → Prop := fun k locs m =>
      locs = locs2.set! 5 (.i32 (BitVec.ofNat 32 k)) ∧
      m.size = mem.size ∧
      MemEqOutside mem m ADDR_ST256 ADDR_TAIL256 ∧
      StAt m ((List.range k).foldl (fun st j => SHA256.compress st ((msg.drop (64 * j)).take 64)) st0)
    obtain ⟨locs3, mem3, hst3, _, _, hP3⟩ := steps_wasmFor_explicit
      (mod := primitivesModule) (idx := 5) (bound := [.localGet 6])
      (body := [.localGet 2, .localGet 5, u32 64, .i32Mul, .i32Add, .call FN_SHA256_COMPRESS])
      (n := fullBlocks) (nLocals := 12) (stk := []) (locs := locs2) (mem := mem2)
      (by omega) (by decide)
      (fun k => sha256CompressTrace (msgPtr + 64 * k)) P3
      (fun k hk locs m hP hlsz => by
        rcases hP with ⟨rfl, _, _, _⟩
        have hg6 : (locs2.set! 5 (.i32 (BitVec.ofNat 32 k)))[6]? = some (.i32 (BitVec.ofNat 32 fullBlocks)) := by
          rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [hlocs1, initLocs])]
        exact step_localGet hg6 (steps_nil _ _))
      (fun k hk locs m hP hlsz hli => by
        rcases hP with ⟨rfl, hmsz3, hfr3, hst3k⟩
        have hconst3 : ConstantsOK m := ConstantsOK.preserve hconst hfr3 (by simp [ADDR_ST256, SCRATCH_BASE])
        have hblk_le : 64 * k + 64 ≤ msgLen := by
          have := Nat.mul_div_le msgLen 64; omega
        have hblk_base : ADDR_TAIL256 ≤ msgPtr + 64 * k := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hMsgBase (Nat.le_add_right _ _))
        have hblk_read : readBytes m (msgPtr + 64 * k) 64 = (msg.drop (64 * k)).take 64 := by
          rw [readBytes_frame hfr3 (Or.inr hblk_base)]
          exact readBytes_slice hmbytes hblk_le
        have hblk_len : ((msg.drop (64 * k)).take 64).length = 64 := by
          rw [List.length_take, List.length_drop, hmlen]; omega
        obtain ⟨m', hcomp, hst3', hmsz3', hfr3'⟩ := fnSha256Compress_verified (msgPtr + 64 * k)
          (Nat.le_trans hW_le_tail hblk_base) (by omega) m _ ((msg.drop (64 * k)).take 64)
          hconst3 hst3k hblk_len hblk_read (by omega)
        have hg2 : (locs2.set! 5 (.i32 (BitVec.ofNat 32 k)))[2]? = some (.i32 (BitVec.ofNat 32 msgPtr)) := by
          rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
              hlocs1, getElem?_set!_ne (by decide)]; rfl
        have hset_idem : (locs2.set! 5 (.i32 (BitVec.ofNat 32 k))).set! 5 (.i32 (BitVec.ofNat 32 (k + 1))) =
            locs2.set! 5 (.i32 (BitVec.ofNat 32 (k + 1))) := set!_set!_same _ _ _ _
        refine ⟨locs2.set! 5 (.i32 (BitVec.ofNat 32 k)), m', ?_, hlsz, hli, hset_idem, by omega,
          memEqOutside_trans hfr3 hfr3', ?_⟩
        · apply steps_addrMulLoc hg2 hli
          exact hcomp [] _
        · rw [List.range_succ, List.foldl_append]; simpa using hst3')
      hlocs2_sz
      ⟨rfl, hmsz2, hfr2, by simpa using hst2⟩
    rcases hP3 with ⟨hl3, hmsz3, hfr3, hst3'⟩
    exact ⟨locs3, mem3, hst3, hl3, hmsz3, hfr3, hst3'⟩
  rcases hstep3 with ⟨locs3, mem3, hsteps3, hlocs3, hmsz3, hfr3, hst3⟩
  have hlocs3_sz : locs3.size = 12 := by simp [hlocs3, hlocs2_sz]
  -- Step 4: Zero ADDR_TAIL256 (256 bytes) and copy remaining rem bytes of msg
  have hstep4 : ∃ locs4 mem4,
      Steps primitivesModule { stack := [], locals := locs3, mem := mem3 }
        ([u32 ADDR_TAIL256, u32 0, u32 128, .memoryFill] ++
         wasmFor 5 [.localGet 7] [
           u32 ADDR_TAIL256, .localGet 5, .i32Add,
           .localGet 2, .localGet 6, u32 64, .i32Mul, .i32Add, .localGet 5, .i32Add, .i32Load8U 0,
           .i32Store8 0])
        .normal { stack := [], locals := locs4, mem := mem4 }
        ([.fill ADDR_TAIL256 128] ++ wasmForTrace rem (fun k =>
          [.load (msgPtr + 64 * fullBlocks + k) 1, .store (ADDR_TAIL256 + k) 1])) ∧
      locs4 = locs3.set! 5 (.i32 (BitVec.ofNat 32 rem)) ∧
      mem4.size = mem.size ∧
      MemEqOutside mem3 mem4 ADDR_TAIL256 (ADDR_TAIL256 + 128) ∧
      (∀ j < rem, memLoad8 mem4 (ADDR_TAIL256 + j) = .ok (msg.drop (64 * fullBlocks))[j]!) ∧
      (∀ j, rem ≤ j → j < 128 → memLoad8 mem4 (ADDR_TAIL256 + j) = .ok 0#8) := by
    obtain ⟨mem4a, hfill, hmsz4a, hfr4a, hzero4a⟩ := memFill_ok (m := mem3) (dst := ADDR_TAIL256)
      (b := 0#8) (len := 128) (by rw [hmsz3]; exact hmemTail)
    have hstep4a : Steps primitivesModule { stack := [], locals := locs3, mem := mem3 }
        [u32 ADDR_TAIL256, u32 0, u32 128, .memoryFill]
        .normal { stack := [], locals := locs3, mem := mem4a } [.fill ADDR_TAIL256 128] := by
      apply step_u32; apply step_u32; apply step_u32
      apply step_memFillNat (by simp [ADDR_TAIL256]) (by decide) hfill
      exact steps_nil _ _
    let P4 : Nat → Array Val → Mem → Prop := fun k locs m =>
      locs = locs3.set! 5 (.i32 (BitVec.ofNat 32 k)) ∧
      m.size = mem.size ∧
      MemEqOutside mem3 m ADDR_TAIL256 (ADDR_TAIL256 + 128) ∧
      (∀ j < k, memLoad8 m (ADDR_TAIL256 + j) = .ok (msg.drop (64 * fullBlocks))[j]!) ∧
      (∀ j, k ≤ j → j < 128 → memLoad8 m (ADDR_TAIL256 + j) = .ok 0#8)
    have hrem_lt : rem < 64 := Nat.mod_lt msgLen (by decide)
    obtain ⟨locs4, mem4, hstep4b, _, _, hP4⟩ := steps_wasmFor_explicit
      (mod := primitivesModule) (idx := 5) (bound := [.localGet 7])
      (body := [u32 ADDR_TAIL256, .localGet 5, .i32Add,
                .localGet 2, .localGet 6, u32 64, .i32Mul, .i32Add, .localGet 5, .i32Add, .i32Load8U 0,
                .i32Store8 0])
      (n := rem) (nLocals := 12) (stk := []) (locs := locs3) (mem := mem4a)
      (by omega) (by decide)
      (fun k => [.load (msgPtr + 64 * fullBlocks + k) 1, .store (ADDR_TAIL256 + k) 1]) P4
      (fun k hk locs m hP hlsz => by
        rcases hP with ⟨rfl, _, _, _, _⟩
        have hg7 : (locs3.set! 5 (.i32 (BitVec.ofNat 32 k)))[7]? = some (.i32 (BitVec.ofNat 32 rem)) := by
          rw [getElem?_set!_ne (by decide), hlocs3, getElem?_set!_ne (by decide)]
          exact getElem?_set!_eq (by simp [hlocs1, initLocs])
        exact step_localGet hg7 (steps_nil _ _))
      (fun k hk locs m hP hlsz hli => by
        rcases hP with ⟨rfl, hmsz4, hfr4, hcp, hzr⟩
        have hg2 : (locs3.set! 5 (.i32 (BitVec.ofNat 32 k)))[2]? = some (.i32 (BitVec.ofNat 32 msgPtr)) := by
          rw [getElem?_set!_ne (by decide), hlocs3, getElem?_set!_ne (by decide),
              getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
              hlocs1, getElem?_set!_ne (by decide)]; rfl
        have hg6 : (locs3.set! 5 (.i32 (BitVec.ofNat 32 k)))[6]? = some (.i32 (BitVec.ofNat 32 fullBlocks)) := by
          rw [getElem?_set!_ne (by decide), hlocs3, getElem?_set!_ne (by decide),
              getElem?_set!_ne (by decide), getElem?_set!_eq (by simp [hlocs1, initLocs])]
        have hidx_lt : 64 * fullBlocks + k < msg.length := by
          have := Nat.div_add_mod msgLen 64; omega
        have hread_m : readBytes m msgPtr msgLen = msg := by
          rw [readBytes_frame hfr4 (Or.inr hMsgBase),
              readBytes_frame hfr3 (Or.inr (Nat.le_trans (Nat.le_add_right _ _) hMsgBase))]; exact hmbytes
        have hld_b : memLoad8 m (msgPtr + 64 * fullBlocks + k) = .ok (msg.drop (64 * fullBlocks))[k]! := by
          have h1 := memLoad8_of_readBytes (m := m) (src := msgPtr) (bs := msg)
            (by omega) (by simpa [hmlen] using hread_m) hidx_lt
          have hdrop : (msg.drop (64 * fullBlocks))[k]! = msg[64 * fullBlocks + k]'hidx_lt := by
            have hk_drop : k < (msg.drop (64 * fullBlocks)).length := by rw [List.length_drop]; omega
            rw [getElem!_pos (msg.drop (64 * fullBlocks)) k hk_drop, List.getElem_drop]
          rw [hdrop, show msgPtr + 64 * fullBlocks + k = msgPtr + (64 * fullBlocks + k) by omega]
          exact h1
        obtain ⟨m', hst, hmsz', hfr', hld'⟩ := memStore8_ok (m := m) (addr := ADDR_TAIL256 + k)
          (b := (msg.drop (64 * fullBlocks))[k]!) (by omega)
        have hset_idem : (locs3.set! 5 (.i32 (BitVec.ofNat 32 k))).set! 5 (.i32 (BitVec.ofNat 32 (k + 1))) =
            locs3.set! 5 (.i32 (BitVec.ofNat 32 (k + 1))) := set!_set!_same _ _ _ _
        refine ⟨locs3.set! 5 (.i32 (BitVec.ofNat 32 k)), m', ?_, hlsz, hli, hset_idem, by omega,
          memEqOutside_trans hfr4 (memEqOutside_mono (Nat.le_add_right _ _) (by omega) hfr'),
          fun j hj => ?_, fun j hj1 hj2 => ?_⟩
        · apply steps_addrAddConst hli
          apply steps_addrMulLoc hg2 hg6
          apply step_localGet hli
          apply step_i32Add
          rw [bv32_add]
          apply step_i32Load8U0 (by omega) hld_b
          have htrunc : ((msg.drop (64 * fullBlocks))[k]!.zeroExtend 32).truncate 8 =
              (msg.drop (64 * fullBlocks))[k]! := by
            apply BitVec.eq_of_toNat_eq; simp
          apply step_i32Store80 (by simp [ADDR_TAIL256]; omega) (by rw [htrunc]; exact hst)
          exact steps_nil _ _
        · by_cases hjk : j = k
          · subst hjk; exact hld'
          · rw [memLoad8_frame hfr' (by omega)]; exact hcp j (by omega)
        · rw [memLoad8_frame hfr' (Or.inr (by omega))]; exact hzr j (by omega) hj2)
      hlocs3_sz
      ⟨rfl, by omega, hfr4a, fun j hj => by omega, fun j _ hj => hzero4a (ADDR_TAIL256 + j) (Nat.le_add_right _ _) (Nat.add_lt_add_left hj _)⟩
    rcases hP4 with ⟨hl4, hmsz4, hfr4, hcp4, hzr4⟩
    exact ⟨locs4, mem4, steps_append hstep4a hstep4b, hl4, hmsz4, hfr4, hcp4, hzr4⟩
  rcases hstep4 with ⟨locs4, mem4, hsteps4, hlocs4, hmsz4, hfr4, hcp4, hzr4⟩
  have hlocs4_sz : locs4.size = 12 := by simp [hlocs4, hlocs3_sz]
  -- Step 5: Write 0x80, compute tailLen & bitLen, write 64-bit big-endian bitLen
  let bitVal : BitVec 64 := BitVec.ofNat 64 (8 * ((if hasPrefix = 1 then 64 else 0) + msgLen))
  let ptr5 := ADDR_TAIL256 + tailLen - 8
  let locs5 := (((locs4.set! 8 (.i32 (BitVec.ofNat 32 tailLen))).set! 11 (.i64 bitVal)).set! 9
    (.i32 (BitVec.ofNat 32 ptr5)))
  have hrem_lt : rem < 64 := Nat.mod_lt msgLen (by decide)
  let tail : Bytes := msg.drop (64 * fullBlocks) ++ [0x80#8] ++
    List.replicate (tailLen - rem - 9) 0#8 ++ Spec.toByte (8 * (prefix_.length + msg.length)) 8
  have hstep5 : ∃ mem5,
      Steps primitivesModule { stack := [], locals := locs4, mem := mem4 }
        ([u32 ADDR_TAIL256, .localGet 7, .i32Add, u32 0x80, .i32Store8 0,
          .localGet 7, u32 56, .i32LtU,
          .ifElse [u32 64, .localSet 8] [u32 128, .localSet 8],
          .localGet 3, .i64ExtendI32U, .localSet 11,
          .localGet 0, .ifElse [.localGet 11, u64 64, .i64Add, .localSet 11] [],
          .localGet 11, u64 3, .i64Shl, .localSet 11,
          u32 ADDR_TAIL256, .localGet 8, .i32Add, u32 8, .i32Sub, .localSet 9] ++
         storeBE64 9 11)
        .normal { stack := [], locals := locs5, mem := mem5 }
        ([.store (ADDR_TAIL256 + rem) 1,
          .br (decide (rem < 56)),
          .br (decide (hasPrefix = 1))] ++
         storeBE64Trace (ADDR_TAIL256 + tailLen - 8)) ∧
      mem5.size = mem.size ∧
      MemEqOutside mem4 mem5 ADDR_TAIL256 (ADDR_TAIL256 + 128) ∧
      readBytes mem5 ADDR_TAIL256 tailLen = tail := by
    have hg0_4 : locs4[0]? = some (.i32 (BitVec.ofNat 32 hasPrefix)) := by
      rw [hlocs4, getElem?_set!_ne (by decide), hlocs3, getElem?_set!_ne (by decide),
          getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
          hlocs1, getElem?_set!_ne (by decide)]; rfl
    have hg3_4 : locs4[3]? = some (.i32 (BitVec.ofNat 32 msgLen)) := by
      rw [hlocs4, getElem?_set!_ne (by decide), hlocs3, getElem?_set!_ne (by decide),
          getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
          hlocs1, getElem?_set!_ne (by decide)]; rfl
    have hg7_4 : locs4[7]? = some (.i32 (BitVec.ofNat 32 rem)) := by
      rw [hlocs4, getElem?_set!_ne (by decide), hlocs3, getElem?_set!_ne (by decide)]
      exact getElem?_set!_eq (by simp [hlocs1, initLocs])
    -- 5a: store 0x80 at ADDR_TAIL256 + rem
    obtain ⟨mem5a, hst80, hmsz5a, hfr5a, hld80⟩ := memStore8_ok (m := mem4)
      (addr := ADDR_TAIL256 + rem) (b := 0x80#8) (by omega)
    have h5a : Steps primitivesModule { stack := [], locals := locs4, mem := mem4 }
        [u32 ADDR_TAIL256, .localGet 7, .i32Add, u32 0x80, .i32Store8 0]
        .normal { stack := [], locals := locs4, mem := mem5a } [.store (ADDR_TAIL256 + rem) 1] := by
      apply steps_addrAddConst hg7_4
      apply step_u32
      apply step_i32Store80 (by simp [ADDR_TAIL256]; omega) hst80
      exact steps_nil _ _
    -- 5b: tailLen branch
    let locs5b := locs4.set! 8 (.i32 (BitVec.ofNat 32 tailLen))
    have h5b : Steps primitivesModule { stack := [], locals := locs4, mem := mem5a }
        [.localGet 7, u32 56, .i32LtU,
         .ifElse [u32 64, .localSet 8] [u32 128, .localSet 8]]
        .normal { stack := [], locals := locs5b, mem := mem5a } [.br (decide (rem < 56))] := by
      apply step_localGet hg7_4
      apply step_u32
      apply step_i32LtU
      rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)]
      by_cases hlt : rem < 56
      · simp only [hlt, ↓reduceIte, decide_true]
        apply steps_if_true_normal (by decide)
        apply step_u32
        apply step_localSet (by omega)
        simp only [locs5b, tailLen, hlt, ↓reduceIte]
        exact steps_nil _ _
      · simp only [hlt, ↓reduceIte, decide_false]
        apply steps_if_false_normal
        apply step_u32
        apply step_localSet (by omega)
        simp only [locs5b, tailLen, hlt, ↓reduceIte]
        exact steps_nil _ _
    -- 5c: bitLen and ptr calculation
    have hg0_5b : locs5b[0]? = some (.i32 (BitVec.ofNat 32 hasPrefix)) := by
      rw [getElem?_set!_ne (by decide)]; exact hg0_4
    have hg3_5b : locs5b[3]? = some (.i32 (BitVec.ofNat 32 msgLen)) := by
      rw [getElem?_set!_ne (by decide)]; exact hg3_4
    have h5c : Steps primitivesModule { stack := [], locals := locs5b, mem := mem5a }
        [.localGet 3, .i64ExtendI32U, .localSet 11,
         .localGet 0, .ifElse [.localGet 11, u64 64, .i64Add, .localSet 11] [],
         .localGet 11, u64 3, .i64Shl, .localSet 11,
         u32 ADDR_TAIL256, .localGet 8, .i32Add, u32 8, .i32Sub, .localSet 9]
        .normal { stack := [], locals := locs5, mem := mem5a } [.br (decide (hasPrefix = 1))] := by
      let v0 : BitVec 64 := (BitVec.ofNat 32 msgLen).zeroExtend 64
      let locs5c1 := locs5b.set! 11 (.i64 v0)
      have h5c1 : Steps primitivesModule { stack := [], locals := locs5b, mem := mem5a }
          [.localGet 3, .i64ExtendI32U, .localSet 11]
          .normal { stack := [], locals := locs5c1, mem := mem5a } [] := by
        apply step_localGet hg3_5b
        apply step_i64ExtendI32U
        apply step_localSet (by simp [locs5b, hlocs4_sz])
        exact steps_nil _ _
      let v1 : BitVec 64 := if hasPrefix = 1 then v0 + BitVec.ofNat 64 64 else v0
      let locs5c2 := locs5b.set! 11 (.i64 v1)
      have h5c2 : Steps primitivesModule { stack := [], locals := locs5c1, mem := mem5a }
          [.localGet 0, .ifElse [.localGet 11, u64 64, .i64Add, .localSet 11] []]
          .normal { stack := [], locals := locs5c2, mem := mem5a } [.br (decide (hasPrefix = 1))] := by
        have hg0' : locs5c1[0]? = some (.i32 (BitVec.ofNat 32 hasPrefix)) := by
          rw [getElem?_set!_ne (by decide)]; exact hg0_5b
        apply step_localGet hg0'
        rcases hHas with hH0 | hH1
        · subst hH0
          simp only [show (0 : Nat) ≠ 1 by decide, decide_false, ↓reduceIte, locs5c2, v1]
          exact steps_if_false_normal (steps_nil _ _)
        · subst hH1
          simp only [decide_true, ↓reduceIte, locs5c2, v1]
          apply steps_if_true_normal (by decide)
          have hg11 : locs5c1[11]? = some (.i64 v0) := getElem?_set!_eq (by simp [locs5b, hlocs4_sz])
          apply step_localGet hg11
          apply step_u64
          apply step_i64Add
          apply step_localSet (by simp [locs5c1, locs5b, hlocs4_sz])
          have hset11 : locs5c1.set! 11 (.i64 (v0 + BitVec.ofNat 64 64)) =
              locs5b.set! 11 (.i64 (v0 + BitVec.ofNat 64 64)) := set!_set!_same _ _ _ _
          rw [hset11]
          exact steps_nil _ _
      have h5c3 : Steps primitivesModule { stack := [], locals := locs5c2, mem := mem5a }
          [.localGet 11, u64 3, .i64Shl, .localSet 11,
           u32 ADDR_TAIL256, .localGet 8, .i32Add, u32 8, .i32Sub, .localSet 9]
          .normal { stack := [], locals := locs5, mem := mem5a } [] := by
        have hg11 : locs5c2[11]? = some (.i64 v1) := getElem?_set!_eq (by simp [locs5b, hlocs4_sz])
        have hshl : v1 <<< ((BitVec.ofNat 64 3).toNat % 64) = bitVal := u64_bitlen_eq hasPrefix msgLen hMsgSmall hHas
        have hset11' : locs5c2.set! 11 (.i64 bitVal) = locs5b.set! 11 (.i64 bitVal) := set!_set!_same _ _ _ _
        have hg8 : (locs5b.set! 11 (.i64 bitVal))[8]? = some (.i32 (BitVec.ofNat 32 tailLen)) := by
          rw [getElem?_set!_ne (by decide)]
          exact getElem?_set!_eq (by omega)
        apply step_localGet hg11
        apply step_u64
        apply step_i64Shl
        rw [hshl]
        apply step_localSet (by simp [locs5c2, locs5b, hlocs4_sz])
        rw [hset11']
        apply steps_addrAddConst hg8
        apply step_u32
        apply step_i32Sub
        rw [bv32_sub (by simp [ADDR_TAIL256, tailLen]; split <;> omega) (by simp [ADDR_TAIL256, tailLen]; split <;> omega)]
        apply step_localSet (by simp [locs5b, hlocs4_sz])
        exact steps_nil _ _
      have h12 := steps_append h5c1 h5c2
      have h123 := steps_append h12 h5c3
      simpa only [List.append_nil, List.nil_append, List.cons_append] using h123
    -- 5d: storeBE64 9 11
    have hg9_5 : locs5[9]? = some (.i32 (BitVec.ofNat 32 ptr5)) :=
      getElem?_set!_eq (by simp [hlocs4_sz])
    have hg11_5 : locs5[11]? = some (.i64 bitVal) := by
      rw [getElem?_set!_ne (by decide)]
      exact getElem?_set!_eq (by simp [hlocs4_sz])
    have htl_ge : rem + 9 ≤ tailLen := by simp only [tailLen]; split <;> omega
    have htl_le : tailLen ≤ 128 := by simp only [tailLen]; split <;> omega
    have hptr5_ge : ADDR_TAIL256 ≤ ptr5 := by
      simp only [ptr5]; exact Nat.le_sub_of_add_le (Nat.add_le_add_left (by omega) ADDR_TAIL256)
    have hptr5_end : ptr5 + 8 ≤ ADDR_TAIL256 + 128 := by
      simp only [ptr5]; omega
    obtain ⟨mem5, h5d, hmsz5, hfr5d, hrb5d⟩ := steps_storeBE64 (mod := primitivesModule)
      (ptrLoc := 9) (valLoc := 11) (ptr := ptr5) (stk := []) (locs := locs5) (mem := mem5a) (w := bitVal)
      (by simp only [ptr5, ADDR_TAIL256]; omega)
      (by rw [hmsz5a, hmsz4]; exact Nat.le_trans hptr5_end hmemTail)
      hg9_5 hg11_5
    have hfr5 : MemEqOutside mem4 mem5 ADDR_TAIL256 (ADDR_TAIL256 + 128) :=
      memEqOutside_trans (memEqOutside_mono (Nat.le_add_right _ _) (by omega) hfr5a)
        (memEqOutside_mono hptr5_ge hptr5_end hfr5d)
    have hrb_tail : readBytes mem5 ADDR_TAIL256 tailLen = tail := by
      have hbit_toNat : bitVal.toNat = 8 * (prefix_.length + msg.length) := by
        simp only [bitVal, BitVec.toNat_ofNat, hpreLenEq, hmlen]
        rw [Nat.mod_eq_of_lt (by rcases hHas with rfl | rfl <;> (simp; omega))]
      have htail_len : tail.length = tailLen := by
        simp only [tail, List.length_append, List.length_drop, List.length_cons, List.length_nil,
          List.length_replicate, Spec.toByte, List.length_map, List.length_range, hmlen, fullBlocks, rem, tailLen]
        split <;> omega
      rw [← htail_len]
      apply readBytes_eq_of_memLoad8
      intro j hj
      rw [htail_len] at hj
      have hdrop_len : (msg.drop (64 * fullBlocks)).length = rem := by
        rw [List.length_drop, hmlen]; omega
      by_cases h1 : j < rem
      · have hload : memLoad8 mem5 (ADDR_TAIL256 + j) = .ok (msg.drop (64 * fullBlocks))[j]! := by
          rw [memLoad8_frame hfr5d (Or.inl (by simp [ptr5, tailLen]; split <;> omega)),
              memLoad8_frame hfr5a (Or.inl (by omega))]
          exact hcp4 j h1
        rw [hload]
        have heq : tail[j]'(by omega) = (msg.drop (64 * fullBlocks))[j]! := by
          simp only [tail, List.append_assoc]
          rw [List.getElem_append_left (by omega)]
          exact (getElem!_pos _ _ (by omega)).symm
        rw [heq]
      · by_cases h2 : j = rem
        · subst h2
          have hload : memLoad8 mem5 (ADDR_TAIL256 + rem) = .ok 0x80#8 := by
            rw [memLoad8_frame hfr5d (Or.inl (by simp [ptr5, tailLen]; split <;> omega))]
            exact hld80
          rw [hload]
          have heq : tail[rem]'(by omega) = 0x80#8 := by
            simp only [tail, List.append_assoc]
            rw [List.getElem_append_right (by omega)]
            simp [hdrop_len]
          rw [heq]
        · by_cases h3 : j < tailLen - 8
          · have hload : memLoad8 mem5 (ADDR_TAIL256 + j) = .ok 0#8 := by
              rw [memLoad8_frame hfr5d (Or.inl (by simp only [ptr5]; omega)),
                  memLoad8_frame hfr5a (Or.inr (by omega))]
              exact hzr4 j (by omega) (by omega)
            rw [hload]
            have heq : tail[j]'(by omega) = 0#8 := by
              simp only [tail, List.append_assoc]
              rw [List.getElem_append_right (by omega)]
              simp only [List.cons_append, List.nil_append]
              obtain ⟨d, hd⟩ : ∃ d, j - (msg.drop (64 * fullBlocks)).length = d + 1 :=
                ⟨j - (msg.drop (64 * fullBlocks)).length - 1, by omega⟩
              simp only [hd, List.getElem_cons_succ]
              have hd_lt : d < tailLen - rem - 9 := by omega
              rw [List.getElem_append_left (by rw [List.length_replicate]; exact hd_lt)]
              simp
            rw [heq]
          · have hbe : memLoad8 mem5 (ptr5 + (j - (tailLen - 8))) =
                .ok ((Spec.toByte bitVal.toNat 8)[j - (tailLen - 8)]'(by simp [Spec.toByte]; omega)) :=
              memLoad8_of_readBytes (by simp only [Spec.toByte, List.length_map, List.length_range]; omega)
                (by simpa [Spec.toByte] using hrb5d) (by simp only [Spec.toByte, List.length_map, List.length_range]; omega)
            rw [show ADDR_TAIL256 + j = ptr5 + (j - (tailLen - 8)) by simp only [ptr5]; omega, hbe]
            congr 1
            have hpref_len : (msg.drop (64 * fullBlocks) ++ [0x80#8] ++ List.replicate (tailLen - rem - 9) 0#8).length = tailLen - 8 := by
              simp only [List.length_append, hdrop_len, List.length_cons, List.length_nil, List.length_replicate]
              omega
            have heq : tail[j]'(by omega) =
                (Spec.toByte (8 * (prefix_.length + msg.length)) 8)[j - (tailLen - 8)]'(by simp [Spec.toByte]; omega) := by
              simp only [tail]
              rw [List.getElem_append_right (by omega)]
              congr 1
              omega
            rw [heq, hbit_toNat]
    refine ⟨mem5, ?_, by omega, hfr5, hrb_tail⟩
    have h5ab := steps_append h5a h5b
    have h5abc := steps_append h5ab h5c
    have h5abcd := steps_append h5abc h5d
    simpa only [storeBE64Trace, ptr5, List.append_assoc, List.cons_append, List.nil_append] using h5abcd
  rcases hstep5 with ⟨mem5, hsteps5, hmsz5, hfr5, hrb_tail⟩
  -- Step 6: Compress 1 or 2 tail blocks
  have hfr_to5 : MemEqOutside mem mem5 ADDR_ST256 (ADDR_TAIL256 + 128) :=
    memEqOutside_trans (memEqOutside_mono (Nat.le_refl _) (Nat.le_add_right _ _) hfr3)
      (memEqOutside_trans (memEqOutside_mono hST_le_tail (Nat.le_refl _) hfr4)
        (memEqOutside_mono hST_le_tail (Nat.le_refl _) hfr5))
  have hconst5 : ConstantsOK mem5 := ConstantsOK.preserve hconst hfr_to5 (by simp [ADDR_ST256, SCRATCH_BASE])
  have hst5 : StAt mem5 st1 := stAt_frame hst3 (memEqOutside_trans hfr4 hfr5) (Or.inl (by simp [ADDR_ST256, ADDR_TAIL256]))
  let st2 := SHA256.compress st1 (tail.take 64)
  let st3 := if rem < 56 then st2 else SHA256.compress st2 ((tail.drop 64).take 64)
  have htail_len : tail.length = tailLen := by
    simp only [tail, List.length_append, List.length_drop, List.length_cons, List.length_nil,
      List.length_replicate, Spec.toByte, List.length_map, List.length_range, hmlen, fullBlocks, rem, tailLen]
    split <;> omega
  have hstep6 : ∃ mem6,
      Steps primitivesModule { stack := [], locals := locs5, mem := mem5 }
        [u32 ADDR_TAIL256, .call FN_SHA256_COMPRESS,
         .localGet 8, u32 128, .i32Eq, .ifElse [u32 (ADDR_TAIL256 + 64), .call FN_SHA256_COMPRESS] []]
        .normal { stack := [], locals := locs5, mem := mem6 }
        (sha256CompressTrace ADDR_TAIL256 ++
         (if rem < 56 then [.br false] else .br true :: sha256CompressTrace (ADDR_TAIL256 + 64))) ∧
      mem6.size = mem.size ∧
      MemEqOutside mem5 mem6 ADDR_ST256 ADDR_TAIL256 ∧
      StAt mem6 st3 := by
    have hblk1_read : readBytes mem5 ADDR_TAIL256 64 = tail.take 64 := by
      have h := readBytes_slice (off := 0) (sub := 64) hrb_tail (by simp [tailLen]; split <;> omega)
      simpa using h
    have hblk1_len : (tail.take 64).length = 64 := by
      rw [List.length_take, htail_len]; simp [tailLen]; split <;> omega
    obtain ⟨mem6a, hcomp1, hst6a, hmsz6a, hfr6a⟩ := fnSha256Compress_verified ADDR_TAIL256
      (Nat.le_refl _) (by simp [ADDR_TAIL256]) mem5 st1 (tail.take 64)
      hconst5 hst5 hblk1_len hblk1_read (by rw [hmsz5]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 64 ≤ 128) ADDR_TAIL256) hmemTail)
    have h6a : Steps primitivesModule { stack := [], locals := locs5, mem := mem5 }
        [u32 ADDR_TAIL256, .call FN_SHA256_COMPRESS]
        .normal { stack := [], locals := locs5, mem := mem6a }
        (sha256CompressTrace ADDR_TAIL256) := by
      apply step_u32; exact hcomp1 [] locs5
    have hg8_5 : locs5[8]? = some (.i32 (BitVec.ofNat 32 tailLen)) := by
      rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]
      exact getElem?_set!_eq (by omega)
    by_cases hlt : rem < 56
    · have h6b : Steps primitivesModule { stack := [], locals := locs5, mem := mem6a }
          [.localGet 8, u32 128, .i32Eq, .ifElse [u32 (ADDR_TAIL256 + 64), .call FN_SHA256_COMPRESS] []]
          .normal { stack := [], locals := locs5, mem := mem6a } [.br false] := by
        apply step_localGet hg8_5
        apply step_u32
        apply step_i32Eq
        simp only [tailLen, hlt, ↓reduceIte, show (BitVec.ofNat 32 64 == BitVec.ofNat 32 128) = false by decide]
        exact steps_if_false_normal (steps_nil _ _)
      refine ⟨mem6a, ?_, by omega, hfr6a, by simpa [st3, hlt] using hst6a⟩
      simpa only [hlt, ↓reduceIte, List.cons_append, List.nil_append] using steps_append h6a h6b
    · have hconst6a : ConstantsOK mem6a := ConstantsOK.preserve hconst5 hfr6a (by simp [ADDR_ST256, SCRATCH_BASE])
      have htail256 : tailLen = 128 := by simp [tailLen, hlt]
      have hblk2_read : readBytes mem6a (ADDR_TAIL256 + 64) 64 = (tail.drop 64).take 64 := by
        rw [readBytes_frame hfr6a (Or.inr (Nat.le_add_right _ _))]
        exact readBytes_slice (off := 64) (sub := 64) hrb_tail (by omega)
      have hblk2_len : ((tail.drop 64).take 64).length = 64 := by
        rw [List.length_take, List.length_drop, htail_len, htail256]; decide
      obtain ⟨mem6b, hcomp2, hst6b, hmsz6b, hfr6b⟩ := fnSha256Compress_verified (ADDR_TAIL256 + 64)
        (Nat.le_trans hW_le_tail (Nat.le_add_right _ _)) (by simp [ADDR_TAIL256]) mem6a st2 ((tail.drop 64).take 64)
        hconst6a hst6a hblk2_len hblk2_read (by rw [hmsz6a, hmsz5, Nat.add_assoc]; exact hmemTail)
      have h6b : Steps primitivesModule { stack := [], locals := locs5, mem := mem6a }
          [.localGet 8, u32 128, .i32Eq, .ifElse [u32 (ADDR_TAIL256 + 64), .call FN_SHA256_COMPRESS] []]
          .normal { stack := [], locals := locs5, mem := mem6b }
          (.br true :: sha256CompressTrace (ADDR_TAIL256 + 64)) := by
        apply step_localGet hg8_5
        apply step_u32
        apply step_i32Eq
        simp only [htail256, beq_self_eq_true, ↓reduceIte]
        apply steps_if_true_normal (by decide)
        apply step_u32
        exact hcomp2 [] locs5
      refine ⟨mem6b, ?_, by omega, memEqOutside_trans hfr6a hfr6b, by simpa [st3, hlt] using hst6b⟩
      simpa only [hlt, ↓reduceIte, List.cons_append, List.nil_append] using steps_append h6a h6b
  rcases hstep6 with ⟨mem6, hsteps6, hmsz6, hfr6, hst6⟩
  -- Step 7: Serialize 8 64-bit state words to outPtr
  have hlocs5_sz : locs5.size = 12 := by simp [locs5, hlocs4_sz]
  have hst3_len : st3.length = 8 := hst6.1
  have hstep7 : ∃ locs7 mem7,
      Steps primitivesModule { stack := [], locals := locs5, mem := mem6 }
        (wasmFor 5 [u32 8] (
          [.localGet 4, .localGet 5, u32 4, .i32Mul, .i32Add, .localSet 9,
           u32 ADDR_ST256, .localGet 5, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet 10] ++
          storeBE32 9 10))
        .normal { stack := [], locals := locs7, mem := mem7 }
        (wasmForTrace 8 (fun k => .load (ADDR_ST256 + 4 * k) 4 :: storeBE32Trace (outPtr + 4 * k))) ∧
      mem7.size = mem.size ∧
      MemEqOutside mem6 mem7 outPtr (outPtr + 32) ∧
      readBytes mem7 outPtr 32 = st3.flatMap (fun w => Spec.toByte w.toNat 4) := by
    let P7 : Nat → Array Val → Mem → Prop := fun k locs m =>
      locs.size = 12 ∧
      locs[4]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
      m.size = mem.size ∧
      MemEqOutside mem6 m outPtr (outPtr + 32) ∧
      readBytes m outPtr (4 * k) = (st3.take k).flatMap (fun w => Spec.toByte w.toNat 4)
    have hg4_5 : locs5[4]? = some (.i32 (BitVec.ofNat 32 outPtr)) := by
      rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
          hlocs4, getElem?_set!_ne (by decide), hlocs3, getElem?_set!_ne (by decide),
          getElem?_set!_ne (by decide), getElem?_set!_ne (by decide),
          hlocs1, getElem?_set!_ne (by decide)]; rfl
    obtain ⟨locs7, mem7, hst7, _, _, hP7⟩ := steps_wasmFor_explicit
      (mod := primitivesModule) (idx := 5) (bound := [u32 8])
      (body := [.localGet 4, .localGet 5, u32 4, .i32Mul, .i32Add, .localSet 9,
                u32 ADDR_ST256, .localGet 5, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet 10] ++
               storeBE32 9 10)
      (n := 8) (nLocals := 12) (stk := []) (locs := locs5) (mem := mem6)
      (by decide) (by decide)
      (fun k => .load (ADDR_ST256 + 4 * k) 4 :: storeBE32Trace (outPtr + 4 * k)) P7
      (fun k hk locs m hP hlsz => step_u32 (steps_nil _ _))
      (fun k hk locs m hP hlsz hli => by
        rcases hP with ⟨_, hg4, hmsz7, hfr7, hrb7⟩
        have hst_m : StAt m st3 := stAt_frame hst6 hfr7 (Or.inl (by simp [ADDR_ST256, ADDR_TAIL256] at hOutBase ⊢; omega))
        have hld_w : memLoad32LE m (ADDR_ST256 + 4 * k) = .ok st3[k]! := hst_m.2.2 k hk
        let locsA := (locs.set! 9 (.i32 (BitVec.ofNat 32 (outPtr + 4 * k)))).set! 10 (.i32 st3[k]!)
        have h7a : Steps primitivesModule { stack := [], locals := locs, mem := m }
            [.localGet 4, .localGet 5, u32 4, .i32Mul, .i32Add, .localSet 9,
             u32 ADDR_ST256, .localGet 5, u32 4, .i32Mul, .i32Add, .i32Load 0, .localSet 10]
            .normal { stack := [], locals := locsA, mem := m } [.load (ADDR_ST256 + 4 * k) 4] := by
          apply steps_addrMulLoc hg4 hli
          apply step_localSet (by omega)
          have hg5' : (locs.set! 9 (.i32 (BitVec.ofNat 32 (outPtr + 4 * k))))[5]? =
              some (.i32 (BitVec.ofNat 32 k)) := by
            rw [getElem?_set!_ne (by decide)]; exact hli
          apply steps_addrMul hg5'
          apply step_i32Load0 (by simp [ADDR_ST256]; omega) hld_w
          apply step_localSet (by simp [hlsz])
          exact steps_nil _ _
        have hg9A : locsA[9]? = some (.i32 (BitVec.ofNat 32 (outPtr + 4 * k))) := by
          rw [getElem?_set!_ne (by decide)]; exact getElem?_set!_eq (by omega)
        have hg10A : locsA[10]? = some (.i32 st3[k]!) := getElem?_set!_eq (by simp [hlsz])
        obtain ⟨m', h7b, hmsz', hfr', hrb'⟩ := steps_storeBE32 (mod := primitivesModule)
          (ptrLoc := 9) (valLoc := 10) (ptr := outPtr + 4 * k) (stk := []) (locs := locsA) (mem := m)
          (w := st3[k]!) (by omega) (by omega) hg9A hg10A
        refine ⟨locsA, m', ?_, by simp [locsA, hlsz],
          by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hli,
          by simp [locsA, hlsz],
          by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg4,
          by omega, memEqOutside_trans hfr7 (memEqOutside_mono (by omega) (by omega) hfr'), ?_⟩
        · simpa only [storeBE32Trace, List.cons_append, List.nil_append] using steps_append h7a h7b
        · rw [show 4 * (k + 1) = 4 * k + 4 by omega, readBytes_concat,
              readBytes_frame hfr' (Or.inl (by omega)), hrb7, hrb',
              flatMap_take_succ _ _ k (by omega), getElem!_pos _ _ (by omega)])
      hlocs5_sz
      ⟨by simp [hlocs5_sz], by rw [getElem?_set!_ne (by decide)]; exact hg4_5,
       hmsz6, memEqOutside_refl _ _ _, by simp [readBytes]⟩
    rcases hP7 with ⟨_, _, hmsz7, hfr7, hrb7⟩
    have htake8 : st3.take 8 = st3 := List.take_of_length_le (by omega)
    exact ⟨locs7, mem7, hst7, hmsz7, hfr7, by simpa [htake8] using hrb7⟩
  rcases hstep7 with ⟨locs7, mem7, hsteps7, hmsz7, hfr7, hrb7⟩
  -- Assemble full body and call
  have hfr_to6 : MemEqOutside mem mem6 ADDR_ST256 (ADDR_TAIL256 + 128) :=
    memEqOutside_trans hfr_to5 (memEqOutside_mono (Nat.le_refl _) (Nat.le_add_right _ _) hfr6)
  have hfr_all : MemEqOutside2 mem mem7 ADDR_ST256 (ADDR_TAIL256 + 128) outPtr (outPtr + 32) :=
    ⟨by omega, fun i ho1 ho2 hi1 hi2 => by
      have h1 := hfr_to6.eq_out i ho1 hi1 (by omega)
      have h2 := hfr7.eq_out i ho2 (by omega) hi2
      exact h1.trans h2⟩
  have hconst7 : ConstantsOK mem7 :=
    ConstantsOK.preserve2 hconst hfr_all (by simp [ADDR_ST256, SCRATCH_BASE]) (by simp [ADDR_TAIL256, SCRATCH_BASE] at hOutBase ⊢; omega)
  have hsha : readBytes mem7 outPtr 32 = Spec.sha256 (prefix_ ++ msg) := by
    rw [hrb7]
    have hdecomp := sha256_fold_decomp prefix_ msg hpre01 htot
    simpa [Spec.sha256, fullBlocks, rem, tailLen, tail, st0, st1, st2, st3, hmlen] using hdecomp.symm
  have hbody : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
      fnSha256CoreInner.body .normal { stack := [], locals := locs7, mem := mem7 }
      (sha256CoreInnerTrace hasPrefix prefixPtr msgPtr msgLen outPtr) := by
    have h12 := steps_append hsteps1 hsteps2
    have h123 := steps_append h12 hsteps3
    have h1234 := steps_append h123 hsteps4
    have h12345 := steps_append h1234 hsteps5
    have h123456 := steps_append h12345 hsteps6
    have h1234567 := steps_append h123456 hsteps7
    simpa only [fnSha256CoreInner, sha256CoreInnerTrace, fullBlocks, rem, tailLen, List.append_assoc] using h1234567
  refine ⟨mem7, fun stk locs => ?_, hmsz7, hfr_all, hconst7, hsha⟩
  have hinit := sha256_core_inner_init_locals hasPrefix prefixPtr msgPtr msgLen outPtr
  have hcall := steps_call_void (mod := primitivesModule) (fIdx := FN_SHA256_CORE_INNER)
    (fn := fnSha256CoreInner)
    (args := [.i32 (BitVec.ofNat 32 hasPrefix), .i32 (BitVec.ofNat 32 prefixPtr),
              .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen),
              .i32 (BitVec.ofNat 32 outPtr)])
    (stk := stk) (locs := locs) (mem := mem) (calleeSt := { stack := [], locals := locs7, mem := mem7 })
    sha256_core_inner_fn_lookup rfl rfl rfl (Or.inl rfl) (by rw [hinit]; exact hbody)
  simpa using hcall

/-! ## 5. Export sha256_core Verification -/

def sha256CoreTrace (msgPtr msgLen outPtr : Nat) : List WasmLeak :=
  sha256CoreInnerTrace 0 0 msgPtr msgLen outPtr ++ [.fill SCRATCH_BASE SCRATCH_LEN]

theorem sha256_core_verified_explicit (msgPtr msgLen outPtr : Nat)
    (hMsgBase : IO_BASE ≤ msgPtr)
    (hOutBase : IO_BASE ≤ outPtr)
    (hMsgBound : msgPtr + msgLen < 2 ^ 32)
    (hOutBound : outPtr + 32 < 2 ^ 32)
    (hMsgSmall : msgLen < 2 ^ 30) :
    ∀ (mem : Mem) (msg : Bytes),
      ConstantsOK mem →
      msgPtr + msgLen ≤ mem.size →
      outPtr + 32 ≤ mem.size →
      msg.length = msgLen →
      readBytes mem msgPtr msgLen = msg →
      ∃ mem',
        RunsExport primitivesModule "sha256_core"
          [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen), .i32 (BitVec.ofNat 32 outPtr)]
          mem [] mem' (sha256CoreTrace msgPtr msgLen outPtr) ∧
        mem'.size = mem.size ∧
        MemEqOutside2 mem mem' SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + 32) ∧
        ConstantsOK mem' ∧
        ScratchZero mem' ∧
        readBytes mem' outPtr 32 = Spec.sha256 msg := by
  intro mem msg hconst hmsz hosz hmlen hmbytes
  have hio_gt : ADDR_TAIL256 + 128 ≤ IO_BASE := by decide
  obtain ⟨mem1, hinner, hmsz1, hfr1, hconst1, hsha1⟩ := fnSha256CoreInner_verified
    0 0 msgPtr msgLen outPtr (Or.inl rfl) (Nat.le_trans hio_gt hMsgBase) hMsgBound hMsgSmall (Nat.le_trans hio_gt hOutBase) hOutBound
    mem [] msg hconst (fun h => by cases h) (fun _ => rfl) hmlen hmbytes hmsz hosz
  obtain ⟨mem2, hzero, hmsz2, hfr2, hscr2⟩ := steps_zeroScratch primitivesModule []
    #[.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen), .i32 (BitVec.ofNat 32 outPtr)]
    mem1 (by simp [SCRATCH_BASE, SCRATCH_LEN, IO_BASE] at hOutBase hosz hmsz1 ⊢; omega)
  let initLocs : Array Val :=
    #[.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen), .i32 (BitVec.ofNat 32 outPtr)]
  have hcall : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
      [u32 0, u32 0, .localGet 0, .localGet 1, .localGet 2, .call FN_SHA256_CORE_INNER]
      .normal { stack := [], locals := initLocs, mem := mem1 }
      (sha256CoreInnerTrace 0 0 msgPtr msgLen outPtr) := by
    apply step_u32; apply step_u32
    apply step_localGet (by rfl)
    apply step_localGet (by rfl)
    apply step_localGet (by rfl)
    exact hinner [] initLocs
  have hbody : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
      fnSha256Core.body .normal { stack := [], locals := initLocs, mem := mem2 }
      (sha256CoreTrace msgPtr msgLen outPtr) := by
    simpa only [fnSha256Core, sha256CoreTrace] using steps_append hcall hzero
  have hruns : RunsExport primitivesModule "sha256_core"
      [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen), .i32 (BitVec.ofNat 32 outPtr)]
      mem [] mem2 (sha256CoreTrace msgPtr msgLen outPtr) :=
    runsExport_of_steps (st' := { stack := [], locals := initLocs, mem := mem2 }) (rest := [])
      sha256_export_lookup sha256_core_fn_lookup rfl (Or.inl rfl) hbody rfl rfl
  have hfr1s : MemEqOutside2 mem mem1 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + 32) :=
    memEqOutside2_mono hfr1 (by simp [SCRATCH_BASE, ADDR_ST256]) (by simp [SCRATCH_BASE, SCRATCH_LEN, ADDR_TAIL256])
      (Nat.le_refl _) (Nat.le_refl _)
  have hfrAll : MemEqOutside2 mem mem2 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + 32) :=
    memEqOutside2_union_right hfr1s hfr2 (Nat.le_refl _) (Nat.le_refl _)
  have hconst2 : ConstantsOK mem2 :=
    ConstantsOK.preserve hconst1 hfr2 (Nat.le_refl SCRATCH_BASE)
  have hsha2 : readBytes mem2 outPtr 32 = Spec.sha256 msg := by
    rw [readBytes_frame hfr2 (Or.inr (by simp [SCRATCH_BASE, SCRATCH_LEN, IO_BASE] at hOutBase ⊢; omega))]
    simpa using hsha1
  exact ⟨mem2, hruns, by omega, hfrAll, hconst2, hscr2, hsha2⟩

theorem sha256_core_verified (msgPtr msgLen outPtr : Nat)
    (hMsgBase : IO_BASE ≤ msgPtr)
    (hOutBase : IO_BASE ≤ outPtr)
    (hMsgBound : msgPtr + msgLen < 2 ^ 32)
    (hOutBound : outPtr + 32 < 2 ^ 32)
    (hMsgSmall : msgLen < 2 ^ 30) :
    ∃ tr : List WasmLeak,
      ∀ (mem : Mem) (msg : Bytes),
        ConstantsOK mem →
        msgPtr + msgLen ≤ mem.size →
        outPtr + 32 ≤ mem.size →
        msg.length = msgLen →
        readBytes mem msgPtr msgLen = msg →
        ∃ mem',
          RunsExport primitivesModule "sha256_core"
            [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen), .i32 (BitVec.ofNat 32 outPtr)]
            mem [] mem' tr ∧
          mem'.size = mem.size ∧
          MemEqOutside2 mem mem' SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + 32) ∧
          ConstantsOK mem' ∧
          ScratchZero mem' ∧
          readBytes mem' outPtr 32 = Spec.sha256 msg :=
  ⟨sha256CoreTrace msgPtr msgLen outPtr,
   sha256_core_verified_explicit msgPtr msgLen outPtr hMsgBase hOutBase hMsgBound hOutBound hMsgSmall⟩

/-! ## 6. Export hmac_sha256_core Verification -/

private theorem bv8_xor_u32_trunc (b : BitVec 8) (c : Nat) :
    (b.zeroExtend 32 ^^^ BitVec.ofNat 32 c).truncate 8 = b ^^^ BitVec.ofNat 8 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ofNat]
  rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide)),
      Nat.mod_eq_of_lt b.isLt, Nat.mod_mod_of_dvd _ (by decide)]

def hmacSha256CoreTrace (keyPtr keyLen msgPtr msgLen outPtr : Nat) : List WasmLeak :=
  [.fill ADDR_HMAC_K0 64] ++
  (if keyLen > 64 then
    .br true :: sha256CoreInnerTrace 0 0 keyPtr keyLen ADDR_HMAC_K0
   else
    .br false :: wasmForTrace keyLen (fun k =>
      [.load (keyPtr + k) 1, .store (ADDR_HMAC_K0 + k) 1])) ++
  wasmForTrace 64 (fun k =>
    [.load (ADDR_HMAC_K0 + k) 1, .store (ADDR_HMAC_IPAD + k) 1, .store (ADDR_HMAC_OPAD + k) 1]) ++
  sha256CoreInnerTrace 1 ADDR_HMAC_IPAD msgPtr msgLen ADDR_HMAC_INNER ++
  sha256CoreInnerTrace 1 ADDR_HMAC_OPAD ADDR_HMAC_INNER 32 outPtr ++
  [.fill SCRATCH_BASE SCRATCH_LEN]

theorem hmac_sha256_core_verified_explicit (keyPtr keyLen msgPtr msgLen outPtr : Nat)
    (hKeyBase : IO_BASE ≤ keyPtr)
    (hMsgBase : IO_BASE ≤ msgPtr)
    (hOutBase : IO_BASE ≤ outPtr)
    (hKeyBound : keyPtr + keyLen < 2 ^ 32)
    (hMsgBound : msgPtr + msgLen < 2 ^ 32)
    (hOutBound : outPtr + 32 < 2 ^ 32)
    (hKeySmall : keyLen < 2 ^ 30)
    (hMsgSmall : msgLen < 2 ^ 30) :
    ∀ (mem : Mem) (key msg : Bytes),
      ConstantsOK mem →
      keyPtr + keyLen ≤ mem.size →
      msgPtr + msgLen ≤ mem.size →
      outPtr + 32 ≤ mem.size →
      key.length = keyLen →
      msg.length = msgLen →
      readBytes mem keyPtr keyLen = key →
      readBytes mem msgPtr msgLen = msg →
      ∃ mem',
        RunsExport primitivesModule "hmac_sha256_core"
          [.i32 (BitVec.ofNat 32 keyPtr), .i32 (BitVec.ofNat 32 keyLen),
           .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen),
           .i32 (BitVec.ofNat 32 outPtr)]
          mem [] mem' (hmacSha256CoreTrace keyPtr keyLen msgPtr msgLen outPtr) ∧
        mem'.size = mem.size ∧
        MemEqOutside2 mem mem' SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + 32) ∧
        ConstantsOK mem' ∧
        ScratchZero mem' ∧
        readBytes mem' outPtr 32 = Spec.hmacSha256 key msg := by
  intro mem key msg hconst hksz hmsz hosz hklen hmlen hkbytes hmbytes
  have hscr_sz : SCRATCH_BASE + SCRATCH_LEN ≤ mem.size := by
    simp [SCRATCH_BASE, SCRATCH_LEN, IO_BASE] at hOutBase hosz ⊢; omega
  let k : Bytes := if key.length > 64 then Spec.sha256 key else key
  let k0 : Bytes := k ++ List.replicate (64 - k.length) 0#8
  have hk_le : k.length ≤ 64 := by
    simp only [k]; split
    · rw [sha256_len]; decide
    · omega
  have hk0_len : k0.length = 64 := by simp [k0, hk_le]
  let initLocs : Array Val :=
    #[.i32 (BitVec.ofNat 32 keyPtr), .i32 (BitVec.ofNat 32 keyLen),
      .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen),
      .i32 (BitVec.ofNat 32 outPtr), .i32 0#32, .i32 0#32]
  -- Step 1: Zero ADDR_HMAC_K0 (64 bytes) and populate k0
  obtain ⟨mem1a, hfill, hmsz1a, hfr1a, hzero1a⟩ := memFill_ok (m := mem) (dst := ADDR_HMAC_K0)
    (b := 0#8) (len := 64) (by simp [ADDR_HMAC_K0, SCRATCH_BASE, SCRATCH_LEN] at hscr_sz ⊢; omega)
  have h1a : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
      [u32 ADDR_HMAC_K0, u32 0, u32 64, .memoryFill]
      .normal { stack := [], locals := initLocs, mem := mem1a } [.fill ADDR_HMAC_K0 64] := by
    apply step_u32; apply step_u32; apply step_u32
    apply step_memFillNat (by simp [ADDR_HMAC_K0]) (by decide) hfill
    exact steps_nil _ _
  have h1b : ∃ locs1 mem1,
      Steps primitivesModule { stack := [], locals := initLocs, mem := mem1a }
        [.localGet 1, u32 64, .i32GtU,
         .ifElse
           [u32 0, u32 0, .localGet 0, .localGet 1, u32 ADDR_HMAC_K0, .call FN_SHA256_CORE_INNER]
           (wasmFor 5 [.localGet 1] [
             u32 ADDR_HMAC_K0, .localGet 5, .i32Add,
             .localGet 0, .localGet 5, .i32Add, .i32Load8U 0, .i32Store8 0])]
        .normal { stack := [], locals := locs1, mem := mem1 }
        (if keyLen > 64 then
          .br true :: sha256CoreInnerTrace 0 0 keyPtr keyLen ADDR_HMAC_K0
         else
          .br false :: wasmForTrace keyLen (fun j => [.load (keyPtr + j) 1, .store (ADDR_HMAC_K0 + j) 1])) ∧
      locs1.size = 7 ∧
      locs1[2]? = some (.i32 (BitVec.ofNat 32 msgPtr)) ∧
      locs1[3]? = some (.i32 (BitVec.ofNat 32 msgLen)) ∧
      locs1[4]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
      mem1.size = mem.size ∧
      MemEqOutside mem mem1 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) ∧
      readBytes mem1 ADDR_HMAC_K0 64 = k0 := by
    have hconst1a : ConstantsOK mem1a := ConstantsOK.preserve hconst hfr1a (by simp [ADDR_HMAC_K0, SCRATCH_BASE])
    by_cases hgt : keyLen > 64
    · have hkbytes1a : readBytes mem1a keyPtr keyLen = key := by
        rw [readBytes_frame hfr1a (Or.inr (by simp [ADDR_HMAC_K0, IO_BASE] at hKeyBase ⊢; omega))]; exact hkbytes
      obtain ⟨mem1, hinner, hmsz1, hfr1, _, hsha1⟩ := fnSha256CoreInner_verified
        0 0 keyPtr keyLen ADDR_HMAC_K0 (Or.inl rfl)
        (by simp [ADDR_TAIL256, IO_BASE] at hKeyBase ⊢; omega) hKeyBound hKeySmall
        (by simp [ADDR_TAIL256, ADDR_HMAC_K0]) (by simp [ADDR_HMAC_K0])
        mem1a [] key hconst1a (fun h => by cases h) (fun _ => rfl) hklen hkbytes1a (by omega)
        (by simp [ADDR_HMAC_K0, SCRATCH_BASE, SCRATCH_LEN] at hscr_sz hmsz1a ⊢; omega)
      have hrb_k0 : readBytes mem1 ADDR_HMAC_K0 64 = k0 := by
        rw [show (64 : Nat) = 32 + 32 by decide, readBytes_concat]
        have h1 : readBytes mem1 ADDR_HMAC_K0 32 = k := by
          simpa [k, hklen, hgt] using hsha1
        have h2 : readBytes mem1 (ADDR_HMAC_K0 + 32) 32 = List.replicate 32 0#8 := by
          change readBytes mem1 (ADDR_HMAC_K0 + 32) (List.replicate 32 0#8).length = _
          apply readBytes_eq_of_memLoad8
          intro j hj
          simp only [List.length_replicate] at hj
          rw [memLoad8_frame2 hfr1 (Or.inr (by simp [ADDR_TAIL256, ADDR_HMAC_K0]; omega))
                (Or.inr (Nat.le_add_right _ _))]
          have hz := hzero1a (ADDR_HMAC_K0 + 32 + j) (by omega) (by omega)
          rw [List.getElem_replicate]; exact hz
        rw [h1, h2]
        have hkl : k.length = 32 := by simp [k, hklen, hgt, sha256_len]
        simp [k0, hkl]
      have hfr1s : MemEqOutside mem1a mem1 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) :=
        memEqOutside2_both_in hfr1 (by simp [SCRATCH_BASE, ADDR_ST256])
          (by simp [SCRATCH_BASE, SCRATCH_LEN, ADDR_TAIL256])
          (by simp [SCRATCH_BASE, ADDR_HMAC_K0]) (by simp [SCRATCH_BASE, SCRATCH_LEN, ADDR_HMAC_K0])
      refine ⟨initLocs, mem1, ?_, rfl, rfl, rfl, rfl, by omega,
        memEqOutside_trans (memEqOutside_to_scratch hfr1a (by simp [SCRATCH_BASE, ADDR_HMAC_K0])
          (by simp [SCRATCH_BASE, SCRATCH_LEN, ADDR_HMAC_K0])) hfr1s, hrb_k0⟩
      simp only [hgt, ↓reduceIte]
      apply step_localGet (by rfl)
      apply step_u32
      apply step_i32GtU
      rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)]
      simp only [hgt, ↓reduceIte]
      apply steps_if_true_normal (by decide)
      apply step_u32; apply step_u32
      apply step_localGet (by rfl); apply step_localGet (by rfl)
      apply step_u32
      exact hinner [] initLocs
    · let P1 : Nat → Array Val → Mem → Prop := fun j locs m =>
        locs = initLocs.set! 5 (.i32 (BitVec.ofNat 32 j)) ∧
        m.size = mem.size ∧
        MemEqOutside mem1a m ADDR_HMAC_K0 (ADDR_HMAC_K0 + 64) ∧
        (∀ idx < j, memLoad8 m (ADDR_HMAC_K0 + idx) = .ok key[idx]!) ∧
        (∀ idx, j ≤ idx → idx < 64 → memLoad8 m (ADDR_HMAC_K0 + idx) = .ok 0#8)
      obtain ⟨locs1, mem1, hloop1, _, _, hP1⟩ := steps_wasmFor_explicit
        (mod := primitivesModule) (idx := 5) (bound := [.localGet 1])
        (body := [u32 ADDR_HMAC_K0, .localGet 5, .i32Add,
                  .localGet 0, .localGet 5, .i32Add, .i32Load8U 0, .i32Store8 0])
        (n := keyLen) (nLocals := 7) (stk := []) (locs := initLocs) (mem := mem1a)
        (by omega) (by decide)
        (fun j => [.load (keyPtr + j) 1, .store (ADDR_HMAC_K0 + j) 1]) P1
        (fun j hj locs m hP hlsz => by
          rcases hP with ⟨rfl, _, _, _, _⟩
          have hg1 : (initLocs.set! 5 (.i32 (BitVec.ofNat 32 j)))[1]? = some (.i32 (BitVec.ofNat 32 keyLen)) := by
            rw [getElem?_set!_ne (by decide)]; rfl
          exact step_localGet hg1 (steps_nil _ _))
        (fun j hj locs m hP hlsz hli => by
          rcases hP with ⟨rfl, hmsz1, hfr1, hcp, hzr⟩
          have hg0 : (initLocs.set! 5 (.i32 (BitVec.ofNat 32 j)))[0]? = some (.i32 (BitVec.ofNat 32 keyPtr)) := by
            rw [getElem?_set!_ne (by decide)]; rfl
          have hkbytes_m : readBytes m keyPtr keyLen = key := by
            rw [readBytes_frame hfr1 (Or.inr (by simp [ADDR_HMAC_K0, IO_BASE] at hKeyBase ⊢; omega)),
                readBytes_frame hfr1a (Or.inr (by simp [ADDR_HMAC_K0, IO_BASE] at hKeyBase ⊢; omega))]
            exact hkbytes
          have hld_k : memLoad8 m (keyPtr + j) = .ok key[j]! := by
            rw [getElem!_pos _ _ (by omega)]
            exact memLoad8_of_readBytes (by omega) (by simpa [hklen] using hkbytes_m) (by omega)
          obtain ⟨m', hst, hmsz', hfr', hld'⟩ := memStore8_ok (m := m) (addr := ADDR_HMAC_K0 + j)
            (b := key[j]!) (by simp [ADDR_HMAC_K0, SCRATCH_BASE, SCRATCH_LEN] at hscr_sz hmsz1 ⊢; omega)
          have hset_idem : (initLocs.set! 5 (.i32 (BitVec.ofNat 32 j))).set! 5 (.i32 (BitVec.ofNat 32 (j + 1))) =
              initLocs.set! 5 (.i32 (BitVec.ofNat 32 (j + 1))) := set!_set!_same _ _ _ _
          refine ⟨initLocs.set! 5 (.i32 (BitVec.ofNat 32 j)), m', ?_, hlsz, hli, hset_idem, by omega,
            memEqOutside_trans hfr1 (memEqOutside_mono (by omega) (by omega) hfr'),
            fun idx hidx => ?_, fun idx h1 h2 => ?_⟩
          · apply steps_addrAddConst hli
            apply steps_addrAddLoc hg0 hli
            apply step_i32Load8U0 (by omega) hld_k
            have htr : (key[j]!.zeroExtend 32).truncate 8 = key[j]! := by
              apply BitVec.eq_of_toNat_eq; simp
            apply step_i32Store80 (by simp [ADDR_HMAC_K0]; omega) (by rw [htr]; exact hst)
            exact steps_nil _ _
          · by_cases heq : idx = j
            · subst heq; exact hld'
            · rw [memLoad8_frame hfr' (by omega)]; exact hcp idx (by omega)
          · rw [memLoad8_frame hfr' (Or.inr (by omega))]; exact hzr idx (by omega) h2)
        rfl
        ⟨rfl, hmsz1a, memEqOutside_refl _ _ _, fun _ h => by omega,
         fun idx _ hi => hzero1a (ADDR_HMAC_K0 + idx) (by omega) (by omega)⟩
      rcases hP1 with ⟨hlocs1, hmsz1, hfr1, hcp1, hzr1⟩
      have hrb_k0 : readBytes mem1 ADDR_HMAC_K0 64 = k0 := by
        rw [← hk0_len]
        apply readBytes_eq_of_memLoad8
        intro idx hidx
        rw [hk0_len] at hidx
        have hk_eq : k = key := by simp [k, hklen, hgt]
        by_cases hlt : idx < keyLen
        · rw [hcp1 idx hlt]
          have heq : k0[idx]'(by omega) = key[idx]! := by
            simp only [k0, hk_eq]
            rw [List.getElem_append_left (by omega)]
            exact (getElem!_pos _ _ (by omega)).symm
          rw [heq]
        · rw [hzr1 idx (by omega) hidx]
          have heq : k0[idx]'(by omega) = 0#8 := by
            simp only [k0, hk_eq]
            rw [List.getElem_append_right (by omega)]
            simp
          rw [heq]
      refine ⟨locs1, mem1, ?_, by simp [hlocs1, initLocs],
        by rw [hlocs1, getElem?_set!_ne (by decide)]; rfl,
        by rw [hlocs1, getElem?_set!_ne (by decide)]; rfl,
        by rw [hlocs1, getElem?_set!_ne (by decide)]; rfl,
        hmsz1,
        memEqOutside_to_scratch (memEqOutside_trans hfr1a hfr1) (by simp [SCRATCH_BASE, ADDR_HMAC_K0])
          (by simp [SCRATCH_BASE, SCRATCH_LEN, ADDR_HMAC_K0]), hrb_k0⟩
      simp only [hgt, ↓reduceIte]
      apply step_localGet (by rfl)
      apply step_u32
      apply step_i32GtU
      rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by decide)]
      simp only [hgt, ↓reduceIte]
      exact steps_if_false_normal hloop1
  rcases h1b with ⟨locs1, mem1, hsteps1b, hl1_sz, hg2_1, hg3_1, hg4_1, hmsz1, hfr1, hrb_k0⟩
  -- Step 2: Build ipad (k0 XOR 0x36) and opad (k0 XOR 0x5c)
  have hstep2 : ∃ locs2 mem2,
      Steps primitivesModule { stack := [], locals := locs1, mem := mem1 }
        (wasmFor 5 [u32 64] [
          u32 ADDR_HMAC_K0, .localGet 5, .i32Add, .i32Load8U 0, .localSet 6,
          u32 ADDR_HMAC_IPAD, .localGet 5, .i32Add, .localGet 6, u32 0x36, .i32Xor, .i32Store8 0,
          u32 ADDR_HMAC_OPAD, .localGet 5, .i32Add, .localGet 6, u32 0x5C, .i32Xor, .i32Store8 0])
        .normal { stack := [], locals := locs2, mem := mem2 }
        (wasmForTrace 64 (fun j =>
          [.load (ADDR_HMAC_K0 + j) 1, .store (ADDR_HMAC_IPAD + j) 1, .store (ADDR_HMAC_OPAD + j) 1])) ∧
      locs2.size = 7 ∧
      locs2[2]? = some (.i32 (BitVec.ofNat 32 msgPtr)) ∧
      locs2[3]? = some (.i32 (BitVec.ofNat 32 msgLen)) ∧
      locs2[4]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
      mem2.size = mem.size ∧
      MemEqOutside mem1 mem2 ADDR_HMAC_IPAD (ADDR_HMAC_OPAD + 64) ∧
      readBytes mem2 ADDR_HMAC_IPAD 64 = k0.map (· ^^^ 0x36#8) ∧
      readBytes mem2 ADDR_HMAC_OPAD 64 = k0.map (· ^^^ 0x5c#8) := by
    let P2 : Nat → Array Val → Mem → Prop := fun j locs m =>
      locs.size = 7 ∧
      locs[2]? = some (.i32 (BitVec.ofNat 32 msgPtr)) ∧
      locs[3]? = some (.i32 (BitVec.ofNat 32 msgLen)) ∧
      locs[4]? = some (.i32 (BitVec.ofNat 32 outPtr)) ∧
      m.size = mem.size ∧
      MemEqOutside mem1 m ADDR_HMAC_IPAD (ADDR_HMAC_OPAD + 64) ∧
      (∀ idx < j, memLoad8 m (ADDR_HMAC_IPAD + idx) = .ok (k0[idx]! ^^^ 0x36#8)) ∧
      (∀ idx < j, memLoad8 m (ADDR_HMAC_OPAD + idx) = .ok (k0[idx]! ^^^ 0x5c#8))
    obtain ⟨locs2, mem2, hloop2, _, _, hP2⟩ := steps_wasmFor_explicit
      (mod := primitivesModule) (idx := 5) (bound := [u32 64])
      (body := [u32 ADDR_HMAC_K0, .localGet 5, .i32Add, .i32Load8U 0, .localSet 6,
                u32 ADDR_HMAC_IPAD, .localGet 5, .i32Add, .localGet 6, u32 0x36, .i32Xor, .i32Store8 0,
                u32 ADDR_HMAC_OPAD, .localGet 5, .i32Add, .localGet 6, u32 0x5C, .i32Xor, .i32Store8 0])
      (n := 64) (nLocals := 7) (stk := []) (locs := locs1) (mem := mem1)
      (by decide) (by decide)
      (fun j => [.load (ADDR_HMAC_K0 + j) 1, .store (ADDR_HMAC_IPAD + j) 1, .store (ADDR_HMAC_OPAD + j) 1]) P2
      (fun j hj locs m hP hlsz => step_u32 (steps_nil _ _))
      (fun j hj locs m hP hlsz hli => by
        rcases hP with ⟨_, hg2, hg3, hg4, hmsz2, hfr2, hip, hop⟩
        have hrb_k0m : readBytes m ADDR_HMAC_K0 64 = k0 := by
          rw [readBytes_frame hfr2 (Or.inl (by simp [ADDR_HMAC_K0, ADDR_HMAC_IPAD]))]; exact hrb_k0
        have hld_b : memLoad8 m (ADDR_HMAC_K0 + j) = .ok k0[j]! := by
          rw [getElem!_pos _ _ (by omega)]
          exact memLoad8_of_readBytes (by simp [ADDR_HMAC_K0, SCRATCH_BASE, SCRATCH_LEN] at hscr_sz hmsz2 ⊢; omega)
            (by simpa [hk0_len] using hrb_k0m) (by omega)
        obtain ⟨m1, hst1, hmsz_m1, hfr_m1, hld_m1⟩ := memStore8_ok (m := m) (addr := ADDR_HMAC_IPAD + j)
          (b := k0[j]! ^^^ 0x36#8) (by simp [ADDR_HMAC_IPAD, SCRATCH_BASE, SCRATCH_LEN] at hscr_sz hmsz2 ⊢; omega)
        obtain ⟨m2, hst2, hmsz_m2, hfr_m2, hld_m2⟩ := memStore8_ok (m := m1) (addr := ADDR_HMAC_OPAD + j)
          (b := k0[j]! ^^^ 0x5c#8) (by simp [ADDR_HMAC_OPAD, SCRATCH_BASE, SCRATCH_LEN] at hscr_sz hmsz_m1 hmsz2 ⊢; omega)
        let locsA := locs.set! 6 (.i32 (k0[j]!.zeroExtend 32))
        have hg5A : locsA[5]? = some (.i32 (BitVec.ofNat 32 j)) := by
          rw [getElem?_set!_ne (by decide)]; exact hli
        have hg6A : locsA[6]? = some (.i32 (k0[j]!.zeroExtend 32)) := getElem?_set!_eq (by omega)
        refine ⟨locsA, m2, ?_, by simp [locsA, hlsz], hg5A, by simp [locsA, hlsz],
          by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg2,
          by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg3,
          by rw [getElem?_set!_ne (by decide), getElem?_set!_ne (by decide)]; exact hg4,
          by omega,
          memEqOutside_trans hfr2 (memEqOutside_trans
            (memEqOutside_mono (by simp [ADDR_HMAC_IPAD]) (by simp [ADDR_HMAC_IPAD, ADDR_HMAC_OPAD]; omega) hfr_m1)
            (memEqOutside_mono (by simp [ADDR_HMAC_IPAD, ADDR_HMAC_OPAD]; omega) (by simp [ADDR_HMAC_OPAD]; omega) hfr_m2)),
          fun idx hidx => ?_, fun idx hidx => ?_⟩
        · apply steps_addrAddConst hli
          apply step_i32Load8U0 (by simp [ADDR_HMAC_K0]; omega) hld_b
          apply step_localSet (by omega)
          apply steps_addrAddConst hg5A
          apply step_localGet hg6A; apply step_u32; apply step_i32Xor
          apply step_i32Store80 (by simp [ADDR_HMAC_IPAD]; omega) (by rw [bv8_xor_u32_trunc]; exact hst1)
          apply steps_addrAddConst hg5A
          apply step_localGet hg6A; apply step_u32; apply step_i32Xor
          apply step_i32Store80 (by simp [ADDR_HMAC_OPAD]; omega) (by rw [bv8_xor_u32_trunc]; exact hst2)
          exact steps_nil _ _
        · rw [memLoad8_frame hfr_m2 (Or.inl (by simp [ADDR_HMAC_IPAD, ADDR_HMAC_OPAD]; omega))]
          by_cases heq : idx = j
          · subst heq; exact hld_m1
          · rw [memLoad8_frame hfr_m1 (by omega)]; exact hip idx (by omega)
        · by_cases heq : idx = j
          · subst heq; exact hld_m2
          · rw [memLoad8_frame hfr_m2 (by omega),
                memLoad8_frame hfr_m1 (Or.inr (by simp [ADDR_HMAC_IPAD, ADDR_HMAC_OPAD]; omega))]
            exact hop idx (by omega))
      hl1_sz
      ⟨by simp [hl1_sz], by rw [getElem?_set!_ne (by decide)]; exact hg2_1,
       by rw [getElem?_set!_ne (by decide)]; exact hg3_1,
       by rw [getElem?_set!_ne (by decide)]; exact hg4_1,
       hmsz1, memEqOutside_refl _ _ _,
       fun _ h => by omega, fun _ h => by omega⟩
    rcases hP2 with ⟨hl2_sz, hg2, hg3, hg4, hmsz2, hfr2, hip, hop⟩
    have hrb_ip : readBytes mem2 ADDR_HMAC_IPAD 64 = k0.map (· ^^^ 0x36#8) := by
      rw [show (64 : Nat) = (k0.map (· ^^^ 0x36#8)).length by simp [hk0_len]]
      apply readBytes_eq_of_memLoad8
      intro idx hidx; simp only [List.length_map, hk0_len] at hidx
      rw [hip idx hidx]; simp [getElem!_pos k0 idx (by omega)]
    have hrb_op : readBytes mem2 ADDR_HMAC_OPAD 64 = k0.map (· ^^^ 0x5c#8) := by
      rw [show (64 : Nat) = (k0.map (· ^^^ 0x5c#8)).length by simp [hk0_len]]
      apply readBytes_eq_of_memLoad8
      intro idx hidx; simp only [List.length_map, hk0_len] at hidx
      rw [hop idx hidx]; simp [getElem!_pos k0 idx (by omega)]
    exact ⟨locs2, mem2, hloop2, hl2_sz, hg2, hg3, hg4, hmsz2, hfr2, hrb_ip, hrb_op⟩
  rcases hstep2 with ⟨locs2, mem2, hsteps2, hl2_sz, hg2_2, hg3_2, hg4_2, hmsz2, hfr2, hrb_ip, hrb_op⟩
  -- Step 3: Inner SHA-256(ipad ++ msg) -> ADDR_HMAC_INNER (64 bytes)
  have hfr_to2 : MemEqOutside mem mem2 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) :=
    memEqOutside_trans hfr1 (memEqOutside_to_scratch hfr2 (by simp [SCRATCH_BASE, ADDR_HMAC_IPAD])
      (by simp [SCRATCH_BASE, SCRATCH_LEN, ADDR_HMAC_OPAD]))
  have hconst2 : ConstantsOK mem2 := ConstantsOK.preserve hconst hfr_to2 (Nat.le_refl SCRATCH_BASE)
  have hmbytes2 : readBytes mem2 msgPtr msgLen = msg := by
    rw [readBytes_frame hfr_to2 (Or.inr (by simp [SCRATCH_BASE, SCRATCH_LEN, IO_BASE] at hMsgBase ⊢; omega))]; exact hmbytes
  obtain ⟨mem3, hcall_in, hmsz3, hfr3, hconst3, hsha_in⟩ := fnSha256CoreInner_verified
    1 ADDR_HMAC_IPAD msgPtr msgLen ADDR_HMAC_INNER (Or.inr rfl)
    (by simp [ADDR_TAIL256, IO_BASE] at hMsgBase ⊢; omega) hMsgBound hMsgSmall
    (by simp [ADDR_TAIL256, ADDR_HMAC_INNER]) (by simp [ADDR_HMAC_INNER])
    mem2 (k0.map (· ^^^ 0x36#8)) msg hconst2
    (fun _ => ⟨by simp [ADDR_TAIL256, ADDR_HMAC_IPAD], by simp [ADDR_HMAC_IPAD],
      by simp [ADDR_HMAC_IPAD, SCRATCH_BASE, SCRATCH_LEN] at hscr_sz hmsz2 ⊢; omega,
      by simp [hk0_len], hrb_ip⟩)
    (fun h => by cases h) hmlen hmbytes2 (by omega)
    (by simp [ADDR_HMAC_INNER, SCRATCH_BASE, SCRATCH_LEN] at hscr_sz hmsz2 ⊢; omega)
  -- Step 4: Outer SHA-256(opad ++ inner) -> outPtr (64 bytes)
  have hrb_op3 : readBytes mem3 ADDR_HMAC_OPAD 64 = k0.map (· ^^^ 0x5c#8) := by
    rw [readBytes_frame2 hfr3 (Or.inr (by simp [ADDR_TAIL256, ADDR_HMAC_OPAD]))
          (Or.inl (by simp [ADDR_HMAC_OPAD, ADDR_HMAC_INNER]))]
    exact hrb_op
  obtain ⟨mem4, hcall_out, hmsz4, hfr4, hconst4, hsha_out⟩ := fnSha256CoreInner_verified
    1 ADDR_HMAC_OPAD ADDR_HMAC_INNER 32 outPtr (Or.inr rfl)
    (by simp [ADDR_TAIL256, ADDR_HMAC_INNER]) (by simp [ADDR_HMAC_INNER]) (by decide)
    (by simp [ADDR_TAIL256, IO_BASE] at hOutBase ⊢; omega) hOutBound
    mem3 (k0.map (· ^^^ 0x5c#8)) (Spec.sha256 (k0.map (· ^^^ 0x36#8) ++ msg)) hconst3
    (fun _ => ⟨by simp [ADDR_TAIL256, ADDR_HMAC_OPAD], by simp [ADDR_HMAC_OPAD],
      by simp [ADDR_HMAC_OPAD, SCRATCH_BASE, SCRATCH_LEN] at hscr_sz hmsz3 hmsz2 ⊢; omega,
      by simp [hk0_len], hrb_op3⟩)
    (fun h => by cases h) (sha256_len _) hsha_in
    (by simp [ADDR_HMAC_INNER, SCRATCH_BASE, SCRATCH_LEN] at hscr_sz hmsz3 hmsz2 ⊢; omega) (by omega)
  -- Step 5: zeroScratch
  obtain ⟨mem5, hzero5, hmsz5, hfr5, hscr5⟩ := steps_zeroScratch primitivesModule [] locs2 mem4 (by omega)
  have hstep34 : Steps primitivesModule { stack := [], locals := locs2, mem := mem2 }
      [u32 1, u32 ADDR_HMAC_IPAD, .localGet 2, .localGet 3, u32 ADDR_HMAC_INNER, .call FN_SHA256_CORE_INNER,
       u32 1, u32 ADDR_HMAC_OPAD, u32 ADDR_HMAC_INNER, u32 32, .localGet 4, .call FN_SHA256_CORE_INNER]
      .normal { stack := [], locals := locs2, mem := mem4 }
      (sha256CoreInnerTrace 1 ADDR_HMAC_IPAD msgPtr msgLen ADDR_HMAC_INNER ++
       sha256CoreInnerTrace 1 ADDR_HMAC_OPAD ADDR_HMAC_INNER 32 outPtr) := by
    have h3 : Steps primitivesModule { stack := [], locals := locs2, mem := mem2 }
        [u32 1, u32 ADDR_HMAC_IPAD, .localGet 2, .localGet 3, u32 ADDR_HMAC_INNER, .call FN_SHA256_CORE_INNER]
        .normal { stack := [], locals := locs2, mem := mem3 }
        (sha256CoreInnerTrace 1 ADDR_HMAC_IPAD msgPtr msgLen ADDR_HMAC_INNER) := by
      apply step_u32; apply step_u32; apply step_localGet hg2_2; apply step_localGet hg3_2; apply step_u32
      exact hcall_in [] locs2
    have h4 : Steps primitivesModule { stack := [], locals := locs2, mem := mem3 }
        [u32 1, u32 ADDR_HMAC_OPAD, u32 ADDR_HMAC_INNER, u32 32, .localGet 4, .call FN_SHA256_CORE_INNER]
        .normal { stack := [], locals := locs2, mem := mem4 }
        (sha256CoreInnerTrace 1 ADDR_HMAC_OPAD ADDR_HMAC_INNER 32 outPtr) := by
      apply step_u32; apply step_u32; apply step_u32; apply step_u32; apply step_localGet hg4_2
      exact hcall_out [] locs2
    simpa only [List.cons_append, List.nil_append] using steps_append h3 h4
  have hbody : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
      fnHmacSha256Core.body .normal { stack := [], locals := locs2, mem := mem5 }
      (hmacSha256CoreTrace keyPtr keyLen msgPtr msgLen outPtr) := by
    have h1 := steps_append h1a hsteps1b
    have h12 := steps_append h1 hsteps2
    have h1234 := steps_append h12 hstep34
    have h12345 := steps_append h1234 hzero5
    simpa only [fnHmacSha256Core, hmacSha256CoreTrace, List.append_assoc, List.cons_append, List.nil_append] using h12345
  have hruns : RunsExport primitivesModule "hmac_sha256_core"
      [.i32 (BitVec.ofNat 32 keyPtr), .i32 (BitVec.ofNat 32 keyLen),
       .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen),
       .i32 (BitVec.ofNat 32 outPtr)]
      mem [] mem5 (hmacSha256CoreTrace keyPtr keyLen msgPtr msgLen outPtr) :=
    runsExport_of_steps (st' := { stack := [], locals := locs2, mem := mem5 }) (rest := [])
      hmac256_export_lookup hmac_sha256_fn_lookup rfl (Or.inl rfl) hbody rfl rfl
  have hfr3s : MemEqOutside mem2 mem3 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) :=
    memEqOutside2_both_in hfr3 (by simp [SCRATCH_BASE, ADDR_ST256])
      (by simp [SCRATCH_BASE, SCRATCH_LEN, ADDR_TAIL256])
      (by simp [SCRATCH_BASE, ADDR_HMAC_INNER]) (by simp [SCRATCH_BASE, SCRATCH_LEN, ADDR_HMAC_INNER])
  have hfr_to3 : MemEqOutside mem mem3 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) :=
    memEqOutside_trans hfr_to2 hfr3s
  have hfr4s : MemEqOutside2 mem3 mem4 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + 32) :=
    memEqOutside2_mono hfr4 (by simp [SCRATCH_BASE, ADDR_ST256]) (by simp [SCRATCH_BASE, SCRATCH_LEN, ADDR_TAIL256])
      (Nat.le_refl _) (Nat.le_refl _)
  have hfr_to4 : MemEqOutside2 mem mem4 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + 32) :=
    ⟨by omega, fun i ho1 ho2 hi1 hi2 => (hfr_to3.eq_out i ho1 hi1 (by omega)).trans
      (hfr4s.eq_out i ho1 ho2 (by omega) hi2)⟩
  have hfrAll : MemEqOutside2 mem mem5 SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + 32) :=
    memEqOutside2_union_right hfr_to4 hfr5 (Nat.le_refl _) (Nat.le_refl _)
  have hconst5 : ConstantsOK mem5 :=
    ConstantsOK.preserve hconst4 hfr5 (Nat.le_refl SCRATCH_BASE)
  have hhmac : readBytes mem5 outPtr 32 = Spec.hmacSha256 key msg := by
    rw [readBytes_frame hfr5 (Or.inr (by simp [SCRATCH_BASE, SCRATCH_LEN, IO_BASE] at hOutBase ⊢; omega))]
    simpa [Spec.hmacSha256, k, k0] using hsha_out
  exact ⟨mem5, hruns, by omega, hfrAll, hconst5, hscr5, hhmac⟩

theorem hmac_sha256_core_verified (keyPtr keyLen msgPtr msgLen outPtr : Nat)
    (hKeyBase : IO_BASE ≤ keyPtr)
    (hMsgBase : IO_BASE ≤ msgPtr)
    (hOutBase : IO_BASE ≤ outPtr)
    (hKeyBound : keyPtr + keyLen < 2 ^ 32)
    (hMsgBound : msgPtr + msgLen < 2 ^ 32)
    (hOutBound : outPtr + 32 < 2 ^ 32)
    (hKeySmall : keyLen < 2 ^ 30)
    (hMsgSmall : msgLen < 2 ^ 30) :
    ∃ tr : List WasmLeak,
      ∀ (mem : Mem) (key msg : Bytes),
        ConstantsOK mem →
        keyPtr + keyLen ≤ mem.size →
        msgPtr + msgLen ≤ mem.size →
        outPtr + 32 ≤ mem.size →
        key.length = keyLen →
        msg.length = msgLen →
        readBytes mem keyPtr keyLen = key →
        readBytes mem msgPtr msgLen = msg →
        ∃ mem',
          RunsExport primitivesModule "hmac_sha256_core"
            [.i32 (BitVec.ofNat 32 keyPtr), .i32 (BitVec.ofNat 32 keyLen),
             .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msgLen),
             .i32 (BitVec.ofNat 32 outPtr)]
            mem [] mem' tr ∧
          mem'.size = mem.size ∧
          MemEqOutside2 mem mem' SCRATCH_BASE (SCRATCH_BASE + SCRATCH_LEN) outPtr (outPtr + 32) ∧
          ConstantsOK mem' ∧
          ScratchZero mem' ∧
          readBytes mem' outPtr 32 = Spec.hmacSha256 key msg :=
  ⟨hmacSha256CoreTrace keyPtr keyLen msgPtr msgLen outPtr,
   hmac_sha256_core_verified_explicit keyPtr keyLen msgPtr msgLen outPtr
     hKeyBase hMsgBase hOutBase hKeyBound hMsgBound hOutBound hKeySmall hMsgSmall⟩



/-! ## 7. bytes_equal_core Export Verification -/

def bytesEqualCoreTrace (aPtr aLen bPtr bLen : Nat) : List WasmLeak :=
  if aLen ≠ bLen then
    [.br true]
  else
    .br false :: wasmForTrace aLen (fun k => [.load (aPtr + k) 1, .load (bPtr + k) 1])

private theorem bv32_or_xor_zeroExtend_eq_zero (d : BitVec 32) (x y : BitVec 8) :
    (d ||| (x.zeroExtend 32 ^^^ y.zeroExtend 32)) = 0#32 ↔ d = 0#32 ∧ x = y := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbit
      simp [BitVec.getLsbD_zero, hbit.1]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.zeroExtend_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, Bool.or_eq_false_iff,
        show i < 32 by omega, decide_true, Bool.true_and] at hbit
      cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
  · rintro ⟨rfl, rfl⟩
    simp

private theorem bytes_equal_init_locals (aPtr aLen bPtr bLen : Nat) :
    ([Val.i32 (BitVec.ofNat 32 aPtr),
      Val.i32 (BitVec.ofNat 32 aLen),
      Val.i32 (BitVec.ofNat 32 bPtr),
      Val.i32 (BitVec.ofNat 32 bLen)] ++ fnBytesEqualCore.locals.map defaultVal).toArray =
    #[.i32 (BitVec.ofNat 32 aPtr),
      .i32 (BitVec.ofNat 32 aLen),
      .i32 (BitVec.ofNat 32 bPtr),
      .i32 (BitVec.ofNat 32 bLen),
      .i32 0#32, .i32 0#32] := rfl

theorem bytes_equal_core_verified
    (aPtr aLen bPtr bLen : Nat)
    (hABound : aPtr + aLen < 2 ^ 32)
    (hBBound : bPtr + bLen < 2 ^ 32) :
    ∃ tr, ∀ (mem : Mem) (a b : Bytes),
      a.length = aLen →
      b.length = bLen →
      readBytes mem aPtr aLen = a →
      readBytes mem bPtr bLen = b →
      aPtr + aLen ≤ mem.size →
      bPtr + bLen ≤ mem.size →
      RunsExport primitivesModule "bytes_equal_core"
        [.i32 (BitVec.ofNat 32 aPtr), .i32 (BitVec.ofNat 32 aLen),
         .i32 (BitVec.ofNat 32 bPtr), .i32 (BitVec.ofNat 32 bLen)]
        mem [.i32 (if a == b then 1#32 else 0#32)] mem tr := by
  refine ⟨bytesEqualCoreTrace aPtr aLen bPtr bLen, ?_⟩
  intro mem a b halen hblen habytes hbbytes hamem hbmem
  let initLocs : Array Val :=
    #[.i32 (BitVec.ofNat 32 aPtr), .i32 (BitVec.ofNat 32 aLen),
      .i32 (BitVec.ofNat 32 bPtr), .i32 (BitVec.ofNat 32 bLen),
      .i32 0#32, .i32 0#32]
  have hinit : ([Val.i32 (BitVec.ofNat 32 aPtr), Val.i32 (BitVec.ofNat 32 aLen),
      Val.i32 (BitVec.ofNat 32 bPtr), Val.i32 (BitVec.ofNat 32 bLen)] ++
      fnBytesEqualCore.locals.map defaultVal).toArray = initLocs :=
    bytes_equal_init_locals aPtr aLen bPtr bLen
  by_cases hlenEq : aLen = bLen
  · have hneq_false : (BitVec.ofNat 32 aLen != BitVec.ofNat 32 bLen) = false := by
      simp [hlenEq]
    have hpref : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
        [.localGet 1, .localGet 3, .i32Ne, .ifElse [u32 0, .ret] [], u32 0, .localSet 5]
        .normal { stack := [], locals := initLocs.set! 5 (.i32 0#32), mem := mem }
        [.br false] := by
      apply step_localGet (by rfl)
      apply step_localGet (by rfl)
      apply step_i32Ne
      rw [hneq_false]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hif : Steps primitivesModule
          { stack := [.i32 0#32], locals := initLocs, mem := mem }
          [.ifElse [u32 0, .ret] []]
          .normal { stack := [], locals := initLocs, mem := mem } [.br false] :=
        steps_if_false_normal (steps_nil _ _)
      have hset : Steps primitivesModule
          { stack := [], locals := initLocs, mem := mem }
          [u32 0, .localSet 5]
          .normal { stack := [], locals := initLocs.set! 5 (.i32 0#32), mem := mem } [] := by
        apply step_u32
        apply step_localSet (by show 5 < 6; omega)
        exact steps_nil _ _
      exact steps_append_right0 hif hset
    let P : Nat → Array Val → Mem → Prop := fun k locs m =>
      m = mem ∧
      locs.size = 6 ∧
      locs[0]? = some (.i32 (BitVec.ofNat 32 aPtr)) ∧
      locs[1]? = some (.i32 (BitVec.ofNat 32 aLen)) ∧
      locs[2]? = some (.i32 (BitVec.ofNat 32 bPtr)) ∧
      ∃ diff : BitVec 32, locs[5]? = some (.i32 diff) ∧
        (diff = 0#32 ↔ ∀ j < k, a[j]! = b[j]!)
    obtain ⟨locsLoop, memLoop, hloop, _, _, hPLoop⟩ := steps_wasmFor_explicit
      (mod := primitivesModule) (idx := 4) (bound := [.localGet 1])
      (body := [.localGet 5,
                .localGet 0, .localGet 4, .i32Add, .i32Load8U 0,
                .localGet 2, .localGet 4, .i32Add, .i32Load8U 0, .i32Xor,
                .i32Or, .localSet 5])
      (n := aLen) (nLocals := 6) (stk := []) (locs := initLocs.set! 5 (.i32 0#32)) (mem := mem)
      (by omega) (by decide)
      (fun k => [.load (aPtr + k) 1, .load (bPtr + k) 1]) P
      (fun k hk locs m hP hlsz => by
        rcases hP with ⟨_, _, _, hg1, _, _⟩
        exact step_localGet hg1 (steps_nil _ _))
      (fun k hk locs m hP hlsz hl4 => by
        rcases hP with ⟨hm, _, hg0, hg1, hg2, diff, hg5, hdiff⟩
        subst m
        have ha_ld : memLoad8 mem (aPtr + k) = .ok a[k]! := by
          have h1 := memLoad8_of_readBytes (m := mem) (src := aPtr) (bs := a) (i := k)
            (by omega) (by simpa [halen] using habytes) (by omega)
          rw [getElem!_pos a k (by omega)]; exact h1
        have hb_ld : memLoad8 mem (bPtr + k) = .ok b[k]! := by
          have h1 := memLoad8_of_readBytes (m := mem) (src := bPtr) (bs := b) (i := k)
            (by omega) (by simpa [hblen] using hbbytes) (by omega)
          rw [getElem!_pos b k (by omega)]; exact h1
        let diff' : BitVec 32 := diff ||| (a[k]!.zeroExtend 32 ^^^ b[k]!.zeroExtend 32)
        have hstep : Steps primitivesModule { stack := [], locals := locs, mem := mem }
            [.localGet 5,
             .localGet 0, .localGet 4, .i32Add, .i32Load8U 0,
             .localGet 2, .localGet 4, .i32Add, .i32Load8U 0, .i32Xor,
             .i32Or, .localSet 5]
            .normal { stack := [], locals := locs.set! 5 (.i32 diff'), mem := mem }
            [.load (aPtr + k) 1, .load (bPtr + k) 1] := by
          apply step_localGet hg5
          apply step_localGet hg0
          apply step_localGet hl4
          apply step_i32Add
          rw [bv32_add]
          apply step_i32Load8U0 (by omega) ha_ld
          apply step_localGet hg2
          apply step_localGet hl4
          apply step_i32Add
          rw [bv32_add]
          apply step_i32Load8U0 (by omega) hb_ld
          apply step_i32Xor
          apply step_i32Or
          apply step_localSet (by omega)
          exact steps_nil _ _
        refine ⟨locs.set! 5 (.i32 diff'), mem, hstep, by simp [hlsz],
          (getElem?_set!_ne (a := locs) (i := 5) (j := 4) (by decide)).trans hl4,
          rfl, by simp [hlsz],
          by rw [getElem?_set!_ne (i := 4) (j := 0) (by decide), getElem?_set!_ne (i := 5) (j := 0) (by decide)]; exact hg0,
          by rw [getElem?_set!_ne (i := 4) (j := 1) (by decide), getElem?_set!_ne (i := 5) (j := 1) (by decide)]; exact hg1,
          by rw [getElem?_set!_ne (i := 4) (j := 2) (by decide), getElem?_set!_ne (i := 5) (j := 2) (by decide)]; exact hg2,
          diff', by rw [getElem?_set!_ne (i := 4) (j := 5) (by decide), getElem?_set!_eq (by omega)], ?_⟩
        rw [bv32_or_xor_zeroExtend_eq_zero, hdiff]
        constructor
        · rintro ⟨hall, hcur⟩ j hj
          by_cases hjk : j < k
          · exact hall j hjk
          · have hjeq : j = k := by omega
            subst hjeq; exact hcur
        · intro hall
          exact ⟨fun j hj => hall j (by omega), hall k (by omega)⟩)
      (by simp [initLocs])
      ⟨rfl, by simp [initLocs],
       (getElem?_set!_ne (a := initLocs) (i := 5) (j := 0) (by decide)),
       (getElem?_set!_ne (a := initLocs) (i := 5) (j := 1) (by decide)),
       (getElem?_set!_ne (a := initLocs) (i := 5) (j := 2) (by decide)),
       0#32, getElem?_set!_eq (a := initLocs) (i := 5) (by show 5 < 6; omega), by simp⟩
    rcases hPLoop with ⟨hmLoop, _, _, _, _, diff, hg5, hdiff⟩
    subst memLoop
    have hfin : Steps primitivesModule { stack := [], locals := locsLoop, mem := mem }
        [.localGet 5, .i32Eqz]
        .normal { stack := [.i32 (if diff == 0#32 then 1#32 else 0#32)], locals := locsLoop, mem := mem } [] := by
      apply step_localGet hg5
      apply step_i32Eqz
      exact steps_nil _ _
    have hbody : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
        fnBytesEqualCore.body .normal
        { stack := [.i32 (if diff == 0#32 then 1#32 else 0#32)], locals := locsLoop, mem := mem }
        (bytesEqualCoreTrace aPtr aLen bPtr bLen) := by
      have htr : bytesEqualCoreTrace aPtr aLen bPtr bLen =
          [.br false] ++ wasmForTrace aLen (fun k => [.load (aPtr + k) 1, .load (bPtr + k) 1]) := by
        simp [bytesEqualCoreTrace, hlenEq]
      rw [htr]
      unfold fnBytesEqualCore
      dsimp only
      exact steps_append_right0 (steps_append hpref hloop) hfin
    have heq_iff : (diff == 0#32) = (a == b) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, beq_iff_eq, hdiff]
      constructor
      · intro hall
        apply List.ext_getElem (by omega)
        intro j h1 h2
        have hj := hall j (by omega)
        rwa [getElem!_pos a j h1, getElem!_pos b j h2] at hj
      · rintro rfl j hj
        rfl
    have hrun := runsExport_of_steps bytes_equal_export_lookup bytes_equal_fn_lookup rfl
      (Or.inl rfl) (by rw [hinit]; exact hbody) (by rfl) (by rfl)
    simpa [heq_iff] using hrun
  · have hneq_true : (BitVec.ofNat 32 aLen != BitVec.ofNat 32 bLen) = true := by
      apply bne_iff_ne.mpr
      intro h
      have h1 := congrArg BitVec.toNat h
      rw [bv32_toNat_lt (by omega), bv32_toNat_lt (by omega)] at h1
      exact hlenEq h1
    have hret : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
        [.localGet 1, .localGet 3, .i32Ne, .ifElse [u32 0, .ret] []]
        .returning { stack := [.i32 0#32], locals := initLocs, mem := mem } [.br true] := by
      apply step_localGet (by rfl)
      apply step_localGet (by rfl)
      apply step_i32Ne
      rw [hneq_true]; simp only [↓reduceIte]
      apply steps_if_true_ret (by decide)
      apply step_u32
      exact step_return
    have hbody : Steps primitivesModule { stack := [], locals := initLocs, mem := mem }
        fnBytesEqualCore.body .returning
        { stack := [.i32 0#32], locals := initLocs, mem := mem }
        (bytesEqualCoreTrace aPtr aLen bPtr bLen) := by
      have htr : bytesEqualCoreTrace aPtr aLen bPtr bLen = [.br true] := by
        simp [bytesEqualCoreTrace, hlenEq]
      rw [htr]
      unfold fnBytesEqualCore
      dsimp only
      have hsplit :
          ([.localGet 1, .localGet 3, .i32Ne, .ifElse [u32 0, .ret] [], u32 0, .localSet 5] ++
            wasmFor 4 [.localGet 1] [
              .localGet 5,
              .localGet 0, .localGet 4, .i32Add, .i32Load8U 0,
              .localGet 2, .localGet 4, .i32Add, .i32Load8U 0, .i32Xor,
              .i32Or, .localSet 5] ++
            [.localGet 5, .i32Eqz]) =
          [.localGet 1, .localGet 3, .i32Ne, .ifElse [u32 0, .ret] []] ++
          ([u32 0, .localSet 5] ++
            wasmFor 4 [.localGet 1] [
              .localGet 5,
              .localGet 0, .localGet 4, .i32Add, .i32Load8U 0,
              .localGet 2, .localGet 4, .i32Add, .i32Load8U 0, .i32Xor,
              .i32Or, .localSet 5] ++
            [.localGet 5, .i32Eqz]) := rfl
      rw [hsplit]
      exact steps_append_abort (by decide) hret
    have hab_false : (a == b) = false := by
      apply beq_false_of_ne
      intro h
      exact hlenEq (by rw [← halen, ← hblen, h])
    have hrun := runsExport_of_steps bytes_equal_export_lookup bytes_equal_fn_lookup rfl
      (Or.inr rfl) (by rw [hinit]; exact hbody) (by rfl) (by rfl)
    simpa [hab_false] using hrun

end Wasm.ProofSha256
