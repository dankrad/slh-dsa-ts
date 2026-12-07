import Wasm.Host
import Wasm.ProofSha256
import Wasm.ProofSha512
import Wasm.ProofShake256

/-!
# End-to-End Wasm Host Primitive Proofs (Wasm.ProofPrimitives)

Connects the host-side memory layout and invocation ABI (Wasm.Host.eval*Host)
directly to the 6 verified WebAssembly exports (sha256_core, sha512_core,
shake256_core, hmac_sha256_core, hmac_sha512_core, bytes_equal_core),
discharging all memory sizing, constant-table initialization, buffer disjointness,
and read-back obligations with zero axioms beyond the standard Lean kernel.
-/

namespace Wasm.ProofPrimitives

open Wasm Wasm.Rules Wasm.PrimitivesModule Wasm.Host

private theorem readBytes_writeBytes (m : Mem) (dst : Nat) (bs : Spec.Bytes)
    (h : dst + bs.length ≤ m.size) :
    readBytes (writeBytes m dst bs) dst bs.length = bs :=
  readBytes_eq_of_memLoad8 (writeBytes_props m dst bs h).2.2

private theorem writeBytes_size (m : Mem) (dst : Nat) (bs : Spec.Bytes)
    (h : dst + bs.length ≤ m.size) :
    (writeBytes m dst bs).size = m.size :=
  (writeBytes_props m dst bs h).1

private theorem constantsOK_writeBytes (m : Mem) (dst : Nat) (bs : Spec.Bytes)
    (hc : ConstantsOK m) (hd : IO_BASE ≤ dst) (h : dst + bs.length ≤ m.size) :
    ConstantsOK (writeBytes m dst bs) :=
  hc.preserve (writeBytes_props m dst bs h).2.1 (by simp [SCRATCH_BASE, IO_BASE] at hd ⊢; omega)

private theorem initMem_pagesFor_ge_one (endOff : Nat) : 1 ≤ pagesFor endOff :=
  Nat.le_trans (by decide : 1 ≤ primitivesModule.minPages) (pagesFor_ge_min endOff)

private theorem initMem_pagesFor_size (endOff : Nat) :
    (initMem primitivesModule (pagesFor endOff)).size = pagesFor endOff * PAGE_SIZE := by
  simpa [PAGE_SIZE] using initMem_size (pagesFor endOff) (initMem_pagesFor_ge_one endOff)

private theorem initMem_pagesFor_le (endOff : Nat) :
    endOff ≤ (initMem primitivesModule (pagesFor endOff)).size := by
  rw [initMem_pagesFor_size]
  exact pagesFor_bytes_ge endOff

private theorem initMem_pagesFor_constantsOK (endOff : Nat) :
    ConstantsOK (initMem primitivesModule (pagesFor endOff)) :=
  initMem_constantsOK (pagesFor endOff) (initMem_pagesFor_ge_one endOff)

theorem wasmSha256_verified (msg : Spec.Bytes) (hm : msg.length ≤ 2 ^ 29) :
    ∃ fuel, evalSha256Host fuel msg = .ok (Spec.sha256 msg) := by
  let msgPtr := IO_BASE
  let outPtr := IO_BASE + msg.length
  let endOff := outPtr + 32
  have hEnd : ¬(endOff > MAX_IO_END) := by
    simp only [endOff, outPtr, IO_BASE, MAX_IO_END]; omega
  let mBase := initMem primitivesModule (pagesFor endOff)
  have hBaseSz : endOff ≤ mBase.size := initMem_pagesFor_le endOff
  have hMsgFit : msgPtr + msg.length ≤ mBase.size := by simp only [msgPtr, outPtr, endOff] at hBaseSz ⊢; omega
  let mem0 := writeBytes mBase msgPtr msg
  have hSz0 : mem0.size = mBase.size := writeBytes_size mBase msgPtr msg hMsgFit
  have hConst0 : ConstantsOK mem0 :=
    constantsOK_writeBytes mBase msgPtr msg (initMem_pagesFor_constantsOK endOff) (Nat.le_refl _) hMsgFit
  have hRead0 : readBytes mem0 msgPtr msg.length = msg := readBytes_writeBytes mBase msgPtr msg hMsgFit
  obtain ⟨tr, hAll⟩ := Wasm.ProofSha256.sha256_core_verified msgPtr msg.length outPtr
    (Nat.le_refl _) (Nat.le_add_right _ _)
    (by simp only [msgPtr, IO_BASE]; omega) (by simp only [outPtr, IO_BASE]; omega) (by omega)
  obtain ⟨mem', ⟨fuel, heval⟩, _, _, _, _, hOut⟩ :=
    hAll mem0 msg hConst0 (by omega) (by simp only [outPtr, endOff] at hBaseSz ⊢; omega) rfl hRead0
  refine ⟨fuel, ?_⟩
  unfold evalSha256Host
  dsimp only
  split; · exact absurd ‹_› hEnd
  change (match evalExport primitivesModule fuel "sha256_core"
      [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msg.length),
       .i32 (BitVec.ofNat 32 outPtr)] mem0 with
    | Except.ok (_, mem', _) => Except.ok (readBytes mem' outPtr 32)
    | Except.error e => Except.error e) = Except.ok (Spec.sha256 msg)
  rw [heval]
  exact congrArg Except.ok hOut

theorem wasmSha512_verified (msg : Spec.Bytes) (hm : msg.length ≤ 2 ^ 29) :
    ∃ fuel, evalSha512Host fuel msg = .ok (Spec.sha512 msg) := by
  let msgPtr := IO_BASE
  let outPtr := IO_BASE + msg.length
  let endOff := outPtr + 64
  have hEnd : ¬(endOff > MAX_IO_END) := by
    simp only [endOff, outPtr, IO_BASE, MAX_IO_END]; omega
  let mBase := initMem primitivesModule (pagesFor endOff)
  have hBaseSz : endOff ≤ mBase.size := initMem_pagesFor_le endOff
  have hMsgFit : msgPtr + msg.length ≤ mBase.size := by simp only [msgPtr, outPtr, endOff] at hBaseSz ⊢; omega
  let mem0 := writeBytes mBase msgPtr msg
  have hSz0 : mem0.size = mBase.size := writeBytes_size mBase msgPtr msg hMsgFit
  have hConst0 : ConstantsOK mem0 :=
    constantsOK_writeBytes mBase msgPtr msg (initMem_pagesFor_constantsOK endOff) (Nat.le_refl _) hMsgFit
  have hRead0 : readBytes mem0 msgPtr msg.length = msg := readBytes_writeBytes mBase msgPtr msg hMsgFit
  obtain ⟨tr, hAll⟩ := Wasm.ProofSha512.sha512_core_verified msgPtr msg.length outPtr
    (Nat.le_refl _) (Nat.le_add_right _ _)
    (by simp only [msgPtr, IO_BASE]; omega) (by simp only [outPtr, IO_BASE]; omega) (by omega)
  obtain ⟨mem', ⟨fuel, heval⟩, _, _, _, _, hOut⟩ :=
    hAll mem0 msg hConst0 (by omega) (by simp only [outPtr, endOff] at hBaseSz ⊢; omega) rfl hRead0
  refine ⟨fuel, ?_⟩
  unfold evalSha512Host
  dsimp only
  split; · exact absurd ‹_› hEnd
  change (match evalExport primitivesModule fuel "sha512_core"
      [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msg.length),
       .i32 (BitVec.ofNat 32 outPtr)] mem0 with
    | Except.ok (_, mem', _) => Except.ok (readBytes mem' outPtr 64)
    | Except.error e => Except.error e) = Except.ok (Spec.sha512 msg)
  rw [heval]
  exact congrArg Except.ok hOut

theorem wasmShake256_verified (msg : Spec.Bytes) (outLen : Nat)
    (hm : msg.length ≤ 2 ^ 28) (ho : outLen ≤ 2 ^ 28) :
    ∃ fuel, evalShake256Host fuel msg outLen = .ok (Spec.shake256 msg outLen) := by
  let msgPtr := IO_BASE
  let outPtr := IO_BASE + msg.length
  let endOff := outPtr + outLen
  have hEnd : ¬(endOff > MAX_IO_END) := by
    simp only [endOff, outPtr, IO_BASE, MAX_IO_END]; omega
  let mBase := initMem primitivesModule (pagesFor endOff)
  have hBaseSz : endOff ≤ mBase.size := initMem_pagesFor_le endOff
  have hMsgFit : msgPtr + msg.length ≤ mBase.size := by simp only [msgPtr, outPtr, endOff] at hBaseSz ⊢; omega
  let mem0 := writeBytes mBase msgPtr msg
  have hSz0 : mem0.size = mBase.size := writeBytes_size mBase msgPtr msg hMsgFit
  have hConst0 : ConstantsOK mem0 :=
    constantsOK_writeBytes mBase msgPtr msg (initMem_pagesFor_constantsOK endOff) (Nat.le_refl _) hMsgFit
  have hRead0 : readBytes mem0 msgPtr msg.length = msg := readBytes_writeBytes mBase msgPtr msg hMsgFit
  obtain ⟨tr, hAll⟩ := Wasm.ProofShake256.shake256_core_verified msgPtr msg.length outPtr outLen
    (Nat.le_refl _) (Nat.le_add_right _ _)
    (by simp only [msgPtr, IO_BASE]; omega) (by simp only [outPtr, IO_BASE]; omega)
    (by omega) (by omega)
  obtain ⟨mem', ⟨fuel, heval⟩, _, _, _, _, hOut⟩ :=
    hAll mem0 msg hConst0 (by omega) (by simp only [outPtr, endOff] at hBaseSz ⊢; omega) rfl hRead0
  refine ⟨fuel, ?_⟩
  unfold evalShake256Host
  dsimp only
  split; · exact absurd ‹_› hEnd
  change (match evalExport primitivesModule fuel "shake256_core"
      [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msg.length),
       .i32 (BitVec.ofNat 32 outPtr), .i32 (BitVec.ofNat 32 outLen)] mem0 with
    | Except.ok (_, mem', _) => Except.ok (readBytes mem' outPtr outLen)
    | Except.error e => Except.error e) = Except.ok (Spec.shake256 msg outLen)
  rw [heval]
  exact congrArg Except.ok hOut

theorem wasmHmacSha256_verified (key msg : Spec.Bytes)
    (hk : key.length ≤ 2 ^ 28) (hm : msg.length ≤ 2 ^ 28) :
    ∃ fuel, evalHmacSha256Host fuel key msg = .ok (Spec.hmacSha256 key msg) := by
  let keyPtr := IO_BASE
  let msgPtr := keyPtr + key.length
  let outPtr := msgPtr + msg.length
  let endOff := outPtr + 32
  have hEnd : ¬(endOff > MAX_IO_END) := by
    simp only [endOff, outPtr, msgPtr, keyPtr, IO_BASE, MAX_IO_END]; omega
  let mBase := initMem primitivesModule (pagesFor endOff)
  have hBaseSz : endOff ≤ mBase.size := initMem_pagesFor_le endOff
  have hKeyFit : keyPtr + key.length ≤ mBase.size := by simp only [keyPtr, msgPtr, outPtr, endOff] at hBaseSz ⊢; omega
  let m1 := writeBytes mBase keyPtr key
  have hSz1 : m1.size = mBase.size := writeBytes_size mBase keyPtr key hKeyFit
  have hConst1 : ConstantsOK m1 :=
    constantsOK_writeBytes mBase keyPtr key (initMem_pagesFor_constantsOK endOff) (Nat.le_refl _) hKeyFit
  have hMsgFit : msgPtr + msg.length ≤ m1.size := by simp only [msgPtr, outPtr, endOff] at hBaseSz ⊢; omega
  let mem0 := writeBytes m1 msgPtr msg
  have hSz0 : mem0.size = mBase.size := (writeBytes_size m1 msgPtr msg hMsgFit).trans hSz1
  have hConst0 : ConstantsOK mem0 :=
    constantsOK_writeBytes m1 msgPtr msg hConst1 (Nat.le_add_right _ _) hMsgFit
  have hReadKey : readBytes mem0 keyPtr key.length = key := by
    rw [readBytes_frame (writeBytes_props m1 msgPtr msg hMsgFit).2.1 (Or.inl (Nat.le_refl _))]
    exact readBytes_writeBytes mBase keyPtr key hKeyFit
  have hReadMsg : readBytes mem0 msgPtr msg.length = msg := readBytes_writeBytes m1 msgPtr msg hMsgFit
  obtain ⟨tr, hAll⟩ := Wasm.ProofSha256.hmac_sha256_core_verified keyPtr key.length msgPtr msg.length outPtr
    (Nat.le_refl _) (Nat.le_add_right _ _) (by simp only [outPtr, msgPtr, keyPtr]; omega)
    (by simp only [keyPtr, IO_BASE]; omega) (by simp only [msgPtr, keyPtr, IO_BASE]; omega)
    (by simp only [outPtr, msgPtr, keyPtr, IO_BASE]; omega) (by omega) (by omega)
  obtain ⟨mem', ⟨fuel, heval⟩, _, _, _, _, hOut⟩ :=
    hAll mem0 key msg hConst0 (by omega) (by omega)
      (by simp only [outPtr, endOff] at hBaseSz ⊢; omega) rfl rfl hReadKey hReadMsg
  refine ⟨fuel, ?_⟩
  unfold evalHmacSha256Host
  dsimp only
  split; · exact absurd ‹_› hEnd
  change (match evalExport primitivesModule fuel "hmac_sha256_core"
      [.i32 (BitVec.ofNat 32 keyPtr), .i32 (BitVec.ofNat 32 key.length),
       .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msg.length),
       .i32 (BitVec.ofNat 32 outPtr)] mem0 with
    | Except.ok (_, mem', _) => Except.ok (readBytes mem' outPtr 32)
    | Except.error e => Except.error e) = Except.ok (Spec.hmacSha256 key msg)
  rw [heval]
  exact congrArg Except.ok hOut

theorem wasmHmacSha512_verified (key msg : Spec.Bytes)
    (hk : key.length ≤ 2 ^ 28) (hm : msg.length ≤ 2 ^ 28) :
    ∃ fuel, evalHmacSha512Host fuel key msg = .ok (Spec.hmacSha512 key msg) := by
  let keyPtr := IO_BASE
  let msgPtr := keyPtr + key.length
  let outPtr := msgPtr + msg.length
  let endOff := outPtr + 64
  have hEnd : ¬(endOff > MAX_IO_END) := by
    simp only [endOff, outPtr, msgPtr, keyPtr, IO_BASE, MAX_IO_END]; omega
  let mBase := initMem primitivesModule (pagesFor endOff)
  have hBaseSz : endOff ≤ mBase.size := initMem_pagesFor_le endOff
  have hKeyFit : keyPtr + key.length ≤ mBase.size := by simp only [keyPtr, msgPtr, outPtr, endOff] at hBaseSz ⊢; omega
  let m1 := writeBytes mBase keyPtr key
  have hSz1 : m1.size = mBase.size := writeBytes_size mBase keyPtr key hKeyFit
  have hConst1 : ConstantsOK m1 :=
    constantsOK_writeBytes mBase keyPtr key (initMem_pagesFor_constantsOK endOff) (Nat.le_refl _) hKeyFit
  have hMsgFit : msgPtr + msg.length ≤ m1.size := by simp only [msgPtr, outPtr, endOff] at hBaseSz ⊢; omega
  let mem0 := writeBytes m1 msgPtr msg
  have hSz0 : mem0.size = mBase.size := (writeBytes_size m1 msgPtr msg hMsgFit).trans hSz1
  have hConst0 : ConstantsOK mem0 :=
    constantsOK_writeBytes m1 msgPtr msg hConst1 (Nat.le_add_right _ _) hMsgFit
  have hReadKey : readBytes mem0 keyPtr key.length = key := by
    rw [readBytes_frame (writeBytes_props m1 msgPtr msg hMsgFit).2.1 (Or.inl (Nat.le_refl _))]
    exact readBytes_writeBytes mBase keyPtr key hKeyFit
  have hReadMsg : readBytes mem0 msgPtr msg.length = msg := readBytes_writeBytes m1 msgPtr msg hMsgFit
  obtain ⟨tr, hAll⟩ := Wasm.ProofSha512.hmac_sha512_core_verified keyPtr key.length msgPtr msg.length outPtr
    (Nat.le_refl _) (Nat.le_add_right _ _) (by simp only [outPtr, msgPtr, keyPtr]; omega)
    (by simp only [keyPtr, IO_BASE]; omega) (by simp only [msgPtr, keyPtr, IO_BASE]; omega)
    (by simp only [outPtr, msgPtr, keyPtr, IO_BASE]; omega) (by omega) (by omega)
  obtain ⟨mem', ⟨fuel, heval⟩, _, _, _, _, hOut⟩ :=
    hAll mem0 key msg hConst0 (by omega) (by omega)
      (by simp only [outPtr, endOff] at hBaseSz ⊢; omega) rfl rfl hReadKey hReadMsg
  refine ⟨fuel, ?_⟩
  unfold evalHmacSha512Host
  dsimp only
  split; · exact absurd ‹_› hEnd
  change (match evalExport primitivesModule fuel "hmac_sha512_core"
      [.i32 (BitVec.ofNat 32 keyPtr), .i32 (BitVec.ofNat 32 key.length),
       .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msg.length),
       .i32 (BitVec.ofNat 32 outPtr)] mem0 with
    | Except.ok (_, mem', _) => Except.ok (readBytes mem' outPtr 64)
    | Except.error e => Except.error e) = Except.ok (Spec.hmacSha512 key msg)
  rw [heval]
  exact congrArg Except.ok hOut

theorem wasmBytesEqual_verified (a b : Spec.Bytes)
    (ha : a.length ≤ 2 ^ 28) (hb : b.length ≤ 2 ^ 28) :
    ∃ fuel, evalBytesEqualHost fuel a b = .ok (a == b) := by
  let aPtr := IO_BASE
  let bPtr := aPtr + a.length
  let endOff := bPtr + b.length
  have hEnd : ¬(endOff > MAX_IO_END) := by
    simp only [endOff, bPtr, aPtr, IO_BASE, MAX_IO_END]; omega
  let mBase := initMem primitivesModule (pagesFor endOff)
  have hBaseSz : endOff ≤ mBase.size := initMem_pagesFor_le endOff
  have hAFit : aPtr + a.length ≤ mBase.size := by simp only [aPtr, bPtr, endOff] at hBaseSz ⊢; omega
  let m1 := writeBytes mBase aPtr a
  have hSz1 : m1.size = mBase.size := writeBytes_size mBase aPtr a hAFit
  have hBFit : bPtr + b.length ≤ m1.size := by simp only [bPtr, endOff] at hBaseSz ⊢; omega
  let mem0 := writeBytes m1 bPtr b
  have hSz0 : mem0.size = mBase.size := (writeBytes_size m1 bPtr b hBFit).trans hSz1
  have hReadA : readBytes mem0 aPtr a.length = a := by
    rw [readBytes_frame (writeBytes_props m1 bPtr b hBFit).2.1 (Or.inl (Nat.le_refl _))]
    exact readBytes_writeBytes mBase aPtr a hAFit
  have hReadB : readBytes mem0 bPtr b.length = b := readBytes_writeBytes m1 bPtr b hBFit
  obtain ⟨tr, hAll⟩ := Wasm.ProofSha256.bytes_equal_core_verified aPtr a.length bPtr b.length
    (by simp only [aPtr, IO_BASE]; omega) (by simp only [bPtr, aPtr, IO_BASE]; omega)
  obtain ⟨fuel, heval⟩ := hAll mem0 a b rfl rfl hReadA hReadB (by omega) (by omega)
  refine ⟨fuel, ?_⟩
  unfold evalBytesEqualHost
  dsimp only
  split; · exact absurd ‹_› hEnd
  change (match evalExport primitivesModule fuel "bytes_equal_core"
      [.i32 (BitVec.ofNat 32 aPtr), .i32 (BitVec.ofNat 32 a.length),
       .i32 (BitVec.ofNat 32 bPtr), .i32 (BitVec.ofNat 32 b.length)] mem0 with
    | Except.ok ([.i32 r], _, _) => Except.ok (r == 1#32)
    | Except.ok _ => Except.error (.typeError "bytes_equal_core result")
    | Except.error e => Except.error e) = Except.ok (a == b)
  rw [heval]
  cases a == b <;> rfl

end Wasm.ProofPrimitives
