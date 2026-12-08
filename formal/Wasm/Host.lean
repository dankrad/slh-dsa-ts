import Wasm.Syntax
import Wasm.Eval
import Wasm.PrimitivesModule
import Wasm.Rules

/-!
# WebAssembly Host ABI Wrapper (`Wasm.Host`)

Models the exact host-side memory layout and invocation ABI of `src/primitives.ts`:
- Caller I/O starts at `IO_BASE = 65536` (page 1), leaving constants `[0..1241)` and
  Wasm-internal scratch `[4096..16384)` strictly disjoint from caller buffers.
- Linear memory is sized to `pagesFor endOffset = max primitivesModule.minPages ((endOffset + 65535) / 65536)`,
  matching `ensureCapacity(endOffset)` in `src/primitives.ts`.
- Each call copies input bytes into `[IO_BASE ..)`, invokes the corresponding export of
  `Wasm.PrimitivesModule.primitivesModule` via `Wasm.evalExport`, and reads the result bytes.
-/

namespace Wasm.Host

open Wasm
open Wasm.PrimitivesModule
open Wasm.Rules

def PAGE_SIZE  : Nat := 65536
def MAX_IO_END : Nat := 0x7fff0000

def pagesFor (endOffset : Nat) : Nat :=
  max primitivesModule.minPages ((endOffset + PAGE_SIZE - 1) / PAGE_SIZE)

theorem pagesFor_ge_min (endOffset : Nat) :
    primitivesModule.minPages ≤ pagesFor endOffset :=
  Nat.le_max_left _ _

theorem pagesFor_bytes_ge (endOffset : Nat) :
    endOffset ≤ pagesFor endOffset * PAGE_SIZE := by
  have h1 : (endOffset + PAGE_SIZE - 1) / PAGE_SIZE ≤ pagesFor endOffset :=
    Nat.le_max_right _ _
  have h2 : endOffset ≤ ((endOffset + PAGE_SIZE - 1) / PAGE_SIZE) * PAGE_SIZE := by
    simp only [PAGE_SIZE]; omega
  exact Nat.le_trans h2 (Nat.mul_le_mul_right PAGE_SIZE h1)

theorem evalExport_mono {mod : Module} {f1 f2 : Nat} {name : String} {args : List Val}
    {mem : Mem} {res : List Val} {mem' : Mem} {tr : List WasmLeak}
    (hle : f1 ≤ f2)
    (h : evalExport mod f1 name args mem = .ok (res, mem', tr)) :
    evalExport mod f2 name args mem = .ok (res, mem', tr) := by
  unfold evalExport at h ⊢
  cases hlu : lookupExport mod name with
  | none => rw [hlu] at h; cases h
  | some fIdx =>
    simp only [hlu] at h ⊢
    cases hfn : mod.funcs[fIdx]? with
    | none => rw [hfn] at h; cases h
    | some fn =>
      simp only [hfn] at h ⊢
      by_cases ht : (!checkArgTypes args fn.params) = true
      · simp only [ht, ↓reduceIte] at h; cases h
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h ⊢
        cases hi : evalInstrs mod f1 fn.body
            { stack := [], locals := (args ++ fn.locals.map defaultVal).toArray, mem := mem } with
        | error e => rw [hi] at h; cases h
        | ok triple =>
          simp only [hi] at h
          rw [evalInstrs_mono hle hi]
          exact h

def isWasmHostFn (name : String) : Bool :=
  name == "sha256Core" || name == "sha512Core" || name == "shake256Core" ||
  name == "hmacSha256Core" || name == "hmacSha512Core" || name == "bytesEqualCore"

def evalSha256Host (fuel : Nat) (msg : List (BitVec 8)) : Except WasmError (List (BitVec 8)) :=
  let msgPtr := IO_BASE
  let outPtr := msgPtr + msg.length
  let endOff := outPtr + 32
  if endOff > MAX_IO_END then .error (.outOfBounds endOff 0 MAX_IO_END)
  else
    let mem0 := writeBytes (initMem primitivesModule (pagesFor endOff)) msgPtr msg
    match evalExport primitivesModule fuel "sha256_core"
        [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msg.length),
         .i32 (BitVec.ofNat 32 outPtr)] mem0 with
    | .ok (_, mem', _) => .ok (readBytes mem' outPtr 32)
    | .error e => .error e

def evalSha512Host (fuel : Nat) (msg : List (BitVec 8)) : Except WasmError (List (BitVec 8)) :=
  let msgPtr := IO_BASE
  let outPtr := msgPtr + msg.length
  let endOff := outPtr + 64
  if endOff > MAX_IO_END then .error (.outOfBounds endOff 0 MAX_IO_END)
  else
    let mem0 := writeBytes (initMem primitivesModule (pagesFor endOff)) msgPtr msg
    match evalExport primitivesModule fuel "sha512_core"
        [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msg.length),
         .i32 (BitVec.ofNat 32 outPtr)] mem0 with
    | .ok (_, mem', _) => .ok (readBytes mem' outPtr 64)
    | .error e => .error e

def evalShake256Host (fuel : Nat) (msg : List (BitVec 8)) (outLen : Nat) :
    Except WasmError (List (BitVec 8)) :=
  let msgPtr := IO_BASE
  let outPtr := msgPtr + msg.length
  let endOff := outPtr + outLen
  if endOff > MAX_IO_END then .error (.outOfBounds endOff 0 MAX_IO_END)
  else
    let mem0 := writeBytes (initMem primitivesModule (pagesFor endOff)) msgPtr msg
    match evalExport primitivesModule fuel "shake256_core"
        [.i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msg.length),
         .i32 (BitVec.ofNat 32 outPtr), .i32 (BitVec.ofNat 32 outLen)] mem0 with
    | .ok (_, mem', _) => .ok (readBytes mem' outPtr outLen)
    | .error e => .error e

def evalHmacSha256Host (fuel : Nat) (key msg : List (BitVec 8)) :
    Except WasmError (List (BitVec 8)) :=
  let keyPtr := IO_BASE
  let msgPtr := keyPtr + key.length
  let outPtr := msgPtr + msg.length
  let endOff := outPtr + 32
  if endOff > MAX_IO_END then .error (.outOfBounds endOff 0 MAX_IO_END)
  else
    let mem0 := writeBytes (writeBytes (initMem primitivesModule (pagesFor endOff)) keyPtr key) msgPtr msg
    match evalExport primitivesModule fuel "hmac_sha256_core"
        [.i32 (BitVec.ofNat 32 keyPtr), .i32 (BitVec.ofNat 32 key.length),
         .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msg.length),
         .i32 (BitVec.ofNat 32 outPtr)] mem0 with
    | .ok (_, mem', _) => .ok (readBytes mem' outPtr 32)
    | .error e => .error e

def evalHmacSha512Host (fuel : Nat) (key msg : List (BitVec 8)) :
    Except WasmError (List (BitVec 8)) :=
  let keyPtr := IO_BASE
  let msgPtr := keyPtr + key.length
  let outPtr := msgPtr + msg.length
  let endOff := outPtr + 64
  if endOff > MAX_IO_END then .error (.outOfBounds endOff 0 MAX_IO_END)
  else
    let mem0 := writeBytes (writeBytes (initMem primitivesModule (pagesFor endOff)) keyPtr key) msgPtr msg
    match evalExport primitivesModule fuel "hmac_sha512_core"
        [.i32 (BitVec.ofNat 32 keyPtr), .i32 (BitVec.ofNat 32 key.length),
         .i32 (BitVec.ofNat 32 msgPtr), .i32 (BitVec.ofNat 32 msg.length),
         .i32 (BitVec.ofNat 32 outPtr)] mem0 with
    | .ok (_, mem', _) => .ok (readBytes mem' outPtr 64)
    | .error e => .error e

def evalBytesEqualHost (fuel : Nat) (a b : List (BitVec 8)) : Except WasmError Bool :=
  let aPtr := IO_BASE
  let bPtr := aPtr + a.length
  let endOff := bPtr + b.length
  if endOff > MAX_IO_END then .error (.outOfBounds endOff 0 MAX_IO_END)
  else
    let mem0 := writeBytes (writeBytes (initMem primitivesModule (pagesFor endOff)) aPtr a) bPtr b
    match evalExport primitivesModule fuel "bytes_equal_core"
        [.i32 (BitVec.ofNat 32 aPtr), .i32 (BitVec.ofNat 32 a.length),
         .i32 (BitVec.ofNat 32 bPtr), .i32 (BitVec.ofNat 32 b.length)] mem0 with
    | .ok ([.i32 r], _, _) => .ok (r == 1#32)
    | .ok _ => .error (.typeError "bytes_equal_core result")
    | .error e => .error e

theorem evalSha256Host_mono {f1 f2 msg out} (hle : f1 ≤ f2)
    (h : evalSha256Host f1 msg = .ok out) : evalSha256Host f2 msg = .ok out := by
  unfold evalSha256Host at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i hle'
    simp only [hle', ↓reduceIte]
    cases he : evalExport primitivesModule f1 "sha256_core"
        [.i32 (BitVec.ofNat 32 IO_BASE), .i32 (BitVec.ofNat 32 msg.length),
         .i32 (BitVec.ofNat 32 (IO_BASE + msg.length))]
        (writeBytes (initMem primitivesModule (pagesFor (IO_BASE + msg.length + 32))) IO_BASE msg) with
    | error e => rw [he] at h; cases h
    | ok v =>
      rcases v with ⟨res, mem', tr⟩
      rw [he] at h
      rw [evalExport_mono hle he]
      exact h

theorem evalSha512Host_mono {f1 f2 msg out} (hle : f1 ≤ f2)
    (h : evalSha512Host f1 msg = .ok out) : evalSha512Host f2 msg = .ok out := by
  unfold evalSha512Host at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i hle'
    simp only [hle', ↓reduceIte]
    cases he : evalExport primitivesModule f1 "sha512_core"
        [.i32 (BitVec.ofNat 32 IO_BASE), .i32 (BitVec.ofNat 32 msg.length),
         .i32 (BitVec.ofNat 32 (IO_BASE + msg.length))]
        (writeBytes (initMem primitivesModule (pagesFor (IO_BASE + msg.length + 64))) IO_BASE msg) with
    | error e => rw [he] at h; cases h
    | ok v =>
      rcases v with ⟨res, mem', tr⟩
      rw [he] at h
      rw [evalExport_mono hle he]
      exact h

theorem evalShake256Host_mono {f1 f2 msg outLen out} (hle : f1 ≤ f2)
    (h : evalShake256Host f1 msg outLen = .ok out) : evalShake256Host f2 msg outLen = .ok out := by
  unfold evalShake256Host at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i hle'
    simp only [hle', ↓reduceIte]
    cases he : evalExport primitivesModule f1 "shake256_core"
        [.i32 (BitVec.ofNat 32 IO_BASE), .i32 (BitVec.ofNat 32 msg.length),
         .i32 (BitVec.ofNat 32 (IO_BASE + msg.length)), .i32 (BitVec.ofNat 32 outLen)]
        (writeBytes (initMem primitivesModule (pagesFor (IO_BASE + msg.length + outLen))) IO_BASE msg) with
    | error e => rw [he] at h; cases h
    | ok v =>
      rcases v with ⟨res, mem', tr⟩
      rw [he] at h
      rw [evalExport_mono hle he]
      exact h

theorem evalHmacSha256Host_mono {f1 f2 key msg out} (hle : f1 ≤ f2)
    (h : evalHmacSha256Host f1 key msg = .ok out) : evalHmacSha256Host f2 key msg = .ok out := by
  unfold evalHmacSha256Host at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i hle'
    simp only [hle', ↓reduceIte]
    cases he : evalExport primitivesModule f1 "hmac_sha256_core"
        [.i32 (BitVec.ofNat 32 IO_BASE), .i32 (BitVec.ofNat 32 key.length),
         .i32 (BitVec.ofNat 32 (IO_BASE + key.length)), .i32 (BitVec.ofNat 32 msg.length),
         .i32 (BitVec.ofNat 32 (IO_BASE + key.length + msg.length))]
        (writeBytes (writeBytes (initMem primitivesModule (pagesFor (IO_BASE + key.length + msg.length + 32))) IO_BASE key) (IO_BASE + key.length) msg) with
    | error e => rw [he] at h; cases h
    | ok v =>
      rcases v with ⟨res, mem', tr⟩
      rw [he] at h
      rw [evalExport_mono hle he]
      exact h

theorem evalHmacSha512Host_mono {f1 f2 key msg out} (hle : f1 ≤ f2)
    (h : evalHmacSha512Host f1 key msg = .ok out) : evalHmacSha512Host f2 key msg = .ok out := by
  unfold evalHmacSha512Host at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i hle'
    simp only [hle', ↓reduceIte]
    cases he : evalExport primitivesModule f1 "hmac_sha512_core"
        [.i32 (BitVec.ofNat 32 IO_BASE), .i32 (BitVec.ofNat 32 key.length),
         .i32 (BitVec.ofNat 32 (IO_BASE + key.length)), .i32 (BitVec.ofNat 32 msg.length),
         .i32 (BitVec.ofNat 32 (IO_BASE + key.length + msg.length))]
        (writeBytes (writeBytes (initMem primitivesModule (pagesFor (IO_BASE + key.length + msg.length + 64))) IO_BASE key) (IO_BASE + key.length) msg) with
    | error e => rw [he] at h; cases h
    | ok v =>
      rcases v with ⟨res, mem', tr⟩
      rw [he] at h
      rw [evalExport_mono hle he]
      exact h

theorem evalBytesEqualHost_mono {f1 f2 a b out} (hle : f1 ≤ f2)
    (h : evalBytesEqualHost f1 a b = .ok out) : evalBytesEqualHost f2 a b = .ok out := by
  unfold evalBytesEqualHost at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · rename_i hle'
    simp only [hle', ↓reduceIte]
    cases he : evalExport primitivesModule f1 "bytes_equal_core"
        [.i32 (BitVec.ofNat 32 IO_BASE), .i32 (BitVec.ofNat 32 a.length),
         .i32 (BitVec.ofNat 32 (IO_BASE + a.length)), .i32 (BitVec.ofNat 32 b.length)]
        (writeBytes (writeBytes (initMem primitivesModule (pagesFor (IO_BASE + a.length + b.length))) IO_BASE a) (IO_BASE + a.length) b) with
    | error e => rw [he] at h; cases h
    | ok v =>
      rcases v with ⟨res, mem', tr⟩
      rw [he] at h
      rw [evalExport_mono hle he]
      exact h

end Wasm.Host
