import Spec.SlhDsa

/-!
# CoreTS Checked Semantics

Checked monadic semantics for the pure, first-order CoreTS subset used by
src/params.ts and src/core.ts.
-/

set_option linter.unusedVariables false
namespace CoreTS

inductive TSError where
  | overflow
  | underflow
  | outOfBounds
  | invalidShift
  | divisionByZero
  deriving Repr, DecidableEq

abbrev TSM := Except TSError
abbrev Bytes := Spec.Bytes

def MAX_SAFE_INT : Nat := 9007199254740991 -- 2^53 - 1
def U32_LIMIT : Nat := 4294967296          -- 2^32
def I32_POS_LIMIT : Nat := 2147483648      -- 2^31

def tsAdd (a b : Nat) : TSM Nat :=
  if a ≤ MAX_SAFE_INT ∧ b ≤ MAX_SAFE_INT ∧ a + b ≤ MAX_SAFE_INT then .ok (a + b)
  else .error .overflow

def tsSub (a b : Nat) : TSM Nat :=
  if a ≤ MAX_SAFE_INT ∧ b ≤ MAX_SAFE_INT ∧ b ≤ a then .ok (a - b)
  else .error .underflow

def tsMul (a b : Nat) : TSM Nat :=
  if a ≤ MAX_SAFE_INT ∧ b ≤ MAX_SAFE_INT ∧ a * b ≤ MAX_SAFE_INT then .ok (a * b)
  else .error .overflow

def tsDivFloor (a b : Nat) : TSM Nat :=
  if a ≤ MAX_SAFE_INT ∧ b ≤ MAX_SAFE_INT ∧ 0 < b then .ok (a / b)
  else .error .divisionByZero

def tsMod (a b : Nat) : TSM Nat :=
  if a ≤ MAX_SAFE_INT ∧ b ≤ MAX_SAFE_INT ∧ 0 < b then .ok (a % b)
  else .error .divisionByZero

def tsShl32 (a s : Nat) : TSM Nat :=
  if a < U32_LIMIT ∧ s < 32 ∧ a * 2 ^ s < I32_POS_LIMIT then .ok (a <<< s)
  else .error .invalidShift

def tsUshr32 (a s : Nat) : TSM Nat :=
  if a < U32_LIMIT ∧ s < 32 then .ok (a >>> s)
  else .error .invalidShift

def tsBitAnd32 (a b : Nat) : TSM Nat :=
  if a < U32_LIMIT ∧ b < U32_LIMIT then .ok (a &&& b)
  else .error .overflow

def tsBitXor32 (a b : Nat) : TSM Nat :=
  if a < U32_LIMIT ∧ b < U32_LIMIT then .ok (a ^^^ b)
  else .error .overflow

def tsBitOr32 (a b : Nat) : TSM Nat :=
  if a < I32_POS_LIMIT ∧ b < I32_POS_LIMIT then .ok (a ||| b)
  else .error .overflow


structure U64State where
  hi : List Nat
  lo : List Nat
  deriving Repr, DecidableEq

structure U64Limbs where
  l3 : List Nat
  l2 : List Nat
  l1 : List Nat
  l0 : List Nat
  deriving Repr, DecidableEq

def tsU32 (a : Nat) : TSM Nat :=
  if a ≤ MAX_SAFE_INT then .ok (a % U32_LIMIT) else .error .overflow

def tsU32Shl (a s : Nat) : TSM Nat :=
  if a < U32_LIMIT ∧ s < 32 then .ok ((a <<< s) % U32_LIMIT) else .error .invalidShift

def tsU32BitOr (a b : Nat) : TSM Nat :=
  if a < U32_LIMIT ∧ b < U32_LIMIT then .ok (a ||| b) else .error .overflow

def tsU32BitNot (a : Nat) : TSM Nat :=
  if a < U32_LIMIT then .ok ((U32_LIMIT - 1) - a) else .error .overflow

def tsClz32 (a : Nat) : TSM Nat :=
  if 0 < a ∧ a < U32_LIMIT then .ok (31 - Nat.log2 a)
  else .error .overflow

def tsBigOfNum (a : Nat) : TSM Nat :=
  if a ≤ MAX_SAFE_INT then .ok a else .error .overflow

def tsNumOfBig (a : Nat) : TSM Nat :=
  if a ≤ MAX_SAFE_INT then .ok a else .error .overflow

def tsBigSub (a b : Nat) : TSM Nat :=
  if b ≤ a then .ok (a - b) else .error .underflow

def tsBigShl (a s : Nat) : TSM Nat := .ok (a <<< s)
def tsBigShr (a s : Nat) : TSM Nat := .ok (a >>> s)
def tsBigBitOr (a b : Nat) : TSM Nat := .ok (a ||| b)
def tsBigBitAnd (a b : Nat) : TSM Nat := .ok (a &&& b)

def tsBytesLen (b : Bytes) : TSM Nat :=
  if b.length ≤ MAX_SAFE_INT then .ok b.length else .error .overflow

def tsBytesGet (b : Bytes) (i : Nat) : TSM Nat :=
  if h : i < b.length then .ok (b[i].toNat) else .error .outOfBounds

def tsBytesSlice (b : Bytes) (lo hi : Nat) : TSM Bytes :=
  if lo ≤ hi ∧ hi ≤ b.length ∧ hi ≤ MAX_SAFE_INT then .ok ((b.drop lo).take (hi - lo))
  else .error .outOfBounds

def tsBytesConcat (parts : List Bytes) : TSM Bytes := .ok parts.flatten

def tsZeroBytes (len : Nat) : TSM Bytes :=
  if len ≤ MAX_SAFE_INT then .ok (List.replicate len (0#8)) else .error .overflow

def tsBytesFromNums (nums : List Nat) : TSM Bytes :=
  if nums.all (· < 256) then .ok (nums.map (BitVec.ofNat 8)) else .error .overflow

def tsArrGet (xs : List Nat) (i : Nat) : TSM Nat :=
  if h : i < xs.length then .ok xs[i] else .error .outOfBounds

def tsForRangeGo {α : Type} (step : α → Nat → TSM α) (i : Nat) : Nat → α → TSM α
  | 0, st => .ok st
  | rem + 1, st => do
      let st' ← step st i
      tsForRangeGo step (i + 1) rem st'

def tsForRange {α : Type} (count : Nat) (init : α) (step : α → Nat → TSM α) : TSM α :=
  if count ≤ MAX_SAFE_INT then tsForRangeGo step 0 count init else .error .overflow

def tsMapRangeGo {α : Type} (step : Nat → TSM α) (i : Nat) : Nat → TSM (List α)
  | 0 => .ok []
  | rem + 1 => do
      let x ← step i
      let xs ← tsMapRangeGo step (i + 1) rem
      .ok (x :: xs)

def tsMapRange {α : Type} (count : Nat) (step : Nat → TSM α) : TSM (List α) :=
  if count ≤ MAX_SAFE_INT then tsMapRangeGo step 0 count else .error .overflow

def tsConcatRange (count : Nat) (step : Nat → TSM Bytes) : TSM Bytes := do
  let chunks ← tsMapRange count step
  tsBytesConcat chunks

def tsWhileFill (bytes : Bytes) (b : Nat) (inp bits total : Nat) : TSM (Nat × Nat × Nat) :=
  if bits < b then
    match tsShl32 total 8 with
    | .error e => .error e
    | .ok shifted =>
      match tsBytesGet bytes inp with
      | .error e => .error e
      | .ok byte =>
        match tsAdd shifted byte with
        | .error e => .error e
        | .ok total' =>
          match tsAdd inp 1 with
          | .error e => .error e
          | .ok inp' =>
            match hbits : tsAdd bits 8 with
            | .error e => .error e
            | .ok bits' => tsWhileFill bytes b inp' bits' total'
  else
    .ok (inp, bits, total)
termination_by b - bits
decreasing_by
  simp [tsAdd] at hbits
  split at hbits <;> cases hbits
  omega

structure Primitives where
  sha256 : Bytes → Bytes
  sha512 : Bytes → Bytes
  shake256 : Bytes → Nat → Bytes
  hmacSha256 : Bytes → Bytes → Bytes
  hmacSha512 : Bytes → Bytes → Bytes
  bytesEqual : Bytes → Bytes → Bool

def specPrimitives : Primitives :=
  { sha256 := Spec.sha256
    sha512 := Spec.sha512
    shake256 := Spec.shake256
    hmacSha256 := Spec.hmacSha256
    hmacSha512 := Spec.hmacSha512
    bytesEqual := fun a b => a == b }

inductive HashFamily where
  | sha2
  | shake
  deriving Repr, DecidableEq

structure Parameters where
  name : String
  family : HashFamily
  n : Nat
  h : Nat
  d : Nat
  hp : Nat
  a : Nat
  k : Nat
  lgw : Nat
  w : Nat
  m : Nat
  len1 : Nat
  len2 : Nat
  len : Nat
  mdBytes : Nat
  treeBytes : Nat
  leafBytes : Nat
  forsSignatureBytes : Nat
  xmssSignatureBytes : Nat
  signatureBytes : Nat
  publicKeyBytes : Nat
  secretKeyBytes : Nat
  deriving Repr, DecidableEq

structure Adrs where
  layer : Nat
  tree : Nat
  typ : Nat
  keypair : Nat
  word2 : Nat
  word3 : Nat
  deriving Repr, DecidableEq

structure CoreKeyPair where
  secretKey : Bytes
  publicKey : Bytes
  deriving Repr, DecidableEq

theorem bind_ok {α β : Type} (x : α) (f : α → TSM β) :
    (Except.ok x >>= f) = f x := rfl

theorem tsAdd_ok {a b : Nat} (ha : a ≤ MAX_SAFE_INT) (hb : b ≤ MAX_SAFE_INT)
    (hab : a + b ≤ MAX_SAFE_INT) :
    tsAdd a b = .ok (a + b) := by
  simp [tsAdd, ha, hb, hab]

theorem tsSub_ok {a b : Nat} (ha : a ≤ MAX_SAFE_INT) (hb : b ≤ MAX_SAFE_INT) (hba : b ≤ a) :
    tsSub a b = .ok (a - b) := by
  simp [tsSub, ha, hb, hba]

theorem tsMul_ok {a b : Nat} (ha : a ≤ MAX_SAFE_INT) (hb : b ≤ MAX_SAFE_INT)
    (hab : a * b ≤ MAX_SAFE_INT) :
    tsMul a b = .ok (a * b) := by
  simp [tsMul, ha, hb, hab]

theorem tsDivFloor_ok {a b : Nat} (ha : a ≤ MAX_SAFE_INT) (hb : b ≤ MAX_SAFE_INT) (hb0 : 0 < b) :
    tsDivFloor a b = .ok (a / b) := by
  simp [tsDivFloor, ha, hb, hb0]

theorem tsMod_ok {a b : Nat} (ha : a ≤ MAX_SAFE_INT) (hb : b ≤ MAX_SAFE_INT) (hb0 : 0 < b) :
    tsMod a b = .ok (a % b) := by
  simp [tsMod, ha, hb, hb0]

theorem tsShl32_ok {a s : Nat} (ha : a < U32_LIMIT) (hs : s < 32)
    (hres : a * 2 ^ s < I32_POS_LIMIT) :
    tsShl32 a s = .ok (a <<< s) := by
  simp [tsShl32, ha, hs, hres]

theorem tsUshr32_ok {a s : Nat} (ha : a < U32_LIMIT) (hs : s < 32) :
    tsUshr32 a s = .ok (a >>> s) := by
  simp [tsUshr32, ha, hs]

theorem tsBitAnd32_ok {a b : Nat} (ha : a < U32_LIMIT) (hb : b < U32_LIMIT) :
    tsBitAnd32 a b = .ok (a &&& b) := by
  simp [tsBitAnd32, ha, hb]

theorem tsBitXor32_ok {a b : Nat} (ha : a < U32_LIMIT) (hb : b < U32_LIMIT) :
    tsBitXor32 a b = .ok (a ^^^ b) := by
  simp [tsBitXor32, ha, hb]

theorem tsClz32_ok {a : Nat} (ha0 : 0 < a) (ha : a < U32_LIMIT) :
    tsClz32 a = .ok (31 - Nat.log2 a) := by
  simp [tsClz32, ha0, ha]

theorem tsBigOfNum_ok {a : Nat} (ha : a ≤ MAX_SAFE_INT) :
    tsBigOfNum a = .ok a := by
  simp [tsBigOfNum, ha]

theorem tsNumOfBig_ok {a : Nat} (ha : a ≤ MAX_SAFE_INT) :
    tsNumOfBig a = .ok a := by
  simp [tsNumOfBig, ha]

theorem tsBigSub_ok {a b : Nat} (hba : b ≤ a) :
    tsBigSub a b = .ok (a - b) := by
  simp [tsBigSub, hba]

theorem tsBytesLen_ok {b : Bytes} (hb : b.length ≤ MAX_SAFE_INT) :
    tsBytesLen b = .ok b.length := by
  simp [tsBytesLen, hb]

theorem tsBytesGet_ok {b : Bytes} {i : Nat} (hi : i < b.length) :
    tsBytesGet b i = .ok (b[i].toNat) := by
  simp [tsBytesGet, hi]

theorem tsBytesSlice_ok {b : Bytes} {lo hi : Nat} (h1 : lo ≤ hi) (h2 : hi ≤ b.length)
    (h3 : hi ≤ MAX_SAFE_INT) :
    tsBytesSlice b lo hi = .ok ((b.drop lo).take (hi - lo)) := by
  simp [tsBytesSlice, h1, h2, h3]

theorem tsZeroBytes_ok {len : Nat} (hlen : len ≤ MAX_SAFE_INT) :
    tsZeroBytes len = .ok (List.replicate len (0#8)) := by
  simp [tsZeroBytes, hlen]

theorem tsArrGet_ok {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    tsArrGet xs i = .ok xs[i] := by
  simp [tsArrGet, hi]

theorem list_range_succ_front (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      List.range (n + 1 + 1) = List.range (n + 1) ++ [n + 1] := List.range_succ
      _ = (0 :: (List.range n).map Nat.succ) ++ [n + 1] := by rw [ih]
      _ = 0 :: (List.range (n + 1)).map Nat.succ := by
        simp [List.range_succ, List.map_append]

theorem tsForRangeGo_eq_foldl {α : Type} (step : α → Nat → TSM α) (pureStep : α → Nat → α)
    (start rem : Nat) (st : α)
    (hstep : ∀ (j : Nat) (s : α), j < rem →
      s = (List.range j).foldl (fun acc k => pureStep acc (start + k)) st →
      step s (start + j) = .ok (pureStep s (start + j))) :
    tsForRangeGo step start rem st =
      .ok ((List.range rem).foldl (fun acc k => pureStep acc (start + k)) st) := by
  induction rem generalizing start st with
  | zero => rfl
  | succ rem ih =>
    simp only [tsForRangeGo]
    have h0 := hstep 0 st (Nat.zero_lt_succ rem) (by simp)
    simp only [Nat.add_zero] at h0
    rw [h0, bind_ok]
    have hadd : ∀ k : Nat, start + 1 + k = start + (k + 1) := by intro k; omega
    have hfold : ∀ (m : Nat),
        List.foldl (fun acc k => pureStep acc (start + 1 + k)) (pureStep st start) (List.range m) =
        List.foldl (fun acc k => pureStep acc (start + k)) st (List.range (m + 1)) := by
      intro m
      rw [list_range_succ_front, List.foldl_cons, List.foldl_map]
      simp only [Nat.add_zero, Nat.succ_eq_add_one]
      have hf : (fun acc k => pureStep acc (start + 1 + k)) = (fun acc k => pureStep acc (start + (k + 1))) := by
        funext acc k; rw [hadd k]
      rw [hf]
    rw [ih (start + 1) (pureStep st start)]
    · rw [hfold rem]
    · intro j s hj hs
      rw [hadd j]
      exact hstep (j + 1) s (Nat.succ_lt_succ hj) (by rw [← hfold j]; exact hs)

theorem tsForRange_eq_foldl {α : Type} (step : α → Nat → TSM α) (pureStep : α → Nat → α)
    (count : Nat) (init : α) (hcount : count ≤ MAX_SAFE_INT)
    (hstep : ∀ (j : Nat) (s : α), j < count →
      s = (List.range j).foldl pureStep init →
      step s j = .ok (pureStep s j)) :
    tsForRange count init step = .ok ((List.range count).foldl pureStep init) := by
  simp only [tsForRange, hcount, ite_true]
  have h := tsForRangeGo_eq_foldl step pureStep 0 count init (by
    intro j s hj hs
    simpa using hstep j s hj (by simpa using hs))
  simpa using h

theorem tsMapRangeGo_eq_map {α : Type} (step : Nat → TSM α) (pureStep : Nat → α)
    (start rem : Nat)
    (hstep : ∀ j, j < rem → step (start + j) = .ok (pureStep (start + j))) :
    tsMapRangeGo step start rem = .ok ((List.range rem).map (fun k => pureStep (start + k))) := by
  induction rem generalizing start with
  | zero => rfl
  | succ rem ih =>
    simp only [tsMapRangeGo]
    have h0 := hstep 0 (Nat.zero_lt_succ rem)
    simp only [Nat.add_zero] at h0
    rw [h0, bind_ok]
    have hadd : ∀ k : Nat, start + 1 + k = start + (k + 1) := by intro k; omega
    rw [ih (start + 1)]
    · rw [bind_ok, list_range_succ_front, List.map_cons, List.map_map]
      have hf : (fun k => pureStep (start + 1 + k)) = (fun k => pureStep (start + (k + 1))) := by
        funext k; rw [hadd k]
      simp [Function.comp, hf]
    · intro j hj
      rw [hadd j]
      exact hstep (j + 1) (Nat.succ_lt_succ hj)

theorem tsMapRange_eq_map {α : Type} (step : Nat → TSM α) (pureStep : Nat → α)
    (count : Nat) (hcount : count ≤ MAX_SAFE_INT)
    (hstep : ∀ j, j < count → step j = .ok (pureStep j)) :
    tsMapRange count step = .ok ((List.range count).map pureStep) := by
  simp only [tsMapRange, hcount, ite_true]
  have h := tsMapRangeGo_eq_map step pureStep 0 count (by
    intro j hj; simpa using hstep j hj)
  simpa using h

theorem tsConcatRange_eq_flatMap (step : Nat → TSM Bytes) (pureStep : Nat → Bytes)
    (count : Nat) (hcount : count ≤ MAX_SAFE_INT)
    (hstep : ∀ j, j < count → step j = .ok (pureStep j)) :
    tsConcatRange count step = .ok ((List.range count).flatMap pureStep) := by
  simp only [tsConcatRange]
  rw [tsMapRange_eq_map step pureStep count hcount hstep, bind_ok]
  simp [tsBytesConcat, List.flatMap]

end CoreTS
