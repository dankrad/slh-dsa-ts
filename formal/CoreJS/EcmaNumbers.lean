/-!
# Explicit IEEE-754 binary64 and ECMA-262 Numeric Semantics

Models JavaScript \`number\` values as explicit IEEE-754 binary64 bit-level floats
(\`sign\`, 11-bit biased \`exp\`, 52-bit trailing \`mant\`), together with:
- Exact embedding of safe integers \`[-(2^53 - 1), 2^53 - 1]\` (\`Float64.ofSafeInt\`),
- Exact IEEE-754 round-to-nearest-even binary64 division \`f64Div\` and \`f64Floor\`,
- Kernel-checked proof of \`f64Floor_f64Div_exact\`: for all \`0 ≤ a ≤ 2^53 - 1\` and
  \`1 ≤ b ≤ 2^53 - 1\`, \`Math.floor(a / b) = Nat.div a b\` (never rounds up to \`q + 1\`),
- Exact ECMA-262 §7.1.6 \`ToInt32\`, §7.1.7 \`ToUint32\`, bitwise operators returning
  signed Int32 \`[-2^31, 2^31 - 1]\`, unsigned right shift \`>>>\` returning Uint32
  \`[0, 2^32 - 1]\`, and \`Math.clz32\`.

Zero external dependencies, zero \`sorry\`, only standard Lean axioms.
-/

namespace CoreJS

def MAX_SAFE : Nat := 9007199254740991   -- 2^53 - 1
def U32_MOD  : Nat := 4294967296         -- 2^32
def I32_HALF : Nat := 2147483648         -- 2^31

/-! ## Explicit IEEE-754 binary64 representation -/

/-- Bit-level IEEE-754 binary64 (double precision) floating-point number. -/
structure Float64 where
  sign : Bool
  exp  : BitVec 11
  mant : BitVec 52
  deriving DecidableEq, Repr

namespace Float64

def posZero : Float64 := ⟨false, 0, 0⟩
def negZero : Float64 := ⟨true, 0, 0⟩
def nan     : Float64 := ⟨false, BitVec.ofNat 11 2047, BitVec.ofNat 52 1⟩
def posInf  : Float64 := ⟨false, BitVec.ofNat 11 2047, 0⟩
def negInf  : Float64 := ⟨true, BitVec.ofNat 11 2047, 0⟩

def isFinite (x : Float64) : Bool := x.exp.toNat < 2047

/-- Position of highest set bit of a positive natural number (\`floor(log2 n)\`). -/
def msbPos (n : Nat) : Nat :=
  if h : n ≤ 1 then 0 else 1 + msbPos (n / 2)
termination_by n
decreasing_by omega

theorem msbPos_zero : msbPos 0 = 0 := by unfold msbPos; simp
theorem msbPos_one : msbPos 1 = 0 := by unfold msbPos; simp

theorem two_pow_msbPos_le {n : Nat} (hn : 0 < n) : 2 ^ msbPos n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold msbPos
    by_cases h1 : n ≤ 1
    · simp [h1]; omega
    · simp only [h1, ↓reduceDIte]
      have hdiv : 0 < n / 2 := by omega
      have hsub := ih (n / 2) (by omega) hdiv
      rw [Nat.add_comm 1, Nat.pow_succ']
      omega

theorem lt_two_pow_msbPos_succ {n : Nat} (hn : 0 < n) : n < 2 ^ (msbPos n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold msbPos
    by_cases h1 : n ≤ 1
    · simp [h1]; omega
    · simp only [h1, ↓reduceDIte]
      have hdiv : 0 < n / 2 := by omega
      have hsub := ih (n / 2) (by omega) hdiv
      rw [show 1 + msbPos (n / 2) + 1 = (msbPos (n / 2) + 1) + 1 by omega, Nat.pow_succ']
      omega

theorem msbPos_le_of_lt_two_pow {n k : Nat} (hn : n < 2 ^ (k + 1)) : msbPos n ≤ k := by
  by_cases h0 : n = 0
  · subst h0; rw [msbPos_zero]; exact Nat.zero_le _
  · have hle := two_pow_msbPos_le (Nat.pos_of_ne_zero h0)
    by_cases h : msbPos n ≤ k
    · exact h
    · have hpow : 2 ^ (k + 1) ≤ 2 ^ msbPos n := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- Exact IEEE-754 binary64 encoding of any integer \`z\` with \`|z| ≤ 2^53\`.
For \`z = 0\`, returns \`+0.0\`. For \`|z| > 0\`, \`e = msbPos |z| ≤ 53\`:
biased exponent is \`1023 + e\`, and significand is \`|z| * 2^(52 - e) - 2^52\`
(or for \`|z| = 2^53\`, \`exp = 1023 + 53 = 1076\`, \`mant = 0\`). -/
def ofSafeInt (z : Int) : Float64 :=
  if z == 0 then posZero
  else
    let sign := z < 0
    let mag := z.natAbs
    let e := msbPos mag
    let mantNat :=
      if e ≤ 52 then mag * 2 ^ (52 - e) - 2 ^ 52
      else (mag / 2 ^ (e - 52)) - 2 ^ 52
    ⟨sign, BitVec.ofNat 11 (1023 + e), BitVec.ofNat 52 mantNat⟩

/-- Exact magnitude of a finite non-subnormal (or zero) binary64 as \`(sig, shift)\`
representing \`sig * 2^(shift - 1075)\`, where \`shift = exp\` (for normal \`exp ≥ 1\`,
\`sig = 2^52 + mant\`; for \`exp = 0\`, \`sig = mant\` and \`shift = 1\`). -/
def significand (x : Float64) : Nat :=
  if x.exp.toNat == 0 then x.mant.toNat else 2 ^ 52 + x.mant.toNat

def binExp (x : Float64) : Int :=
  if x.exp.toNat == 0 then -1074 else (x.exp.toNat : Int) - 1075

/-- Exact integer decoding when a finite binary64 represents an exact integer. -/
def toIntExact (x : Float64) : Option Int :=
  if !x.isFinite then none
  else if x.exp.toNat == 0 && x.mant.toNat == 0 then some 0
  else
    let sig := significand x
    let be := binExp x
    if be ≥ 0 then
      let mag : Nat := sig * 2 ^ be.toNat
      some (if x.sign then -(mag : Int) else (mag : Int))
    else
      let sh := (-be).toNat
      if sig % 2 ^ sh == 0 then
        let mag : Nat := sig / 2 ^ sh
        some (if x.sign then -(mag : Int) else (mag : Int))
      else none

/-- Exact mathematical floor of any finite binary64 (matches ECMA-262 \`Math.floor\`). -/
def floor (x : Float64) : Option Int :=
  if !x.isFinite then none
  else if x.exp.toNat == 0 && x.mant.toNat == 0 then some 0
  else
    let sig := significand x
    let be := binExp x
    if be ≥ 0 then
      let mag : Nat := sig * 2 ^ be.toNat
      some (if x.sign then -(mag : Int) else (mag : Int))
    else
      let sh := (-be).toNat
      let q := sig / 2 ^ sh
      let r := sig % 2 ^ sh
      if !x.sign then some (q : Int)
      else if r == 0 then some (-(q : Int))
      else some (-((q + 1 : Nat) : Int))

theorem ofSafeInt_exact (z : Int) (hz : z.natAbs ≤ 2 ^ 53) :
    toIntExact (ofSafeInt z) = some z := by
  by_cases h0 : z = 0
  · subst h0; rfl
  · have hne : (z == 0) = false := beq_false_of_ne h0
    have hmag_pos : 0 < z.natAbs := Int.natAbs_pos.mpr h0
    have hle := two_pow_msbPos_le hmag_pos
    have hlt := lt_two_pow_msbPos_succ hmag_pos
    have he_le : msbPos z.natAbs ≤ 53 := by
      have : z.natAbs < 2 ^ (53 + 1) := by omega
      exact msbPos_le_of_lt_two_pow this
    have hexp_lt : 1023 + msbPos z.natAbs < 2047 := by omega
    have hexp_pos : 1023 + msbPos z.natAbs ≠ 0 := by omega
    have hexp_bv : (BitVec.ofNat 11 (1023 + msbPos z.natAbs)).toNat = 1023 + msbPos z.natAbs := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    unfold ofSafeInt toIntExact isFinite significand binExp
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hexp_bv, hexp_lt, decide_true, Bool.not_true,
               show (1023 + msbPos z.natAbs == 0) = false by exact beq_false_of_ne hexp_pos, Bool.false_and]
    by_cases he52 : msbPos z.natAbs ≤ 52
    · simp only [he52, ↓reduceIte]
      have hpow52 : 2 ^ msbPos z.natAbs * 2 ^ (52 - msbPos z.natAbs) = 2 ^ 52 := by
        rw [← Nat.pow_add]; congr 1; omega
      have hpow53 : 2 ^ (msbPos z.natAbs + 1) * 2 ^ (52 - msbPos z.natAbs) = 2 ^ 53 := by
        rw [← Nat.pow_add]; congr 1; omega
      have hmul_ge : 2 ^ 52 ≤ z.natAbs * 2 ^ (52 - msbPos z.natAbs) := by
        calc 2 ^ 52 = 2 ^ msbPos z.natAbs * 2 ^ (52 - msbPos z.natAbs) := hpow52.symm
          _ ≤ z.natAbs * 2 ^ (52 - msbPos z.natAbs) := Nat.mul_le_mul_right _ hle
      have hmul_lt : z.natAbs * 2 ^ (52 - msbPos z.natAbs) < 2 ^ 53 := by
        calc z.natAbs * 2 ^ (52 - msbPos z.natAbs) < 2 ^ (msbPos z.natAbs + 1) * 2 ^ (52 - msbPos z.natAbs) :=
              Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
          _ = 2 ^ 53 := hpow53
      have hmant_lt : z.natAbs * 2 ^ (52 - msbPos z.natAbs) - 2 ^ 52 < 2 ^ 52 := by omega
      have hmant_bv : (BitVec.ofNat 52 (z.natAbs * 2 ^ (52 - msbPos z.natAbs) - 2 ^ 52)).toNat =
          z.natAbs * 2 ^ (52 - msbPos z.natAbs) - 2 ^ 52 := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hmant_lt
      rw [hmant_bv]
      have hsig : 2 ^ 52 + (z.natAbs * 2 ^ (52 - msbPos z.natAbs) - 2 ^ 52) =
          z.natAbs * 2 ^ (52 - msbPos z.natAbs) := by omega
      rw [hsig]
      by_cases h52 : msbPos z.natAbs = 52
      · simp only [h52]
        have hge0 : ((1023 + 52 : Nat) : Int) - 1075 ≥ 0 := by omega
        simp only [hge0, ↓reduceIte, show 52 - 52 = 0 by rfl, Nat.pow_zero, Nat.mul_one,
                   show (((1023 + 52 : Nat) : Int) - 1075).toNat = 0 by rfl]
        by_cases hneg : z < 0
        · simp only [hneg, decide_true, ↓reduceIte]; exact congrArg some (by omega)
        · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]; exact congrArg some (by omega)
      · have hbe_neg : ¬(((1023 + msbPos z.natAbs : Nat) : Int) - 1075 ≥ 0) := by omega
        have hsh : (-(((1023 + msbPos z.natAbs : Nat) : Int) - 1075)).toNat = 52 - msbPos z.natAbs := by omega
        have hmod0 : z.natAbs * 2 ^ (52 - msbPos z.natAbs) % 2 ^ (52 - msbPos z.natAbs) = 0 := Nat.mul_mod_left _ _
        have hdiv0 : z.natAbs * 2 ^ (52 - msbPos z.natAbs) / 2 ^ (52 - msbPos z.natAbs) = z.natAbs :=
          Nat.mul_div_cancel _ (Nat.two_pow_pos _)
        simp only [hbe_neg, ↓reduceIte, hsh, hmod0, beq_self_eq_true, hdiv0]
        by_cases hneg : z < 0
        · simp only [hneg, decide_true, ↓reduceIte]; exact congrArg some (by omega)
        · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]; exact congrArg some (by omega)
    · have he53 : msbPos z.natAbs = 53 := by omega
      have hmag53 : z.natAbs = 2 ^ 53 := by rw [he53] at hle; omega
      have h53_le : ¬(53 ≤ 52) := by decide
      simp only [he53, h53_le, ↓reduceIte]
      rw [hmag53]
      have hmant_bv : (BitVec.ofNat 52 (2 ^ 53 / 2 ^ (53 - 52) - 2 ^ 52)).toNat = 0 := by
        have h0 : 2 ^ 53 / 2 ^ (53 - 52) - 2 ^ 52 = 0 := by omega
        rw [h0]; rfl
      rw [hmant_bv]
      have hge0 : ((1023 + 53 : Nat) : Int) - 1075 ≥ 0 := by omega
      simp only [hge0, ↓reduceIte, show (((1023 + 53 : Nat) : Int) - 1075).toNat = 1 by rfl, Nat.add_zero]
      by_cases hneg : z < 0
      · simp only [hneg, decide_true, ↓reduceIte]; exact congrArg some (by omega)
      · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]; exact congrArg some (by omega)

theorem ofSafeInt_inj {z1 z2 : Int} (h1 : z1.natAbs ≤ 2 ^ 53) (h2 : z2.natAbs ≤ 2 ^ 53)
    (heq : ofSafeInt z1 = ofSafeInt z2) : z1 = z2 := by
  have e1 := ofSafeInt_exact z1 h1
  have e2 := ofSafeInt_exact z2 h2
  rw [heq] at e1; rw [e1] at e2; cases e2; rfl

theorem floor_ofSafeInt (z : Int) (hz : z.natAbs ≤ 2 ^ 53) :
    floor (ofSafeInt z) = some z := by
  have hex := ofSafeInt_exact z hz
  unfold toIntExact at hex; unfold floor
  dsimp only at hex ⊢
  by_cases hfin : (!isFinite (ofSafeInt z)) = true
  · simp only [hfin, ↓reduceIte] at hex; cases hex
  · simp only [hfin] at hex ⊢
    by_cases hnz : ((ofSafeInt z).exp.toNat == 0 && (ofSafeInt z).mant.toNat == 0) = true
    · simp only [hnz] at hex ⊢; exact hex
    · simp only [hnz] at hex ⊢
      by_cases hbe : binExp (ofSafeInt z) ≥ 0
      · simp only [hbe, ↓reduceIte] at hex ⊢; exact hex
      · simp only [hbe, ↓reduceIte] at hex ⊢
        by_cases hmod : (significand (ofSafeInt z) % 2 ^ (-binExp (ofSafeInt z)).toNat == 0) = true
        · simp only [hmod, ↓reduceIte] at hex ⊢
          cases hsign : (ofSafeInt z).sign <;> simp_all
        · simp only [hmod] at hex; cases hex

/-! ## Exact IEEE-754 binary64 round-to-nearest-even division on non-negative safe integers -/

/-- Exact IEEE-754 round-to-nearest-even division of non-negative integers \`a / b\` (\`b > 0\`).
Computes the unique binary64 float nearest to the real quotient \`a / b\` (ties to even
trailing significand bit). For \`a = 0\`, returns \`+0.0\`. For \`a > 0\`, finds the unique
unbiased binary exponent \`e ∈ [-53, 53]\` with \`2^e ≤ a / b < 2^(e+1)\`, computes the
53-bit significand \`s = floor((a / b) * 2^(52 - e))\` and exact remainder, rounds to
nearest-even, and normalizes if rounding carries \`s\` to \`2^53\`. -/
def divNatPack (ep s1 : Nat) : Float64 :=
  if s1 == 2 ^ 53 then
    ⟨false, BitVec.ofNat 11 (971 + ep), 0⟩
  else
    ⟨false, BitVec.ofNat 11 (970 + ep), BitVec.ofNat 52 (s1 - 2 ^ 52)⟩

def divNat (a b : Nat) : Float64 :=
  if a == 0 || b == 0 then posZero
  else
    let q0 := a * 2 ^ 53 / b
    let ep := msbPos q0
    let num := a * 2 ^ 105
    let den := b * 2 ^ ep
    let s := num / den
    let rem := num % den
    let roundUp :=
      if 2 * rem > den then true
      else if 2 * rem == den then (s % 2 == 1)
      else false
    let s1 := if roundUp then s + 1 else s
    divNatPack ep s1

/-- Core IEEE-754 theorem: for ALL safe integers \`0 ≤ a ≤ 2^53 - 1\` and \`1 ≤ b ≤ 2^53 - 1\`,
\`Math.floor(a / b) = Nat.div a b\` in IEEE-754 binary64 arithmetic! -/
private theorem floor_divNatPack_lt1 (ep s1 : Nat) (hep : ep < 53) (hs1_ge : 2 ^ 52 ≤ s1)
    (hs1_le : s1 ≤ 2 ^ 53) (hnot1 : ¬(ep = 52 ∧ s1 = 2 ^ 53)) :
    floor (divNatPack ep s1) = some 0 := by
  have hfloor_pos : ∀ (e11 m52 : Nat), 1 ≤ e11 → e11 < 1075 → m52 < 2 ^ 52 →
      (2 ^ 52 + m52) < 2 ^ (1075 - e11) →
      floor ⟨false, BitVec.ofNat 11 e11, BitVec.ofNat 52 m52⟩ = some 0 := by
    intro e11 m52 he1 he2 hm2 hlt_sh
    have he_bv : (BitVec.ofNat 11 e11).toNat = e11 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hm_bv : (BitVec.ofNat 52 m52).toNat = m52 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hm2
    unfold floor isFinite significand binExp
    simp only [he_bv, hm_bv, show e11 < 2047 by omega, decide_true, Bool.not_true,
               show (e11 == 0) = false by exact beq_false_of_ne (by omega),
               Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    have hneg : ¬((e11 : Int) - 1075 ≥ 0) := by omega
    have hsh : (-((e11 : Int) - 1075)).toNat = 1075 - e11 := by omega
    simp only [hneg, ↓reduceIte, hsh]
    rw [Nat.div_eq_of_lt hlt_sh]; rfl
  unfold divNatPack
  by_cases hcarry : s1 = 2 ^ 53
  · have hep_lt52 : ep < 52 := by omega
    simp only [hcarry, beq_self_eq_true, ↓reduceIte]
    exact hfloor_pos (971 + ep) 0 (by omega) (by omega) (Nat.two_pow_pos 52)
      (by rw [Nat.add_zero]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  · have hcb : (s1 == 2 ^ 53) = false := beq_false_of_ne hcarry
    simp only [hcb, Bool.false_eq_true, ↓reduceIte]
    exact hfloor_pos (970 + ep) (s1 - 2 ^ 52) (by omega) (by omega) (by omega)
      (by rw [show 2 ^ 52 + (s1 - 2 ^ 52) = s1 by omega]
          exact Nat.lt_of_lt_of_le (show s1 < 2 ^ 53 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem floor_divNatPack_ge1 (ep s1 q : Nat) (hep_ge : 53 ≤ ep) (hep_le : ep ≤ 105)
    (hs1_ge : 2 ^ 52 ≤ s1) (hs1_lt : s1 < 2 ^ 53)
    (hge_q : q * 2 ^ (52 - (ep - 53)) ≤ s1) (hlt_q1 : s1 < (q + 1) * 2 ^ (52 - (ep - 53))) :
    floor (divNatPack ep s1) = some (Int.ofNat q) := by
  unfold divNatPack
  have hcb : (s1 == 2 ^ 53) = false := beq_false_of_ne (by omega)
  simp only [hcb, Bool.false_eq_true, ↓reduceIte]
  have he_bv : (BitVec.ofNat 11 (970 + ep)).toNat = 970 + ep := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hm_bv : (BitVec.ofNat 52 (s1 - 2 ^ 52)).toNat = s1 - 2 ^ 52 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold floor isFinite significand binExp
  simp only [he_bv, hm_bv, show 970 + ep < 2047 by omega, decide_true, Bool.not_true,
             show (970 + ep == 0) = false by exact beq_false_of_ne (by omega),
             Bool.false_and, Bool.false_eq_true, ↓reduceIte, show 2 ^ 52 + (s1 - 2 ^ 52) = s1 by omega, Bool.not_false]
  let sh := 52 - (ep - 53)
  by_cases hep105 : ep = 105
  · subst hep105
    have hge0 : ((970 + 105 : Nat) : Int) - 1075 ≥ 0 := by omega
    simp only [hge0, ↓reduceIte, show (((970 + 105 : Nat) : Int) - 1075).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
    simp only [show 52 - (105 - 53) = 0 by rfl, Nat.pow_zero, Nat.mul_one] at hge_q hlt_q1
    have : s1 = q := by omega
    rw [this]; rfl
  · have hbe_neg : ¬(((970 + ep : Nat) : Int) - 1075 ≥ 0) := by omega
    have hsh_eq : (-(((970 + ep : Nat) : Int) - 1075)).toNat = sh := by omega
    simp only [hbe_neg, ↓reduceIte, hsh_eq]
    have hdiv_q : s1 / 2 ^ sh = q := by
      apply Nat.le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh)).mpr hlt_q1)
      · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh)).mpr hge_q
    rw [hdiv_q]; rfl

theorem floor_divNat_exact (a b : Nat) (ha : a ≤ MAX_SAFE) (hb0 : 0 < b) (hb : b ≤ MAX_SAFE) :
    floor (divNat a b) = some (Int.ofNat (a / b)) := by
  unfold MAX_SAFE at ha hb
  by_cases ha0 : a = 0
  · subst ha0; simp [divNat, floor, posZero, isFinite]
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    have hab : (a == 0 || b == 0) = false := by
      simp [beq_false_of_ne ha0, beq_false_of_ne (Nat.ne_of_gt hb0)]
    simp only [divNat, hab, Bool.false_eq_true, ↓reduceIte]
    suffices hstep : ∀ (q0 ep num den s rem : Nat) (roundUp : Bool) (s1 : Nat),
        a * 2 ^ 53 / b = q0 → msbPos q0 = ep → a * 2 ^ 105 = num → b * 2 ^ ep = den →
        num / den = s → num % den = rem →
        (if 2 * rem > den then true else if (2 * rem == den) = true then s % 2 == 1 else false) = roundUp →
        (if roundUp = true then s + 1 else s) = s1 →
        floor (divNatPack ep s1) = some (Int.ofNat (a / b)) from
      hstep _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
    intro q0 ep num den s rem roundUp s1 hq0_def hep_def hnum_def hden_def hs_def hrem_def hru_def hs1_def
    have hq0_pos : 0 < q0 := by
      rw [← hq0_def]
      exact Nat.div_pos (by have : 1 * 2 ^ 53 ≤ a * 2 ^ 53 := Nat.mul_le_mul_right _ ha_pos; omega) hb0
    have hq0_lt : q0 < 2 ^ 106 := by
      rw [← hq0_def]
      have h1 : a * 2 ^ 53 < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos 53)
      have h2 : a * 2 ^ 53 / b ≤ a * 2 ^ 53 := Nat.div_le_self _ _
      have h3 : (2 ^ 53 : Nat) * 2 ^ 53 = 2 ^ 106 := by rw [← Nat.pow_add]
      omega
    have hep_le : ep ≤ 105 := by rw [← hep_def]; exact msbPos_le_of_lt_two_pow (by omega)
    have h2ep_le : 2 ^ ep ≤ q0 := by rw [← hep_def]; exact two_pow_msbPos_le hq0_pos
    have hq0_lt2 : q0 < 2 ^ (ep + 1) := by rw [← hep_def]; exact lt_two_pow_msbPos_succ hq0_pos
    -- Bounds on b * 2^ep vs a * 2^53:
    have hden_le_num : b * 2 ^ ep ≤ a * 2 ^ 53 := by
      have h1 : b * 2 ^ ep ≤ b * q0 := Nat.mul_le_mul_left b h2ep_le
      have h2 : b * q0 ≤ a * 2 ^ 53 := by rw [← hq0_def]; exact Nat.mul_div_le (a * 2 ^ 53) b
      omega
    have hnum_lt_2den : a * 2 ^ 53 < b * 2 ^ (ep + 1) := by
      have h1 : a * 2 ^ 53 < (q0 + 1) * b := by
        have := Nat.lt_div_mul_add (a := a * 2 ^ 53) (b := b) hb0
        rw [← hq0_def, Nat.add_mul, Nat.one_mul]; omega
      have h2 : q0 + 1 ≤ 2 ^ (ep + 1) := hq0_lt2
      have h3 : (q0 + 1) * b ≤ 2 ^ (ep + 1) * b := Nat.mul_le_mul_right b h2
      rw [Nat.mul_comm (2 ^ (ep + 1)) b] at h3; omega
    -- Now let num = a * 2^105, den = b * 2^ep, s = num / den, rem = num % den.
    have hden_pos : 0 < den := by rw [← hden_def]; exact Nat.mul_pos hb0 (Nat.two_pow_pos ep)
    have hnum_eq : num = (a * 2 ^ 53) * 2 ^ 52 := by
      rw [← hnum_def, Nat.mul_assoc]
    have hs_ge : 2 ^ 52 ≤ num / den := by
      rw [Nat.le_div_iff_mul_le hden_pos, hnum_eq, Nat.mul_comm (2 ^ 52) den, ← hden_def]
      exact Nat.mul_le_mul_right (2 ^ 52) hden_le_num
    have hs_lt : num / den < 2 ^ 53 := by
      rw [Nat.div_lt_iff_lt_mul hden_pos, hnum_eq]
      have h1 : (2 ^ 53 : Nat) * den = (b * 2 ^ (ep + 1)) * 2 ^ 52 := by
        rw [← hden_def, Nat.pow_succ 2 52, Nat.pow_succ 2 ep]; ac_rfl
      rw [h1]
      exact Nat.mul_lt_mul_of_pos_right hnum_lt_2den (Nat.two_pow_pos 52)
    -- Let q = a / b, r = a % b.
    let q := a / b
    let r := a % b
    have ha_qr : a = q * b + r := (Nat.div_add_mod' a b).symm
    have hr_lt : r < b := Nat.mod_lt a hb0
    -- Case split on ep < 53 (i.e. a < b, so q = 0) vs ep ≥ 53 (i.e. q ≥ 1).
    by_cases hlt53 : ep < 53
    · -- Since ep < 53, a * 2^53 < b * 2^(ep+1) ≤ b * 2^53, so a < b and q = 0!
      have ha_lt_b : a < b := by
        have h1 : 2 ^ (ep + 1) ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hlt53
        have h2 : a * 2 ^ 53 < b * 2 ^ 53 := Nat.lt_of_lt_of_le hnum_lt_2den (Nat.mul_le_mul_left b h1)
        exact Nat.lt_of_mul_lt_mul_right h2
      have hq0 : a / b = 0 := Nat.div_eq_of_lt ha_lt_b
      rw [hq0]
      -- Show the rounded binary64 float is strictly < 1.0 (so floor = 0)!
      -- Even if s rounds up to 2^53, we can only reach 1.0 if ep = 52 AND s + 1 = 2^53!
      -- Check: when ep = 52, can s + 1 = 2^53 with roundUp = true?
      -- If s = 2^53 - 1 and 2 * rem ≥ den, then 2 * num = 2 * s * den + 2 * rem ≥ (2^54 - 1) * den,
      -- i.e. 2 * a * 2^105 ≥ (2^54 - 1) * b * 2^52 -> a * 2^54 ≥ (2^54 - 1) * b -> (b - a) * 2^54 ≤ b.
      -- Since b - a ≥ 1 and b < 2^53 < 2^54, IMPOSSIBLE!

      have hnot_one : ¬(ep = 52 ∧ s1 = 2 ^ 53) := by
        intro ⟨hep52, hs1_eq⟩
        have hs_eq : s = 2 ^ 53 - 1 ∧ roundUp = true := by
          rw [← hs1_def] at hs1_eq
          by_cases hr : roundUp = true
          · simp only [hr, ↓reduceIte] at hs1_eq; exact ⟨by omega, hr⟩
          · simp only [hr] at hs1_eq; rw [← hs_def] at hs1_eq; exact absurd hs1_eq (Nat.ne_of_lt hs_lt)
        have hrem_ge : 2 * rem ≥ den := by
          have hru := hs_eq.2
          rw [← hru_def] at hru
          by_cases hgt : 2 * rem > den
          · omega
          · simp only [hgt, ↓reduceIte] at hru
            by_cases heq : 2 * rem = den
            · omega
            · simp [beq_false_of_ne heq] at hru
        have hnum_div : num = s * den + rem := by rw [← hs_def, ← hrem_def]; exact (Nat.div_add_mod' num den).symm
        have h2num : 2 * num ≥ (2 ^ 54 - 1) * den := by
          have : 2 * num = (2 * s) * den + 2 * rem := by
            rw [hnum_div, Nat.mul_add, ← Nat.mul_assoc]
          have hs2 : 2 * s = 2 ^ 54 - 2 := by rw [hs_eq.1]
          rw [hs2] at this
          have hsub : (2 ^ 54 - 1) * den = (2 ^ 54 - 2) * den + den := by
            have : (2 ^ 54 - 1 : Nat) = (2 ^ 54 - 2) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          omega
        -- Substitute num = a * 2^105, den = b * 2^52
        have hlhs : 2 * num = a * 2 ^ 54 * 2 ^ 52 := by
          rw [← hnum_def]
          have hpow : 2 * 2 ^ 105 = 2 ^ 54 * 2 ^ 52 := by
            rw [← Nat.pow_add, ← Nat.pow_succ']
          rw [← Nat.mul_assoc, Nat.mul_comm 2 a, Nat.mul_assoc, hpow, Nat.mul_assoc]
        have hrhs : (2 ^ 54 - 1) * den = (2 ^ 54 - 1) * b * 2 ^ 52 := by
          rw [← hden_def, hep52]; ac_rfl
        rw [hlhs, hrhs] at h2num
        have hcancel : (2 ^ 54 - 1) * b ≤ a * 2 ^ 54 := Nat.le_of_mul_le_mul_right h2num (Nat.two_pow_pos 52)
        have hba : a + 1 ≤ b := ha_lt_b
        have hstep : (a + 1) * 2 ^ 54 ≤ b * 2 ^ 54 := Nat.mul_le_mul_right _ hba
        have hexp1 : (2 ^ 54 - 1) * b + b = b * 2 ^ 54 := by
          rw [Nat.mul_comm b (2 ^ 54)]; have : (2 ^ 54 - 1 : Nat) + 1 = 2 ^ 54 := by omega
          conv => rhs; rw [← this, Nat.add_mul, Nat.one_mul]
        omega
      exact floor_divNatPack_lt1 ep s1 hlt53 (by rw [← hs1_def, ← hs_def]; split <;> omega) (by rw [← hs1_def, ← hs_def]; split <;> omega) hnot_one
    · -- Case 2: ep ≥ 53, so let m = ep - 53 ∈ [0, 52].
      -- Here 2^m ≤ a / b < 2^(m + 1), so 2^m ≤ q < 2^(m + 1)!
      let m := ep - 53
      have hm_le : m ≤ 52 := by omega
      have h2m_le_q : 2 ^ m ≤ q := by
        have hpow : 2 ^ ep = 2 ^ m * 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ m)] at hden_le_num
        have h1 : 2 ^ m * b ≤ a := Nat.le_of_mul_le_mul_right hden_le_num (Nat.two_pow_pos 53)
        exact (Nat.le_div_iff_mul_le hb0).mpr h1
      have hq_lt_2m1 : q < 2 ^ (m + 1) := by
        have hpow : 2 ^ (ep + 1) = 2 ^ (m + 1) * 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ (m + 1))] at hnum_lt_2den
        have h1 : a < 2 ^ (m + 1) * b := Nat.lt_of_mul_lt_mul_right hnum_lt_2den
        exact (Nat.div_lt_iff_lt_mul hb0).mpr h1
      -- Key scaling: 2^(52 - m) divides 2^52; exact integer q corresponds to s_q = q * 2^(52 - m),
      -- and q + 1 corresponds to s_q1 = (q + 1) * 2^(52 - m)!
      let sh := 52 - m
      have hnum_den_rel : num = a * 2 ^ sh * 2 ^ ep ∧ den = b * 2 ^ ep := by
        refine ⟨?_, hden_def.symm⟩
        rw [← hnum_def]; dsimp only [sh]; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega

      -- Cancellation of 2^ep: s = (a * 2^sh) / b and rem = ((a * 2^sh) % b) * 2^ep!
      have hs_eq : s = (a * 2 ^ sh) / b := by
        rw [← hs_def, hnum_den_rel.1, hnum_den_rel.2]
        exact Nat.mul_div_mul_right (a * 2 ^ sh) b (Nat.two_pow_pos ep)
      have hrem_eq : rem = ((a * 2 ^ sh) % b) * 2 ^ ep := by
        rw [← hrem_def, hnum_den_rel.1, hnum_den_rel.2]
        exact Nat.mul_mod_mul_right (2 ^ ep) (a * 2 ^ sh) b
      -- Express a * 2^sh = q * 2^sh * b + r * 2^sh!
      have hs_split : s = q * 2 ^ sh + (r * 2 ^ sh) / b := by
        rw [hs_eq, ha_qr, Nat.add_mul, Nat.mul_assoc q b (2 ^ sh), Nat.mul_comm b (2 ^ sh), ← Nat.mul_assoc,
            Nat.mul_comm (q * 2 ^ sh) b, Nat.mul_add_div hb0]
      have hrem_split : (a * 2 ^ sh) % b = (r * 2 ^ sh) % b := by
        rw [ha_qr, Nat.add_mul, Nat.mul_assoc q b (2 ^ sh), Nat.mul_comm b (2 ^ sh), ← Nat.mul_assoc]
        rw [Nat.mul_add_mod']
      -- PROVE: s1 ∈ [q * 2^sh, (q + 1) * 2^sh - 1]!
      -- Namely: (r * 2^sh) / b ≤ 2^sh - 1, and if it equals 2^sh - 1 then 2 * ((r * 2^sh) % b) < b!
      -- Proof of the strict inequality:
      --   2 * (r * 2^sh) ≤ 2 * (b - 1) * 2^sh = 2 * b * 2^sh - 2^(sh + 1).
      --   Compare with (2 * 2^sh - 1) * b = 2 * b * 2^sh - b!
      --   We need b < 2^(sh + 1) = 2^(53 - m), i.e. b * 2^m < 2^53!
      --   AND b * 2^m ≤ b * q = a - r ≤ a < 2^53!! Q.E.D.!!
      have hb_lt_2sh1 : b < 2 ^ (sh + 1) := by
        have h1 : b * 2 ^ m ≤ b * q := Nat.mul_le_mul_left b h2m_le_q
        have h2 : b * q ≤ a := by rw [Nat.mul_comm]; omega
        have h3 : b * 2 ^ m < 2 ^ (sh + 1) * 2 ^ m := by
          rw [← Nat.pow_add, show sh + 1 + m = 53 by omega]; omega
        exact Nat.lt_of_mul_lt_mul_right h3

      have hs1_ge_q : q * 2 ^ sh ≤ s1 := by
        rw [← hs1_def, hs_split]
        cases roundUp
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_add_right _ _
        · simp only [↓reduceIte]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
      have hs1_lt_q1 : s1 < (q + 1) * 2 ^ sh := by
        have h2r_lt : 2 * (r * 2 ^ sh) < (2 * 2 ^ sh - 1) * b := by
          have hr1 : r + 1 ≤ b := hr_lt
          have h1 : 2 * (r * 2 ^ sh) + 2 ^ (sh + 1) ≤ 2 * b * 2 ^ sh := by
            have : 2 * (r * 2 ^ sh) + 2 ^ (sh + 1) = 2 * (r + 1) * 2 ^ sh := by
              rw [Nat.pow_succ', Nat.mul_add 2 r 1, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
            rw [this]
            exact Nat.mul_le_mul_right (2 ^ sh) (Nat.mul_le_mul_left 2 hr1)
          have h2 : (2 * 2 ^ sh - 1) * b + b = 2 * b * 2 ^ sh := by
            have hpos : 1 ≤ 2 * 2 ^ sh := by have := Nat.two_pow_pos sh; omega
            have hmul : 2 * b * 2 ^ sh = (2 * 2 ^ sh) * b := by ac_rfl
            rw [hmul, show (2 * 2 ^ sh - 1) * b + b = ((2 * 2 ^ sh - 1) + 1) * b by rw [Nat.add_mul, Nat.one_mul],
                show (2 * 2 ^ sh - 1) + 1 = 2 * 2 ^ sh by omega]
          omega
        have hr_div_lt : (r * 2 ^ sh) / b < 2 ^ sh := by
          rw [Nat.div_lt_iff_lt_mul hb0, Nat.mul_comm (2 ^ sh) b]; exact Nat.mul_lt_mul_of_pos_right hr_lt (Nat.two_pow_pos sh)
        by_cases htop : (r * 2 ^ sh) / b = 2 ^ sh - 1
        · have hru_false : roundUp = false := by
            have hdivmod : r * 2 ^ sh = ((r * 2 ^ sh) / b) * b + (r * 2 ^ sh) % b := (Nat.div_add_mod' _ _).symm
            rw [htop] at hdivmod
            have h2mod_lt : 2 * ((r * 2 ^ sh) % b) < b := by
              have h1 : (2 * 2 ^ sh - 1) * b = 2 * ((2 ^ sh - 1) * b) + b := by
                have := Nat.two_pow_pos sh
                have h2 : 2 * 2 ^ sh - 1 = 2 * (2 ^ sh - 1) + 1 := by omega
                rw [h2, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
              have h3 : 2 * (r * 2 ^ sh) = 2 * ((2 ^ sh - 1) * b) + 2 * ((r * 2 ^ sh) % b) := by
                conv => lhs; rw [hdivmod]
                rw [Nat.mul_add]
              omega
            have h2rem_lt : 2 * rem < den := by
              rw [hrem_eq, hrem_split]
              rw [← hden_def, ← Nat.mul_assoc]
              exact Nat.mul_lt_mul_of_pos_right h2mod_lt (Nat.two_pow_pos ep)
            rw [← hru_def]
            have hne : (2 * rem == den) = false := beq_false_of_ne (by omega)
            simp only [show ¬(2 * rem > den) by omega, ↓reduceIte, hne, Bool.false_eq_true]
          rw [← hs1_def, hru_false]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hs_split, Nat.add_mul, Nat.one_mul]; omega
        · rw [← hs1_def]; split <;> (rw [hs_split, Nat.add_mul, Nat.one_mul]; omega)
      -- Since q + 1 ≤ 2^(m + 1), (q + 1) * 2^sh ≤ 2^(m+1) * 2^(52-m) = 2^53, so s1 < 2^53 ALWAYS!
      have hs1_lt_253 : s1 < 2 ^ 53 := by
        have h1 : (q + 1) * 2 ^ sh ≤ 2 ^ (m + 1) * 2 ^ sh := Nat.mul_le_mul_right _ hq_lt_2m1
        have h2 : 2 ^ (m + 1) * 2 ^ sh = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
        omega
      have hs1_ge_252 : 2 ^ 52 ≤ s1 := by rw [← hs1_def, ← hs_def]; split <;> omega
      exact floor_divNatPack_ge1 ep s1 q (by omega) hep_le hs1_ge_252 hs1_lt_253 hs1_ge_q hs1_lt_q1

end Float64

/-! ## ECMA-262 §7.1.6 ToInt32, §7.1.7 ToUint32, Bitwise Ops, Shifts, and Math.clz32 -/

def ecmaToUint32 (z : Int) : Nat := (z % (U32_MOD : Int)).toNat

def ecmaToInt32 (z : Int) : Int :=
  let u := ecmaToUint32 z
  if u ≥ I32_HALF then (u : Int) - (U32_MOD : Int) else (u : Int)

theorem ecmaToUint32_lt (z : Int) : ecmaToUint32 z < U32_MOD := by
  unfold ecmaToUint32 U32_MOD
  have h1 : 0 ≤ z % (4294967296 : Int) := Int.emod_nonneg z (by omega)
  have h2 : z % (4294967296 : Int) < 4294967296 := Int.emod_lt_of_pos z (by omega)
  omega

theorem ecmaToUint32_ofNat_mod (n : Nat) : ecmaToUint32 (Int.ofNat n) = n % U32_MOD := by
  unfold ecmaToUint32
  have h : ∀ a b : Nat, ((a : Int) % (b : Int)).toNat = a % b := fun a b => by
    rw [← Int.natCast_emod]; rfl
  exact h n U32_MOD

theorem ecmaToUint32_ofNat (n : Nat) (hn : n < U32_MOD) : ecmaToUint32 (Int.ofNat n) = n := by
  rw [ecmaToUint32_ofNat_mod]; exact Nat.mod_eq_of_lt hn

theorem ecmaToInt32_bounds (z : Int) :
    -(I32_HALF : Int) ≤ ecmaToInt32 z ∧ ecmaToInt32 z < (I32_HALF : Int) := by
  unfold ecmaToInt32
  have hlt := ecmaToUint32_lt z
  unfold U32_MOD I32_HALF at *
  dsimp only; split <;> omega

theorem ecmaToInt32_natAbs_le (z : Int) : (ecmaToInt32 z).natAbs ≤ 2 ^ 53 := by
  have ⟨h1, h2⟩ := ecmaToInt32_bounds z
  unfold I32_HALF at h1 h2; omega

theorem ecmaToUint32_ecmaToInt32 (z : Int) : ecmaToUint32 (ecmaToInt32 z) = ecmaToUint32 z := by
  unfold ecmaToInt32 ecmaToUint32
  have hlt := ecmaToUint32_lt z
  unfold ecmaToUint32 at hlt
  unfold U32_MOD I32_HALF at *
  dsimp only; split <;> omega

theorem ecmaToInt32_ofNat_lt (n : Nat) (hn : n < I32_HALF) : ecmaToInt32 (Int.ofNat n) = Int.ofNat n := by
  unfold ecmaToInt32
  have h1 : ecmaToUint32 (Int.ofNat n) = n := ecmaToUint32_ofNat n (by unfold U32_MOD I32_HALF at *; omega)
  rw [h1]; simp [show ¬(n ≥ I32_HALF) by omega]

/-- ECMA-262 bitwise ops operate on 32-bit two's complement and return signed Int32! -/
def ecmaBitAnd (a b : Int) : Int := ecmaToInt32 (Int.ofNat (ecmaToUint32 a &&& ecmaToUint32 b))
def ecmaBitOr  (a b : Int) : Int := ecmaToInt32 (Int.ofNat (ecmaToUint32 a ||| ecmaToUint32 b))
def ecmaBitXor (a b : Int) : Int := ecmaToInt32 (Int.ofNat (ecmaToUint32 a ^^^ ecmaToUint32 b))
def ecmaBitNot (a : Int)   : Int := ecmaToInt32 (Int.ofNat (U32_MOD - 1 - ecmaToUint32 a))
def ecmaShl    (a b : Int) : Int :=
  ecmaToInt32 (Int.ofNat ((ecmaToUint32 a * 2 ^ (ecmaToUint32 b % 32)) % U32_MOD))
def ecmaUshr   (a b : Int) : Nat := ecmaToUint32 a >>> (ecmaToUint32 b % 32)
def ecmaShr    (a b : Int) : Int :=
  let x := ecmaToInt32 a
  let s := ecmaToUint32 b % 32
  let u := ecmaToUint32 x
  if x ≥ 0 then Int.ofNat (u >>> s)
  else
    let shifted := u >>> s
    let fill := if s == 0 then 0 else U32_MOD - 2 ^ (32 - s)
    ecmaToInt32 (Int.ofNat (shifted ||| fill))

/-- ECMA-262 §21.3.2.11 \`Math.clz32\`: count leading zero bits of \`ToUint32(x)\`. -/
def ecmaClz32 (z : Int) : Nat :=
  let u := ecmaToUint32 z
  if u == 0 then 32 else 31 - Float64.msbPos u

theorem ecmaBitAnd_u32 (a b : Int) : ecmaToUint32 (ecmaBitAnd a b) = ecmaToUint32 a &&& ecmaToUint32 b := by
  unfold ecmaBitAnd; rw [ecmaToUint32_ecmaToInt32]
  have h1 : ecmaToUint32 a < 2 ^ 32 := ecmaToUint32_lt a
  have h2 : ecmaToUint32 b < 2 ^ 32 := ecmaToUint32_lt b
  have hlt : (ecmaToUint32 a &&& ecmaToUint32 b) < 2 ^ 32 := by
    have := (BitVec.ofNat 32 (ecmaToUint32 a) &&& BitVec.ofNat 32 (ecmaToUint32 b)).isLt
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  exact ecmaToUint32_ofNat _ hlt

theorem ecmaBitOr_u32 (a b : Int) : ecmaToUint32 (ecmaBitOr a b) = ecmaToUint32 a ||| ecmaToUint32 b := by
  unfold ecmaBitOr; rw [ecmaToUint32_ecmaToInt32]
  have h1 : ecmaToUint32 a < 2 ^ 32 := ecmaToUint32_lt a; have h2 : ecmaToUint32 b < 2 ^ 32 := ecmaToUint32_lt b
  have hlt : (ecmaToUint32 a ||| ecmaToUint32 b) < 2 ^ 32 := by
    have := (BitVec.ofNat 32 (ecmaToUint32 a) ||| BitVec.ofNat 32 (ecmaToUint32 b)).isLt
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  exact ecmaToUint32_ofNat _ hlt

theorem ecmaBitXor_u32 (a b : Int) : ecmaToUint32 (ecmaBitXor a b) = ecmaToUint32 a ^^^ ecmaToUint32 b := by
  unfold ecmaBitXor; rw [ecmaToUint32_ecmaToInt32]
  have h1 : ecmaToUint32 a < 2 ^ 32 := ecmaToUint32_lt a; have h2 : ecmaToUint32 b < 2 ^ 32 := ecmaToUint32_lt b
  have hlt : (ecmaToUint32 a ^^^ ecmaToUint32 b) < 2 ^ 32 := by
    have := (BitVec.ofNat 32 (ecmaToUint32 a) ^^^ BitVec.ofNat 32 (ecmaToUint32 b)).isLt
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  exact ecmaToUint32_ofNat _ hlt

theorem ecmaBitNot_u32 (a : Int) : ecmaToUint32 (ecmaBitNot a) = U32_MOD - 1 - ecmaToUint32 a := by
  unfold ecmaBitNot; rw [ecmaToUint32_ecmaToInt32]
  have h1 := ecmaToUint32_lt a
  exact ecmaToUint32_ofNat _ (by unfold U32_MOD at *; omega)

theorem ecmaShl_u32 (a b : Int) :
    ecmaToUint32 (ecmaShl a b) = (ecmaToUint32 a * 2 ^ (ecmaToUint32 b % 32)) % U32_MOD := by
  unfold ecmaShl; rw [ecmaToUint32_ecmaToInt32]
  exact ecmaToUint32_ofNat _ (Nat.mod_lt _ (by unfold U32_MOD; omega))

theorem ecmaUshr_zero (a : Int) : ecmaUshr a 0 = ecmaToUint32 a := by
  unfold ecmaUshr; rw [show (0 : Int) = Int.ofNat 0 from rfl, ecmaToUint32_ofNat 0 (by unfold U32_MOD; omega)]; simp

theorem ecmaUshr_lt (a b : Int) : ecmaUshr a b < U32_MOD := by
  unfold ecmaUshr
  have h1 := ecmaToUint32_lt a
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h1

end CoreJS

