import Wasm.Syntax
import Wasm.Eval
import Wasm.Encode
import Wasm.Decode
import Wasm.PrimitivesModule

/-!
# WebAssembly Binary Codec Round-Trip & Name-Stripping Invariance Proofs

Proves:
1. ULEB128 and SLEB128 (32-bit and 64-bit) round-trip lemmas.
2. Instruction and instruction-list codec round-trip lemmas.
3. A fast decidable AST checker `moduleWF : Module → Bool` and the general
   theorem `decodeModule_encodeModule : ∀ m, moduleWF m = true →
   decodeModule (encodeModule m) = .ok m.stripNames`.
4. Semantic invariance of `evalInstrs`, `evalExport`, and `initMem` under
   `Module.stripNames`.
5. Concrete instantiation `primitivesModule_codec_roundtrip`.
-/

namespace Wasm.CodecProof

open Wasm
open Wasm.Decode
open Wasm.Encode (uleb128Go uleb128 sleb128Go sleb32 sleb64 encVec encStr encValType
  encSection encInstr encInstrs encFuncType groupLocals encFuncBody encDataSeg encodeModule)

/-! ## Low-Level Byte & String Helpers -/

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem uint8_ofNat_and_7F (n : Nat) (hn : n < 128) :
    (UInt8.ofNat n &&& 0x7F).toNat = n := by
  have h1 : (UInt8.ofNat n &&& 0x7F).toNat = (n % 256) &&& 127 := by
    simp [UInt8.toNat_and, UInt8.toNat_ofNat]
  rw [h1, Nat.mod_eq_of_lt (by omega : n < 256)]
  have h7 : (127 : Nat) = 2 ^ 7 - 1 := by decide
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt hn

private theorem uint8_ofNat_and_80_lo (n : Nat) (hn : n < 128) :
    (UInt8.ofNat n &&& 0x80) = 0 := by
  apply uint8_eq_of_toNat_eq
  have h1 : (UInt8.ofNat n &&& 0x80).toNat = (n % 256) &&& 128 := by
    simp [UInt8.toNat_and, UInt8.toNat_ofNat]
  rw [h1, Nat.mod_eq_of_lt (by omega : n < 256)]
  have : n &&& 128 = 0 := by
    have hlt : n < 2 ^ 7 := hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    by_cases hi : i = 7
    · subst hi
      rw [Nat.testBit_lt_two_pow hlt]
      simp
    · have : Nat.testBit 128 i = false := by
        have h128 : (128 : Nat) = 2 ^ 7 := by decide
        rw [h128, Nat.testBit_two_pow]
        simp [Ne.symm hi]
      rw [this]
      simp
  simpa using this

private theorem uint8_ofNat_and_7F_hi (n : Nat) (hn : n < 128) :
    (UInt8.ofNat (n + 128) &&& 0x7F).toNat = n := by
  have h1 : (UInt8.ofNat (n + 128) &&& 0x7F).toNat = ((n + 128) % 256) &&& 127 := by
    simp [UInt8.toNat_and, UInt8.toNat_ofNat]
  rw [h1, Nat.mod_eq_of_lt (by omega : n + 128 < 256)]
  have h7 : (127 : Nat) = 2 ^ 7 - 1 := by decide
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem uint8_ofNat_and_80_hi (n : Nat) (hn : n < 128) :
    (UInt8.ofNat (n + 128) &&& 0x80 == 0) = false := by
  suffices h : (UInt8.ofNat (n + 128) &&& 0x80).toNat = 128 by
    have hne : (UInt8.ofNat (n + 128) &&& 0x80) ≠ 0 := by
      intro heq
      rw [heq] at h
      simp at h
    exact beq_false_of_ne hne
  have h1 : (UInt8.ofNat (n + 128) &&& 0x80).toNat = ((n + 128) % 256) &&& 128 := by
    simp [UInt8.toNat_and, UInt8.toNat_ofNat]
  rw [h1, Nat.mod_eq_of_lt (by omega : n + 128 < 256)]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  by_cases hi : i = 7
  · subst hi
    have h128 : Nat.testBit 128 7 = true := by decide
    have hsum : Nat.testBit (n + 128) 7 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [decide_eq_true_eq]
      omega
    simp [h128, hsum]
  · have h128 : Nat.testBit 128 i = false := by
      have : (128 : Nat) = 2 ^ 7 := by decide
      rw [this, Nat.testBit_two_pow]
      simp [Ne.symm hi]
    simp [h128]

private theorem uint8_ofNat_and_40_lo (n : Nat) (hn : n < 64) :
    (UInt8.ofNat n &&& 0x40) = 0 := by
  apply uint8_eq_of_toNat_eq
  have h1 : (UInt8.ofNat n &&& 0x40).toNat = (n % 256) &&& 64 := by
    simp [UInt8.toNat_and, UInt8.toNat_ofNat]
  rw [h1, Nat.mod_eq_of_lt (by omega : n < 256)]
  have : n &&& 64 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    by_cases hi : i = 6
    · subst hi
      rw [Nat.testBit_lt_two_pow (by omega : n < 2 ^ 6)]
      simp
    · have : Nat.testBit 64 i = false := by
        have : (64 : Nat) = 2 ^ 6 := by decide
        rw [this, Nat.testBit_two_pow]
        simp [Ne.symm hi]
      rw [this]
      simp
  simpa using this

private theorem uint8_ofNat_and_40_hi (n : Nat) (hlo : 64 ≤ n) (hhi : n < 128) :
    (UInt8.ofNat n &&& 0x40 == 0) = false := by
  suffices h : (UInt8.ofNat n &&& 0x40).toNat = 64 by
    have hne : (UInt8.ofNat n &&& 0x40) ≠ 0 := by
      intro heq
      rw [heq] at h
      simp at h
    exact beq_false_of_ne hne
  have h1 : (UInt8.ofNat n &&& 0x40).toNat = (n % 256) &&& 64 := by
    simp [UInt8.toNat_and, UInt8.toNat_ofNat]
  rw [h1, Nat.mod_eq_of_lt (by omega : n < 256)]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  by_cases hi : i = 6
  · subst hi
    have h64 : Nat.testBit 64 6 = true := by decide
    have hn6 : Nat.testBit n 6 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [decide_eq_true_eq]
      omega
    simp [h64, hn6]
  · have h64 : Nat.testBit 64 i = false := by
      have : (64 : Nat) = 2 ^ 6 := by decide
      rw [this, Nat.testBit_two_pow]
      simp [Ne.symm hi]
    simp [h64]

private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  suffices ∀ i r, ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i by
    simpa [ByteArray.toList] using this 0 []
  intro i r
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r hi ih =>
    rw [ih]
    have hi' : i < bs.data.size := hi
    have hget : bs.get! i = bs.data[i]'hi' := by
      simp only [ByteArray.get!]
      exact getElem!_pos bs.data i hi'
    have hdrop : bs.data.toList.drop i = (bs.data[i]'hi') :: bs.data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; exact hi')]
      rfl
    rw [hget, hdrop]
    simp [List.reverse_cons, List.append_assoc]
  | case2 i r hi =>
    have hge : bs.data.toList.length ≤ i := by
      simp only [Array.length_toList]
      exact Nat.le_of_not_lt hi
    rw [List.drop_of_length_le hge, List.append_nil]

private theorem string_toUTF8_toList_length (s : String) :
    s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [byteArray_toList_eq_data_toList, Array.length_toList]
  rfl

private theorem string_fromUTF8_toUTF8_toList (s : String) :
    String.fromUTF8? (ByteArray.mk s.toUTF8.toList.toArray) = some s := by
  have hba : ByteArray.mk s.toUTF8.toList.toArray = s.toUTF8 := by
    rw [byteArray_toList_eq_data_toList]
  rw [hba]
  cases s with
  | ofByteArray ba hvalid =>
    simp [String.fromUTF8?, String.toUTF8, String.fromUTF8, hvalid]

private theorem uint8_toBitVec_ofNat_toNat (b : BitVec 8) :
    (UInt8.ofNat b.toNat).toBitVec = b := by
  simp

private theorem nat_le_sum_of_mem : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum
  | [], _, h => nomatch h
  | a :: as, x, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have ih := nat_le_sum_of_mem as x hmem
      omega

/-! ## ULEB128 Round-Trip and Length Bounds -/

private theorem decodeUlebGo_uleb128Go :
    ∀ k e f n (rest : Bytes), 1 ≤ k → k ≤ e → k ≤ f → n < 128 ^ k →
      decodeUlebGo f (uleb128Go e n ++ rest) = .ok (n, rest)
  | 0, _, _, _, _, hk, _, _, _ => by omega
  | k + 1, e, f, n, rest, _, hke, hkf, hn => by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [uleb128Go]
    by_cases hhi : n / 128 = 0
    · have hn128 : n < 128 := by omega
      have hmod : n % 128 = n := Nat.mod_eq_of_lt hn128
      simp only [hhi, beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        decodeUlebGo, hmod]
      rw [uint8_ofNat_and_80_lo n hn128, uint8_ofNat_and_7F n hn128]
      simp
    · have hk1 : 1 ≤ k := by
        cases k with
        | zero => simp at hn; omega
        | succ _ => omega
      have hdiv : n / 128 < 128 ^ k := by
        have hp : 128 ^ (k + 1) = 128 ^ k * 128 := Nat.pow_succ 128 k
        omega
      have hbeq : (n / 128 == 0) = false := beq_false_of_ne hhi
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.cons_append, decodeUlebGo,
        uint8_ofNat_and_80_hi _ (Nat.mod_lt n (by decide)),
        uint8_ofNat_and_7F_hi _ (Nat.mod_lt n (by decide))]
      have ih := decodeUlebGo_uleb128Go k e' f' (n / 128) rest hk1 (by omega) (by omega) hdiv
      simp only [bind, Except.bind, ih, Except.ok.injEq, Prod.mk.injEq, and_true]
      omega

private theorem uleb128Go_length_le :
    ∀ k e n, 1 ≤ k → k ≤ e → n < 128 ^ k → (uleb128Go e n).length ≤ k
  | 0, _, _, hk, _, _ => by omega
  | k + 1, e, n, _, hke, hn => by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    simp only [uleb128Go]
    by_cases hhi : n / 128 = 0
    · simp only [hhi, beq_self_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
      omega
    · have hk1 : 1 ≤ k := by
        cases k with
        | zero => simp at hn; omega
        | succ _ => omega
      have hdiv : n / 128 < 128 ^ k := by
        have hp : 128 ^ (k + 1) = 128 ^ k * 128 := Nat.pow_succ 128 k
        omega
      have hbeq : (n / 128 == 0) = false := beq_false_of_ne hhi
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have ih := uleb128Go_length_le k e' (n / 128) hk1 (by omega) hdiv
      omega

theorem decodeUleb_uleb128 (n : Nat) (rest : Bytes) (hn : n < 2^32) :
    decodeUleb (uleb128 n ++ rest) = .ok (n, rest) := by
  have h128 : n < 128 ^ 5 := by omega
  have hgo := decodeUlebGo_uleb128Go 5 16 5 n rest (by decide) (by decide) (by decide) h128
  unfold decodeUleb uleb128
  simp only [bind, Except.bind, hgo, hn, ↓reduceIte]

theorem uleb128_length_le (n : Nat) (hn : n < 2^32) :
    (uleb128 n).length ≤ 5 :=
  uleb128Go_length_le 5 16 n (by decide) (by decide) (by omega)

/-! ## SLEB128 Round-Trip and Length Bounds -/

private theorem decodeSlebGo_sleb128Go :
    ∀ k e f (n : Int) (rest : Bytes), 1 ≤ k → k ≤ e → k ≤ f →
      -(64 * (128 : Int) ^ (k - 1)) ≤ n → n < 64 * (128 : Int) ^ (k - 1) →
      decodeSlebGo f (sleb128Go e n ++ rest) = .ok (n, rest)
  | 0, _, _, _, _, hk, _, _, _, _ => by omega
  | k + 1, e, f, n, rest, _, hke, hkf, hlo, hhi => by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hmod_nonneg : 0 ≤ n.emod 128 := Int.emod_nonneg n (by decide)
    have hmod_lt : n.emod 128 < 128 := Int.emod_lt_of_pos n (by decide)
    have hbyte_lt : (n.emod 128).toNat < 128 := by omega
    have hdiv_mod : 128 * n.ediv 128 + n.emod 128 = n := Int.mul_ediv_add_emod n 128
    simp only [sleb128Go]
    by_cases hstop : (n.ediv 128 == 0 && decide ((n.emod 128).toNat < 64)) ||
                     (n.ediv 128 == -1 && decide ((n.emod 128).toNat ≥ 64))
    · simp only [hstop, ↓reduceIte, List.cons_append, List.nil_append, decodeSlebGo,
        uint8_ofNat_and_80_lo _ hbyte_lt, beq_self_eq_true,
        uint8_ofNat_and_7F _ hbyte_lt]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hstop
      rcases hstop with ⟨hd0, hb64⟩ | ⟨hd1, hb64⟩
      · simp only [uint8_ofNat_and_40_lo _ hb64, beq_self_eq_true, ↓reduceIte,
          Except.ok.injEq, Prod.mk.injEq, and_true]
        omega
      · simp only [uint8_ofNat_and_40_hi _ hb64 hbyte_lt, Bool.false_eq_true, ↓reduceIte,
          Except.ok.injEq, Prod.mk.injEq, and_true]
        omega
    · simp only [Bool.not_eq_true] at hstop
      have hk1 : 1 ≤ k := by
        cases k with
        | zero =>
          simp only [Nat.add_sub_cancel, Int.pow_zero, Int.mul_one] at hlo hhi
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
            decide_eq_false_iff_not] at hstop
          omega
        | succ _ => omega
      have hpow : (128 : Int) ^ k = (128 : Int) ^ (k - 1) * 128 := by
        conv => lhs; rw [show k = (k - 1) + 1 by omega, Int.pow_succ]
      simp only [Nat.add_sub_cancel] at hlo hhi
      have hdiv_lo : -(64 * (128 : Int) ^ (k - 1)) ≤ n.ediv 128 := by
        rw [hpow] at hlo
        omega
      have hdiv_hi : n.ediv 128 < 64 * (128 : Int) ^ (k - 1) := by
        rw [hpow] at hhi
        omega
      simp only [hstop, Bool.false_eq_true, ↓reduceIte, List.cons_append, decodeSlebGo,
        uint8_ofNat_and_80_hi _ hbyte_lt, uint8_ofNat_and_7F_hi _ hbyte_lt]
      have ih := decodeSlebGo_sleb128Go k e' f' (n.ediv 128) rest hk1 (by omega) (by omega) hdiv_lo hdiv_hi
      simp only [bind, Except.bind, ih, Except.ok.injEq, Prod.mk.injEq, and_true]
      omega

private theorem sleb128Go_length_le :
    ∀ k e (n : Int), 1 ≤ k → k ≤ e →
      -(64 * (128 : Int) ^ (k - 1)) ≤ n → n < 64 * (128 : Int) ^ (k - 1) →
      (sleb128Go e n).length ≤ k
  | 0, _, _, hk, _, _, _ => by omega
  | k + 1, e, n, _, hke, hlo, hhi => by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have hmod_nonneg : 0 ≤ n.emod 128 := Int.emod_nonneg n (by decide)
    have hmod_lt : n.emod 128 < 128 := Int.emod_lt_of_pos n (by decide)
    have hdiv_mod : 128 * n.ediv 128 + n.emod 128 = n := Int.mul_ediv_add_emod n 128
    simp only [sleb128Go]
    by_cases hstop : (n.ediv 128 == 0 && decide ((n.emod 128).toNat < 64)) ||
                     (n.ediv 128 == -1 && decide ((n.emod 128).toNat ≥ 64))
    · simp only [hstop, ↓reduceIte, List.length_cons, List.length_nil]
      omega
    · simp only [Bool.not_eq_true] at hstop
      have hk1 : 1 ≤ k := by
        cases k with
        | zero =>
          simp only [Nat.add_sub_cancel, Int.pow_zero, Int.mul_one] at hlo hhi
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
            decide_eq_false_iff_not] at hstop
          omega
        | succ _ => omega
      have hpow : (128 : Int) ^ k = (128 : Int) ^ (k - 1) * 128 := by
        conv => lhs; rw [show k = (k - 1) + 1 by omega, Int.pow_succ]
      simp only [Nat.add_sub_cancel] at hlo hhi
      have hdiv_lo : -(64 * (128 : Int) ^ (k - 1)) ≤ n.ediv 128 := by
        rw [hpow] at hlo; omega
      have hdiv_hi : n.ediv 128 < 64 * (128 : Int) ^ (k - 1) := by
        rw [hpow] at hhi; omega
      simp only [hstop, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have ih := sleb128Go_length_le k e' (n.ediv 128) hk1 (by omega) hdiv_lo hdiv_hi
      omega

theorem decodeSleb32_sleb32 (v : BitVec 32) (rest : Bytes) :
    decodeSleb32 (sleb32 v ++ rest) = .ok (v, rest) := by
  have hlo : -(2 ^ 31 : Int) ≤ v.toInt := by simpa using BitVec.le_toInt (x := v)
  have hhi : v.toInt < (2 ^ 31 : Int) := by simpa using BitVec.toInt_lt (x := v)
  have hgo := decodeSlebGo_sleb128Go 5 16 5 v.toInt rest (by decide) (by decide) (by decide)
    (by omega) (by omega)
  unfold decodeSleb32 sleb32
  simp only [bind, Except.bind, hgo]
  have hcond : (decide (-(2 ^ 31 : Int) ≤ v.toInt) && decide (v.toInt < 2 ^ 31)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [hcond, ↓reduceIte, BitVec.ofInt_toInt]

theorem decodeSleb64_sleb64 (v : BitVec 64) (rest : Bytes) :
    decodeSleb64 (sleb64 v ++ rest) = .ok (v, rest) := by
  have hlo : -(2 ^ 63 : Int) ≤ v.toInt := by simpa using BitVec.le_toInt (x := v)
  have hhi : v.toInt < (2 ^ 63 : Int) := by simpa using BitVec.toInt_lt (x := v)
  have hgo := decodeSlebGo_sleb128Go 10 16 10 v.toInt rest (by decide) (by decide) (by decide)
    (by omega) (by omega)
  unfold decodeSleb64 sleb64
  simp only [bind, Except.bind, hgo]
  have hcond : (decide (-(2 ^ 63 : Int) ≤ v.toInt) && decide (v.toInt < 2 ^ 63)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [hcond, ↓reduceIte, BitVec.ofInt_toInt]

theorem sleb32_length_le (v : BitVec 32) : (sleb32 v).length ≤ 5 := by
  have hlo : -(2 ^ 31 : Int) ≤ v.toInt := by simpa using BitVec.le_toInt (x := v)
  have hhi : v.toInt < (2 ^ 31 : Int) := by simpa using BitVec.toInt_lt (x := v)
  exact sleb128Go_length_le 5 16 v.toInt (by decide) (by decide) (by omega) (by omega)

theorem sleb64_length_le (v : BitVec 64) : (sleb64 v).length ≤ 10 := by
  have hlo : -(2 ^ 63 : Int) ≤ v.toInt := by simpa using BitVec.le_toInt (x := v)
  have hhi : v.toInt < (2 ^ 63 : Int) := by simpa using BitVec.toInt_lt (x := v)
  exact sleb128Go_length_le 10 16 v.toInt (by decide) (by decide) (by omega) (by omega)

/-! ## Combinator Round-Trip Lemmas -/

theorem takeBytes_append (xs rest : Bytes) :
    takeBytes xs.length (xs ++ rest) = .ok (xs, rest) := by
  simp [takeBytes]

private theorem decodeRepeat_map {α : Type} (enc : α → Bytes)
    (dec : Bytes → Except String (α × Bytes)) :
    ∀ (xs : List α) (rest : Bytes),
      (∀ x ∈ xs, ∀ r, dec (enc x ++ r) = .ok (x, r)) →
      decodeRepeat dec xs.length ((xs.map enc).flatten ++ rest) = .ok (xs, rest)
  | [], rest, _ => by simp [decodeRepeat]
  | x :: xs, rest, hitem => by
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc,
      decodeRepeat, bind, Except.bind]
    rw [hitem x (by simp) ((xs.map enc).flatten ++ rest)]
    have ih := decodeRepeat_map enc dec xs rest (fun y hy => hitem y (by simp [hy]))
    simp [ih]

theorem decodeVec_encVec {α : Type} (enc : α → Bytes)
    (dec : Bytes → Except String (α × Bytes))
    (xs : List α) (rest : Bytes) (hlen : xs.length < 2^32)
    (hitem : ∀ x ∈ xs, ∀ r, dec (enc x ++ r) = .ok (x, r)) :
    decodeVec dec (encVec (xs.map enc) ++ rest) = .ok (xs, rest) := by
  simp only [decodeVec, encVec, List.length_map, List.append_assoc, bind, Except.bind]
  rw [decodeUleb_uleb128 xs.length _ hlen]
  exact decodeRepeat_map enc dec xs rest hitem

theorem decodeStr_encStr (s : String) (rest : Bytes) (hlen : s.utf8ByteSize < 2^32) :
    decodeStr (encStr s ++ rest) = .ok (s, rest) := by
  have hlen' : s.toUTF8.toList.length < 2^32 := by
    rw [string_toUTF8_toList_length]; exact hlen
  simp only [decodeStr, encStr, List.append_assoc, bind, Except.bind,
    decodeUleb_uleb128 s.toUTF8.toList.length _ hlen',
    takeBytes_append s.toUTF8.toList rest,
    string_fromUTF8_toUTF8_toList]

theorem decodeValType_encValType (t : ValType) (rest : Bytes) :
    decodeValType (encValType t :: rest) = .ok (t, rest) := by
  cases t <;> rfl

theorem decodeMemArg_zero (maxAlign off : Nat) (rest : Bytes) (hoff : off < 2^32) :
    decodeMemArg maxAlign (0x00 :: (uleb128 off ++ rest)) = .ok (off, rest) := by
  have h0 : decodeUleb (0x00 :: (uleb128 off ++ rest)) = .ok (0, uleb128 off ++ rest) := by
    rfl
  simp only [decodeMemArg, bind, Except.bind, h0, Nat.zero_le, ↓reduceIte]
  exact decodeUleb_uleb128 off rest hoff

/-! ## Instruction Well-Formedness, Size Bounds, and Round-Trip -/

mutual
def instrWF : Instr → Bool
  | .localGet i | .localSet i | .localTee i => decide (i < 2^32)
  | .i32Load off | .i32Load8U off | .i64Load off
  | .i32Store off | .i32Store8 off | .i64Store off => decide (off < 2^32)
  | .br d | .brIf d => decide (d < 2^32)
  | .call f => decide (f < 2^32)
  | .block body | .loop body => instrsWF body
  | .ifElse tb eb => instrsWF tb && instrsWF eb
  | _ => true

def instrsWF : List Instr → Bool
  | [] => true
  | i :: is => instrWF i && instrsWF is
end

mutual
def instrSizeBound : Instr → Nat
  | .block body | .loop body => 3 + instrsSizeBound body
  | .ifElse tb eb => 4 + instrsSizeBound tb + instrsSizeBound eb
  | _ => 11

def instrsSizeBound : List Instr → Nat
  | [] => 0
  | i :: is => instrSizeBound i + instrsSizeBound is
end

private theorem encInstr_head_valid (i : Instr) :
    ∃ b tail, encInstr i = b :: tail ∧ b ≠ 0x05 ∧ b ≠ 0x0B := by
  cases i with
  | ifElse tb eb =>
    cases eb <;> exact ⟨0x04, _, rfl, by decide, by decide⟩
  | _ => exact ⟨_, _, rfl, by decide, by decide⟩

private theorem encInstr_length_pos (i : Instr) : 1 ≤ (encInstr i).length := by
  obtain ⟨b, tail, h, _, _⟩ := encInstr_head_valid i
  rw [h]; simp

mutual
private theorem encInstr_length_le :
    ∀ (i : Instr), instrWF i = true → (encInstr i).length ≤ instrSizeBound i
  | .i32Const v, _ => by
    simp only [encInstr, instrSizeBound, List.length_append, List.length_cons, List.length_nil]
    have := sleb32_length_le v; omega
  | .i64Const v, _ => by
    simp only [encInstr, instrSizeBound, List.length_append, List.length_cons, List.length_nil]
    have := sleb64_length_le v; omega
  | .localGet i, hwf | .localSet i, hwf | .localTee i, hwf
  | .br i, hwf | .brIf i, hwf | .call i, hwf => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, instrSizeBound, List.length_append, List.length_cons, List.length_nil]
    have := uleb128_length_le i hwf; omega
  | .i32Load off, hwf | .i32Load8U off, hwf | .i64Load off, hwf
  | .i32Store off, hwf | .i32Store8 off, hwf | .i64Store off, hwf => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, instrSizeBound, List.length_append, List.length_cons, List.length_nil]
    have := uleb128_length_le off hwf; omega
  | .block body, hwf | .loop body, hwf => by
    simp only [instrWF] at hwf
    simp only [encInstr, instrSizeBound, List.length_append, List.length_cons, List.length_nil]
    have ih := encInstrs_length_le body hwf; omega
  | .ifElse tb eb, hwf => by
    simp only [instrWF, Bool.and_eq_true] at hwf
    have ih1 := encInstrs_length_le tb hwf.1
    have ih2 := encInstrs_length_le eb hwf.2
    cases eb with
    | nil =>
      simp only [encInstr, instrSizeBound, List.length_append, List.length_cons, List.length_nil]
      omega
    | cons e es =>
      simp only [encInstr, instrSizeBound, List.length_append, List.length_cons, List.length_nil]
      omega
  | .memoryFill, _ | .memoryCopy, _
  | .i32Add, _ | .i32Sub, _ | .i32Mul, _ | .i32DivU, _ | .i32RemU, _
  | .i32And, _ | .i32Or, _ | .i32Xor, _ | .i32Shl, _ | .i32ShrU, _ | .i32Rotr, _
  | .i32Eqz, _ | .i32Eq, _ | .i32Ne, _ | .i32LtU, _ | .i32LeU, _ | .i32GtU, _ | .i32GeU, _
  | .i64Add, _ | .i64Sub, _ | .i64And, _ | .i64Or, _ | .i64Xor, _
  | .i64Shl, _ | .i64ShrU, _ | .i64Rotl, _ | .i64Rotr, _
  | .i32WrapI64, _ | .i64ExtendI32U, _ | .drop, _ | .ret, _ => by
    decide

private theorem encInstrs_length_le :
    ∀ (is : List Instr), instrsWF is = true → (encInstrs is).length ≤ instrsSizeBound is
  | [], _ => by simp [encInstrs, instrsSizeBound]
  | i :: is, hwf => by
    simp only [instrsWF, Bool.and_eq_true] at hwf
    simp only [encInstrs, instrsSizeBound, List.length_append]
    have h1 := encInstr_length_le i hwf.1
    have h2 := encInstrs_length_le is hwf.2
    omega
end

/-- Valid trailing delimiters where `decodeInstrs` terminates. -/
def isExprTerm : Bytes → Prop
  | [] => True
  | 0x0B :: _ => True
  | 0x05 :: _ => True
  | _ => False

mutual
private theorem decodeInstrGo_encInstr :
    ∀ (i : Instr) (fuel : Nat) (rest : Bytes),
      instrWF i = true → (encInstr i).length ≤ fuel →
      decodeInstrGo fuel (encInstr i ++ rest) = .ok (i, rest)
  | i, 0, rest, _, hfuel => by
    have := encInstr_length_pos i; omega
  | .i32Const v, fuel + 1, rest, _, _ => by
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeSleb32_sleb32]
  | .i64Const v, fuel + 1, rest, _, _ => by
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeSleb64_sleb64]
  | .localGet idx, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeUleb_uleb128 idx rest hwf]
  | .localSet idx, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeUleb_uleb128 idx rest hwf]
  | .localTee idx, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeUleb_uleb128 idx rest hwf]
  | .i32Load off, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeMemArg_zero 2 off rest hwf]
  | .i32Load8U off, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeMemArg_zero 0 off rest hwf]
  | .i64Load off, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeMemArg_zero 3 off rest hwf]
  | .i32Store off, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeMemArg_zero 2 off rest hwf]
  | .i32Store8 off, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeMemArg_zero 0 off rest hwf]
  | .i64Store off, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeMemArg_zero 3 off rest hwf]
  | .br d, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeUleb_uleb128 d rest hwf]
  | .brIf d, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeUleb_uleb128 d rest hwf]
  | .call f, fuel + 1, rest, hwf, _ => by
    simp only [instrWF, decide_eq_true_eq] at hwf
    simp only [encInstr, List.cons_append, List.nil_append, decodeInstrGo, bind, Except.bind,
      decodeUleb_uleb128 f rest hwf]
  | .block body, fuel + 1, rest, hwf, hfuel => by
    simp only [instrWF] at hwf
    simp only [encInstr, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append,
      decodeInstrGo, bind, Except.bind,
      decodeInstrsGo_encInstrs body fuel (0x0B :: rest) hwf trivial (by omega)]
  | .loop body, fuel + 1, rest, hwf, hfuel => by
    simp only [instrWF] at hwf
    simp only [encInstr, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append,
      decodeInstrGo, bind, Except.bind,
      decodeInstrsGo_encInstrs body fuel (0x0B :: rest) hwf trivial (by omega)]
  | .ifElse tb eb, fuel + 1, rest, hwf, hfuel => by
    simp only [instrWF, Bool.and_eq_true] at hwf
    cases eb with
    | nil =>
      simp only [encInstr, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append,
        decodeInstrGo, bind, Except.bind,
        decodeInstrsGo_encInstrs tb fuel (0x0B :: rest) hwf.1 trivial (by omega)]
    | cons e es =>
      simp only [encInstr, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [encInstr, List.append_assoc, List.cons_append, List.nil_append,
        decodeInstrGo, bind, Except.bind,
        decodeInstrsGo_encInstrs tb fuel (0x05 :: (encInstrs (e :: es) ++ 0x0B :: rest))
          hwf.1 trivial (by omega),
        decodeInstrsGo_encInstrs (e :: es) fuel (0x0B :: rest) hwf.2 trivial (by omega)]
  | .memoryFill, _ + 1, _, _, _ => rfl
  | .memoryCopy, _ + 1, _, _, _ => rfl
  | .i32Add, _ + 1, _, _, _ | .i32Sub, _ + 1, _, _, _ | .i32Mul, _ + 1, _, _, _
  | .i32DivU, _ + 1, _, _, _ | .i32RemU, _ + 1, _, _, _
  | .i32And, _ + 1, _, _, _ | .i32Or, _ + 1, _, _, _ | .i32Xor, _ + 1, _, _, _
  | .i32Shl, _ + 1, _, _, _ | .i32ShrU, _ + 1, _, _, _ | .i32Rotr, _ + 1, _, _, _
  | .i32Eqz, _ + 1, _, _, _ | .i32Eq, _ + 1, _, _, _ | .i32Ne, _ + 1, _, _, _
  | .i32LtU, _ + 1, _, _, _ | .i32LeU, _ + 1, _, _, _ | .i32GtU, _ + 1, _, _, _ | .i32GeU, _ + 1, _, _, _
  | .i64Add, _ + 1, _, _, _ | .i64Sub, _ + 1, _, _, _
  | .i64And, _ + 1, _, _, _ | .i64Or, _ + 1, _, _, _ | .i64Xor, _ + 1, _, _, _
  | .i64Shl, _ + 1, _, _, _ | .i64ShrU, _ + 1, _, _, _ | .i64Rotl, _ + 1, _, _, _ | .i64Rotr, _ + 1, _, _, _
  | .i32WrapI64, _ + 1, _, _, _ | .i64ExtendI32U, _ + 1, _, _, _
  | .drop, _ + 1, _, _, _ | .ret, _ + 1, _, _, _ => rfl

private theorem decodeInstrsGo_encInstrs :
    ∀ (is : List Instr) (fuel : Nat) (rest : Bytes),
      instrsWF is = true → isExprTerm rest → (encInstrs is).length + 1 ≤ fuel →
      decodeInstrsGo fuel (encInstrs is ++ rest) = .ok (is, rest)
  | [], fuel, rest, _, hterm, _ => by
    cases rest with
    | nil => cases fuel <;> rfl
    | cons b bs =>
      unfold isExprTerm at hterm
      split at hterm
      · contradiction
      · rename_i heq; rw [heq]; cases fuel <;> rfl
      · rename_i heq; rw [heq]; cases fuel <;> rfl
      · exact hterm.elim
  | i :: is, 0, _, _, _, hfuel => by omega
  | i :: is, fuel + 1, rest, hwf, hterm, hfuel => by
    simp only [instrsWF, Bool.and_eq_true] at hwf
    simp only [encInstrs, List.length_append] at hfuel
    have hpos := encInstr_length_pos i
    obtain ⟨b, tail, hhead, hb5, hbB⟩ := encInstr_head_valid i
    simp only [encInstrs, List.append_assoc]
    have hmatch :
        decodeInstrsGo (fuel + 1) (encInstr i ++ (encInstrs is ++ rest)) =
          (do
            let (i', rest1) ← decodeInstrGo fuel (encInstr i ++ (encInstrs is ++ rest))
            let (is', rest2) ← decodeInstrsGo fuel rest1
            .ok (i' :: is', rest2)) := by
      rw [hhead, List.cons_append]
      conv => lhs; unfold decodeInstrsGo
      split
      · contradiction
      · rename_i heq; injection heq with h1; exact (hbB h1).elim
      · rename_i heq; injection heq with h1; exact (hb5 h1).elim
      · rfl
    rw [hmatch]
    simp only [bind, Except.bind,
      decodeInstrGo_encInstr i fuel (encInstrs is ++ rest) hwf.1 (by omega),
      decodeInstrsGo_encInstrs is fuel rest hwf.2 hterm (by omega)]
end

theorem decodeInstr_encInstr (i : Instr) (rest : Bytes) (hwf : instrWF i = true) :
    decodeInstr (encInstr i ++ rest) = .ok (i, rest) := by
  apply decodeInstrGo_encInstr i _ rest hwf
  simp only [List.length_append]; omega

theorem decodeInstrs_encInstrs (is : List Instr) (rest : Bytes)
    (hwf : instrsWF is = true) (hterm : isExprTerm rest) :
    decodeInstrs (encInstrs is ++ rest) = .ok (is, rest) := by
  apply decodeInstrsGo_encInstrs is _ rest hwf hterm
  simp only [List.length_append]; omega

/-! ## Locals Grouping & Section Round-Trip Lemmas -/

private theorem valType_eq_of_beq {a b : ValType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem expandLocals_groupLocals : ∀ ts : List ValType, expandLocals (groupLocals ts) = ts
  | [] => rfl
  | t :: ts => by
    have ih := expandLocals_groupLocals ts
    simp only [groupLocals]
    cases h : groupLocals ts with
    | nil =>
      rw [h] at ih
      simp only [expandLocals, List.flatMap_nil] at ih
      subst ih
      rfl
    | cons p rest =>
      obtain ⟨k, t'⟩ := p
      rw [h] at ih
      by_cases heq : t == t'
      · have htt : t = t' := valType_eq_of_beq heq
        subst htt
        simp only [heq, ↓reduceIte, expandLocals, List.flatMap_cons, List.replicate_succ,
          List.cons_append]
        simpa [expandLocals] using congrArg (List.cons t) ih
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, expandLocals, List.flatMap_cons,
          List.replicate_one, List.singleton_append]
        simpa [expandLocals] using congrArg (List.cons t) ih

private theorem groupLocals_length_le : ∀ ts : List ValType, (groupLocals ts).length ≤ ts.length
  | [] => by simp [groupLocals]
  | t :: ts => by
    have ih := groupLocals_length_le ts
    simp only [groupLocals, List.length_cons]
    cases h : groupLocals ts with
    | nil => simp
    | cons p rest =>
      rw [h, List.length_cons] at ih
      obtain ⟨k, t'⟩ := p
      by_cases heq : t == t' <;> simp [heq] <;> omega

private theorem groupLocals_sum_eq (ts : List ValType) :
    ((groupLocals ts).map Prod.fst).sum = ts.length := by
  have hlen := congrArg List.length (expandLocals_groupLocals ts)
  rw [← hlen]
  generalize groupLocals ts = gs
  induction gs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, t⟩ := p
    simp only [expandLocals, List.flatMap_cons, List.length_append, List.length_replicate,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem groupLocals_mem_le (ts : List ValType) :
    ∀ p ∈ groupLocals ts, p.1 ≤ ts.length := by
  intro p hp
  have hsum := groupLocals_sum_eq ts
  rw [← hsum]
  exact nat_le_sum_of_mem _ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem length_flatten_map_le {α : Type} (f : α → Bytes) (b : α → Nat) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ b x) →
      (xs.map f).flatten.length ≤ (xs.map b).sum
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]
    have h1 := h x (by simp)
    have h2 := length_flatten_map_le f b xs (fun y hy => h y (by simp [hy]))
    omega

private theorem encVec_length_le {α : Type} (f : α → Bytes) (b : α → Nat)
    (xs : List α) (hlen : xs.length < 2^32) (h : ∀ x ∈ xs, (f x).length ≤ b x) :
    (encVec (xs.map f)).length ≤ 5 + (xs.map b).sum := by
  simp only [encVec, List.length_append, List.length_map]
  have h1 := uleb128_length_le xs.length hlen
  have h2 := length_flatten_map_le f b xs h
  omega

private theorem decodeFuncType_encFuncType (fn : Func) (rest : Bytes)
    (hp : fn.params.length < 2^32) (hr : fn.results.length < 2^32) :
    decodeFuncType (encFuncType fn ++ rest) =
      .ok ({ params := fn.params, results := fn.results }, rest) := by
  simp only [encFuncType, List.cons_append, List.nil_append, List.append_assoc,
    decodeFuncType, bind, Except.bind]
  have hparams :
      decodeVec decodeValType
        (uleb128 fn.params.length ++ (fn.params.map encValType ++
          (uleb128 fn.results.length ++ (fn.results.map encValType ++ rest)))) =
      .ok (fn.params, uleb128 fn.results.length ++ (fn.results.map encValType ++ rest)) := by
    have hflat : (fn.params.map (fun t => [encValType t])).flatten = fn.params.map encValType := by
      induction fn.params with
      | nil => rfl
      | cons t ts ih => simp [ih]
    have hvec := decodeVec_encVec (fun t => [encValType t]) decodeValType fn.params
      (uleb128 fn.results.length ++ (fn.results.map encValType ++ rest)) hp
      (fun t _ r => decodeValType_encValType t r)
    simpa [encVec, hflat, List.append_assoc] using hvec
  have hresults :
      decodeVec decodeValType (uleb128 fn.results.length ++ (fn.results.map encValType ++ rest)) =
      .ok (fn.results, rest) := by
    have hflat : (fn.results.map (fun t => [encValType t])).flatten = fn.results.map encValType := by
      induction fn.results with
      | nil => rfl
      | cons t ts ih => simp [ih]
    have hvec := decodeVec_encVec (fun t => [encValType t]) decodeValType fn.results rest hr
      (fun t _ r => decodeValType_encValType t r)
    simpa [encVec, hflat, List.append_assoc] using hvec
  simp only [hparams, hresults]

def funcBodyInnerSizeBound (fn : Func) : Nat :=
  5 + 6 * fn.locals.length + instrsSizeBound fn.body + 1

private theorem decodeFuncBody_encFuncBody (fn : Func) (rest : Bytes)
    (hlocs : fn.locals.length < 2^32)
    (hbodyWF : instrsWF fn.body = true)
    (hsize : funcBodyInnerSizeBound fn < 2^32) :
    decodeFuncBody (encFuncBody fn ++ rest) = .ok ((fn.locals, fn.body), rest) := by
  let groups := groupLocals fn.locals
  let encGrp : Nat × ValType → Bytes := fun (k, t) => uleb128 k ++ [encValType t]
  let locBytes := encVec (groups.map encGrp)
  let body := locBytes ++ encInstrs fn.body ++ [0x0B]
  have hgl : groups.length ≤ fn.locals.length := groupLocals_length_le fn.locals
  have hgroups_len : groups.length < 2^32 := Nat.lt_of_le_of_lt hgl hlocs
  have hloc_bound : locBytes.length ≤ 5 + 6 * fn.locals.length := by
    have h1 : locBytes.length ≤ 5 + (groups.map (fun _ => 6)).sum := by
      apply encVec_length_le encGrp (fun _ => 6) groups hgroups_len
      intro p hp
      have hk : p.1 < 2^32 := Nat.lt_of_le_of_lt (groupLocals_mem_le fn.locals p hp) hlocs
      simp only [encGrp, List.length_append, List.length_cons, List.length_nil]
      have := uleb128_length_le p.1 hk
      omega
    have hsum6 : (groups.map (fun _ => 6)).sum = 6 * groups.length := by
      induction groups with
      | nil => rfl
      | cons _ gs ih => simp [ih]; omega
    omega
  have hinstr_bound : (encInstrs fn.body).length ≤ instrsSizeBound fn.body :=
    encInstrs_length_le fn.body hbodyWF
  have hbody_len : body.length < 2^32 := by
    have hbl : body.length = locBytes.length + (encInstrs fn.body).length + 1 := by
      simp only [body, List.length_append, List.length_cons, List.length_nil]
    unfold funcBodyInnerSizeBound at hsize
    omega
  change decodeFuncBody (uleb128 body.length ++ body ++ rest) = .ok ((fn.locals, fn.body), rest)
  rw [List.append_assoc]
  have hdecLocs :
      decodeVec decodeLocalGroup (locBytes ++ (encInstrs fn.body ++ [0x0B])) =
      .ok (groups, encInstrs fn.body ++ [0x0B]) := by
    apply decodeVec_encVec encGrp decodeLocalGroup groups (encInstrs fn.body ++ [0x0B]) hgroups_len
    intro p hp r
    have hk : p.1 < 2^32 := Nat.lt_of_le_of_lt (groupLocals_mem_le fn.locals p hp) hlocs
    simp only [encGrp, List.append_assoc, List.singleton_append, decodeLocalGroup, bind, Except.bind,
      decodeUleb_uleb128 p.1 _ hk, decodeValType_encValType p.2 r]
  have hbody_eq : body = locBytes ++ (encInstrs fn.body ++ [0x0B]) := by
    simp [body, List.append_assoc]
  have hsum_lt : (groups.map Prod.fst).sum < 2^32 := by
    rw [groupLocals_sum_eq fn.locals]; exact hlocs
  simp only [decodeFuncBody, bind, Except.bind,
    decodeUleb_uleb128 body.length (body ++ rest) hbody_len,
    takeBytes_append body rest]
  simp only [hbody_eq, hdecLocs, hsum_lt, ↓reduceIte,
    decodeInstrs_encInstrs fn.body [0x0B] hbodyWF trivial,
    groups, expandLocals_groupLocals]

private theorem encFuncBody_length_le (fn : Func)
    (hlocs : fn.locals.length < 2^32)
    (hbodyWF : instrsWF fn.body = true)
    (hsize : funcBodyInnerSizeBound fn < 2^32) :
    (encFuncBody fn).length ≤ 5 + funcBodyInnerSizeBound fn := by
  let groups := groupLocals fn.locals
  let encGrp : Nat × ValType → Bytes := fun (k, t) => uleb128 k ++ [encValType t]
  let locBytes := encVec (groups.map encGrp)
  let body := locBytes ++ encInstrs fn.body ++ [0x0B]
  have hgl : groups.length ≤ fn.locals.length := groupLocals_length_le fn.locals
  have hgroups_len : groups.length < 2^32 := Nat.lt_of_le_of_lt hgl hlocs
  have hloc_bound : locBytes.length ≤ 5 + 6 * fn.locals.length := by
    have h1 : locBytes.length ≤ 5 + (groups.map (fun _ => 6)).sum := by
      apply encVec_length_le encGrp (fun _ => 6) groups hgroups_len
      intro p hp
      have hk : p.1 < 2^32 := Nat.lt_of_le_of_lt (groupLocals_mem_le fn.locals p hp) hlocs
      simp only [encGrp, List.length_append, List.length_cons, List.length_nil]
      have := uleb128_length_le p.1 hk
      omega
    have hsum6 : (groups.map (fun _ => 6)).sum = 6 * groups.length := by
      induction groups with
      | nil => rfl
      | cons _ gs ih => simp [ih]; omega
    omega
  have hinstr_bound : (encInstrs fn.body).length ≤ instrsSizeBound fn.body :=
    encInstrs_length_le fn.body hbodyWF
  have hbody_le : body.length ≤ funcBodyInnerSizeBound fn := by
    have hbl : body.length = locBytes.length + (encInstrs fn.body).length + 1 := by
      simp only [body, List.length_append, List.length_cons, List.length_nil]
    unfold funcBodyInnerSizeBound
    omega
  have hbody_lt : body.length < 2^32 := Nat.lt_of_le_of_lt hbody_le hsize
  have huleb := uleb128_length_le body.length hbody_lt
  change (uleb128 body.length ++ body).length ≤ 5 + funcBodyInnerSizeBound fn
  simp only [List.length_append]
  omega

private theorem decodeDataSeg_encDataSeg (seg : DataSeg) (rest : Bytes)
    (hoff : seg.offset < 2^31) (hlen : seg.bytes.length < 2^32) :
    decodeDataSeg (encDataSeg seg ++ rest) = .ok (seg, rest) := by
  have htoNat : (BitVec.ofNat 32 seg.offset).toNat = seg.offset := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have htoInt : (BitVec.ofNat 32 seg.offset).toInt = (seg.offset : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, htoNat]
    have hcond : 2 * seg.offset < 2 ^ 32 := by omega
    simp [hcond]
  have hnotneg : ¬ ((BitVec.ofNat 32 seg.offset).toInt < 0) := by
    rw [htoInt]; omega
  have hmap_len : (seg.bytes.map fun b => UInt8.ofNat b.toNat).length = seg.bytes.length := by
    simp
  have hmap_id : (seg.bytes.map fun b => UInt8.ofNat b.toNat).map UInt8.toBitVec = seg.bytes := by
    rw [List.map_map]
    have : (UInt8.toBitVec ∘ fun b : BitVec 8 => UInt8.ofNat b.toNat) = id := by
      funext b; exact uint8_toBitVec_ofNat_toNat b
    rw [this, List.map_id]
  simp only [encDataSeg, List.cons_append, List.nil_append, List.append_assoc,
    decodeDataSeg, bind, Except.bind, decodeSleb32_sleb32, hnotneg, ↓reduceIte,
    decodeUleb_uleb128 seg.bytes.length _ hlen]
  rw [← hmap_len]
  simp only [takeBytes_append _ rest, htoNat, hmap_id]

private theorem skipCustomSections_ne_zero (id : UInt8) (hid : id ≠ 0x00) (rest : Bytes) :
    skipCustomSections (id :: rest) = .ok (id :: rest) := by
  unfold skipCustomSections
  simp only [List.length_cons]
  unfold skipCustomSectionsGo
  split
  · contradiction
  · rename_i _ _ _ heq
    cases heq
    exact (hid rfl).elim
  · rfl

private theorem decodeOptSection_encSection {α : Type}
    (id : UInt8) (hid : id ≠ 0x00) (default val : α) (parse : Bytes → Except String α)
    (payload rest : Bytes) (hlen : payload.length < 2^32)
    (hparse : parse payload = .ok val) :
    decodeOptSection id default parse (encSection id payload ++ rest) = .ok (val, rest) := by
  simp only [encSection, List.cons_append, List.nil_append, List.append_assoc,
    decodeOptSection, bind, Except.bind,
    skipCustomSections_ne_zero id hid, beq_self_eq_true, ↓reduceIte,
    decodeUleb_uleb128 payload.length (payload ++ rest) hlen,
    takeBytes_append payload rest, hparse]

private theorem assembleFuncs_range_from (types : List FuncType) :
    ∀ (k : Nat) (fs : List Func),
      (∀ (i : Nat) (hi : i < fs.length),
        types[k + i]? = some { params := fs[i].params, results := fs[i].results }) →
      assembleFuncs types (List.range' k fs.length)
        (fs.map fun fn => (fn.locals, fn.body)) = .ok (fs.map Func.stripName)
  | _, [], _ => rfl
  | k, fn :: fs, htypes => by
    simp only [List.length_cons, List.range'_succ, List.map_cons, assembleFuncs]
    have h0 := htypes 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rw [h0]
    have ih := assembleFuncs_range_from types (k + 1) fs (fun i hi => by
      have h' := htypes (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h'
      rwa [show k + (i + 1) = (k + 1) + i by omega] at h')
    simp [bind, Except.bind, ih, Func.stripName]

private theorem assembleFuncs_range (funcs : List Func) :
    assembleFuncs
      (funcs.map fun fn => ({ params := fn.params, results := fn.results } : FuncType))
      (List.range funcs.length)
      (funcs.map fun fn => (fn.locals, fn.body)) = .ok (funcs.map Func.stripName) := by
  rw [List.range_eq_range']
  apply assembleFuncs_range_from
  intro i hi
  simp [hi]

/-! ## Decidable Module Well-Formedness & Main Round-Trip Theorem -/

def funcWF (fn : Func) : Bool :=
  decide (fn.params.length < 2^32) &&
  decide (fn.results.length < 2^32) &&
  decide (fn.locals.length < 2^32) &&
  instrsWF fn.body &&
  decide (funcBodyInnerSizeBound fn < 2^32)

def exportWF (e : Export) : Bool :=
  decide (e.name.utf8ByteSize < 2^32) &&
  decide (e.funcIdx < 2^32)

def dataSegWF (seg : DataSeg) : Bool :=
  decide (seg.offset < 2^31) &&
  decide (seg.bytes.length < 2^32)

def typeSecSizeBound (m : Module) : Nat :=
  5 + (m.funcs.map fun fn => 1 + 5 + fn.params.length + 5 + fn.results.length).sum

def funcSecSizeBound (m : Module) : Nat :=
  5 + 5 * m.funcs.length

def expSecSizeBound (m : Module) : Nat :=
  5 + 13 + (m.exports.map fun e => 5 + e.name.utf8ByteSize + 1 + 5).sum

def codeSecSizeBound (m : Module) : Nat :=
  5 + (m.funcs.map fun fn => 5 + funcBodyInnerSizeBound fn).sum

def dataSecSizeBound (m : Module) : Nat :=
  5 + (m.data.map fun seg => 2 + 5 + 1 + 5 + seg.bytes.length).sum

/-- Decidable well-formedness predicate for binary round-tripping a `Wasm.Module`.
Checks all ULEB32/SLEB32 bounds and AST-derived section size bounds without building byte lists. -/
def moduleWF (m : Module) : Bool :=
  decide (m.minPages < 2^32) &&
  decide (m.funcs.length < 2^32) &&
  decide (m.exports.length + 1 < 2^32) &&
  decide (m.data.length < 2^32) &&
  m.funcs.all funcWF &&
  m.exports.all exportWF &&
  m.data.all dataSegWF &&
  decide (typeSecSizeBound m < 2^32) &&
  decide (funcSecSizeBound m < 2^32) &&
  decide (expSecSizeBound m < 2^32) &&
  decide (codeSecSizeBound m < 2^32) &&
  decide (dataSecSizeBound m < 2^32)

theorem decodeModule_encodeModule (m : Module) (hwf : moduleWF m = true) :
    decodeModule (encodeModule m) = .ok m.stripNames := by
  simp only [moduleWF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hminPages, hfuncsLen⟩, hexpsLen⟩, hdataLen⟩, hfuncsWF⟩,
    hexpsWF⟩, hdataWF⟩, htypeSecB⟩, hfuncSecB⟩, hexpSecB⟩, hcodeSecB⟩, hdataSecB⟩ := hwf

  let typePayload := encVec (m.funcs.map encFuncType)
  let funcPayload := encVec ((List.range m.funcs.length).map uleb128)
  let memPayload  := encVec [[0x00] ++ uleb128 m.minPages]
  let memExp : Bytes := encStr "memory" ++ [0x02, 0x00]
  let fnExps : List Bytes := m.exports.map fun e => encStr e.name ++ [0x00] ++ uleb128 e.funcIdx
  let expPayload  := encVec (memExp :: fnExps)
  let codePayload := encVec (m.funcs.map encFuncBody)
  let dataPayload := encVec (m.data.map encDataSeg)

  -- Section payload length bounds (< 2^32)
  have htypePayloadLen : typePayload.length < 2^32 := by
    have hle : typePayload.length ≤ typeSecSizeBound m := by
      apply encVec_length_le encFuncType
        (fun fn => 1 + 5 + fn.params.length + 5 + fn.results.length) m.funcs hfuncsLen
      intro fn hfn
      have hf := hfuncsWF fn hfn
      simp only [funcWF, Bool.and_eq_true, decide_eq_true_eq] at hf
      simp only [encFuncType, List.length_append, List.length_cons, List.length_nil, List.length_map]
      have hp := uleb128_length_le fn.params.length hf.1.1.1.1
      have hr := uleb128_length_le fn.results.length hf.1.1.1.2
      omega
    exact Nat.lt_of_le_of_lt hle htypeSecB

  have hfuncPayloadLen : funcPayload.length < 2^32 := by
    have hle : funcPayload.length ≤ funcSecSizeBound m := by
      have h1 : funcPayload.length ≤ 5 + ((List.range m.funcs.length).map (fun _ => 5)).sum := by
        apply encVec_length_le uleb128 (fun _ => 5) (List.range m.funcs.length)
          (by simp [hfuncsLen])
        intro i hi
        have hilt : i < m.funcs.length := List.mem_range.mp hi
        exact uleb128_length_le i (Nat.lt_trans hilt hfuncsLen)
      have hsum5 : ∀ n, ((List.range n).map (fun _ => 5)).sum = 5 * n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp; omega
      rw [hsum5] at h1
      exact h1
    exact Nat.lt_of_le_of_lt hle hfuncSecB

  have hmemPayloadLen : memPayload.length < 2^32 := by
    have hm := uleb128_length_le m.minPages hminPages
    simp only [memPayload, encVec, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, List.length_cons, List.length_nil]
    have h1 : (uleb128 (0 + 1)).length = 1 := by decide
    omega

  have hexpPayloadLen : expPayload.length < 2^32 := by
    have hle : expPayload.length ≤ expSecSizeBound m := by
      simp only [expPayload, encVec, List.length_cons, List.flatten_cons, List.length_append]
      have hulen : (uleb128 (fnExps.length + 1)).length ≤ 5 := by
        simpa [fnExps, List.length_map] using uleb128_length_le (m.exports.length + 1) hexpsLen
      have hmemExpLen : memExp.length ≤ 13 := by
        simp only [memExp, encStr, List.length_append, List.length_cons, List.length_nil,
          string_toUTF8_toList_length]
        have h6 : "memory".utf8ByteSize = 6 := by decide
        rw [h6]
        have hu6 : (uleb128 6).length = 1 := by decide
        omega
      have hfnExpsLen :
          fnExps.flatten.length ≤ (m.exports.map fun e => 5 + e.name.utf8ByteSize + 1 + 5).sum := by
        apply length_flatten_map_le
          (fun e : Export => encStr e.name ++ [0x00] ++ uleb128 e.funcIdx)
          (fun e : Export => 5 + e.name.utf8ByteSize + 1 + 5)
          m.exports
        intro e he
        have hew := hexpsWF e he
        simp only [exportWF, Bool.and_eq_true, decide_eq_true_eq] at hew
        simp only [encStr, List.length_append, List.length_cons, List.length_nil,
          string_toUTF8_toList_length]
        have hs := uleb128_length_le e.name.utf8ByteSize hew.1
        have hi := uleb128_length_le e.funcIdx hew.2
        omega
      unfold expSecSizeBound
      omega
    exact Nat.lt_of_le_of_lt hle hexpSecB

  have hcodePayloadLen : codePayload.length < 2^32 := by
    have hle : codePayload.length ≤ codeSecSizeBound m := by
      apply encVec_length_le encFuncBody (fun fn => 5 + funcBodyInnerSizeBound fn) m.funcs hfuncsLen
      intro fn hfn
      have hf := hfuncsWF fn hfn
      simp only [funcWF, Bool.and_eq_true, decide_eq_true_eq] at hf
      exact encFuncBody_length_le fn hf.1.1.2 hf.1.2 hf.2
    exact Nat.lt_of_le_of_lt hle hcodeSecB

  have hdataPayloadLen : dataPayload.length < 2^32 := by
    have hle : dataPayload.length ≤ dataSecSizeBound m := by
      apply encVec_length_le encDataSeg (fun seg => 2 + 5 + 1 + 5 + seg.bytes.length) m.data hdataLen
      intro seg hseg
      have hs := hdataWF seg hseg
      simp only [dataSegWF, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [encDataSeg, List.length_append, List.length_cons, List.length_nil, List.length_map]
      have h1 := sleb32_length_le (BitVec.ofNat 32 seg.offset)
      have h2 := uleb128_length_le seg.bytes.length hs.2
      omega
    exact Nat.lt_of_le_of_lt hle hdataSecB

  -- Per-section decoding results
  have hdecTypes :
      decodeTypeSection typePayload =
        .ok (m.funcs.map fun fn => ({ params := fn.params, results := fn.results } : FuncType)) := by
    unfold decodeTypeSection
    simp only [typePayload, bind, Except.bind]
    have hv' : decodeVec decodeFuncType (encVec (m.funcs.map encFuncType)) =
        .ok (m.funcs.map fun fn => ({ params := fn.params, results := fn.results } : FuncType), []) := by
      rw [← List.append_nil (encVec (m.funcs.map encFuncType))]
      simp only [decodeVec, encVec, List.length_map, List.append_assoc, bind, Except.bind,
        decodeUleb_uleb128 m.funcs.length _ hfuncsLen]
      suffices ∀ (fs : List Func) (rest : Bytes),
          (∀ fn ∈ fs, fn.params.length < 2^32 ∧ fn.results.length < 2^32) →
          decodeRepeat decodeFuncType fs.length ((fs.map encFuncType).flatten ++ rest) =
            .ok (fs.map fun fn => ({ params := fn.params, results := fn.results } : FuncType), rest) by
        exact this m.funcs [] (fun fn hfn => by
          have hf := hfuncsWF fn hfn
          simp only [funcWF, Bool.and_eq_true, decide_eq_true_eq] at hf
          exact ⟨hf.1.1.1.1, hf.1.1.1.2⟩)
      intro fs
      induction fs with
      | nil => intro rest _; rfl
      | cons fn fs ih =>
        intro rest hfs
        have h0 := hfs fn (by simp)
        simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc,
          decodeRepeat, bind, Except.bind,
          decodeFuncType_encFuncType fn _ h0.1 h0.2,
          ih rest (fun g hg => hfs g (by simp [hg]))]
    rw [hv']; rfl

  have hdecFuncs : decodeFuncSection funcPayload = .ok (List.range m.funcs.length) := by
    unfold decodeFuncSection
    have hvec := decodeVec_encVec uleb128 decodeUleb (List.range m.funcs.length) []
      (by simp [hfuncsLen])
      (fun i hi r => decodeUleb_uleb128 i r (Nat.lt_trans (List.mem_range.mp hi) hfuncsLen))
    simp only [funcPayload, bind, Except.bind, List.append_nil] at hvec ⊢
    rw [hvec]; rfl

  have hdecMem : decodeMemSection memPayload = .ok m.minPages := by
    unfold decodeMemSection
    simp only [memPayload, encVec, List.length_cons, List.length_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
      decodeVec, bind, Except.bind]
    have h1 : decodeUleb (uleb128 1 ++ (0x00 :: uleb128 m.minPages)) =
        .ok (1, 0x00 :: uleb128 m.minPages) :=
      decodeUleb_uleb128 1 _ (by decide)
    have hmp : decodeUleb (uleb128 m.minPages) = .ok (m.minPages, []) := by
      simpa using decodeUleb_uleb128 m.minPages [] hminPages
    simp only [h1, decodeRepeat, decodeLimits, bind, Except.bind, hmp, finishExact]

  have hdecExports :
      decodeExportSection expPayload =
        .ok ({ name := "memory", desc := .mem 0 } ::
          m.exports.map fun e => { name := e.name, desc := .func e.funcIdx }) := by
    unfold decodeExportSection
    simp only [expPayload, encVec, List.length_cons, List.flatten_cons,
      decodeVec, bind, Except.bind]
    have hlenFnExps : fnExps.length = m.exports.length := List.length_map _
    rw [hlenFnExps]
    rw [← List.append_nil (uleb128 (m.exports.length + 1) ++ (memExp ++ fnExps.flatten))]
    simp only [List.append_assoc, decodeUleb_uleb128 (m.exports.length + 1) _ hexpsLen,
      decodeRepeat, bind, Except.bind]
    have hmemDec :
        decodeExport (memExp ++ (fnExps.flatten ++ [])) =
          .ok ({ name := "memory", desc := .mem 0 }, fnExps.flatten ++ []) := by
      simp only [memExp, List.append_assoc, decodeExport, bind, Except.bind,
        decodeStr_encStr "memory" _ (by decide)]
      rfl
    have hfnDec :
        ∀ (es : List Export) (rest : Bytes),
          (∀ e ∈ es, exportWF e = true) →
          decodeRepeat decodeExport es.length
            ((es.map fun e => encStr e.name ++ [0x00] ++ uleb128 e.funcIdx).flatten ++ rest) =
          .ok (es.map (fun e => { name := e.name, desc := .func e.funcIdx }), rest) := by
      intro es
      induction es with
      | nil => intro rest _; rfl
      | cons e es ih =>
        intro rest hes
        have he := hes e (by simp)
        simp only [exportWF, Bool.and_eq_true, decide_eq_true_eq] at he
        simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc,
          List.cons_append, List.nil_append, decodeRepeat, decodeExport, bind, Except.bind,
          decodeStr_encStr e.name _ he.1,
          decodeUleb_uleb128 e.funcIdx _ he.2]
        have hih := ih rest (fun e' he' => hes e' (by simp [he']))
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hih
        rw [hih]
    simp only [hmemDec, fnExps, hfnDec m.exports [] hexpsWF, finishExact]

  have hextractExps :
      extractFuncExports ({ name := "memory", desc := .mem 0 } ::
        m.exports.map fun e => { name := e.name, desc := .func e.funcIdx }) = .ok m.exports := by
    simp only [extractFuncExports, bind, Except.bind]
    have hgo : ∀ es : List Export,
        extractFuncExports (es.map fun e => { name := e.name, desc := .func e.funcIdx }) = .ok es := by
      intro es
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp [extractFuncExports, bind, Except.bind, ih]
    rw [hgo]

  have hdecCodes :
      decodeCodeSection codePayload = .ok (m.funcs.map fun fn => (fn.locals, fn.body)) := by
    unfold decodeCodeSection
    simp only [codePayload, decodeVec, encVec, List.length_map, bind, Except.bind]
    rw [← List.append_nil (uleb128 m.funcs.length ++ (m.funcs.map encFuncBody).flatten)]
    simp only [List.append_assoc, decodeUleb_uleb128 m.funcs.length _ hfuncsLen]
    have hgo : ∀ (fs : List Func) (rest : Bytes),
        (∀ fn ∈ fs, funcWF fn = true) →
        decodeRepeat decodeFuncBody fs.length ((fs.map encFuncBody).flatten ++ rest) =
          .ok (fs.map (fun fn => (fn.locals, fn.body)), rest) := by
      intro fs
      induction fs with
      | nil => intro rest _; rfl
      | cons fn fs ih =>
        intro rest hfs
        have hf := hfs fn (by simp)
        simp only [funcWF, Bool.and_eq_true, decide_eq_true_eq] at hf
        simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc,
          decodeRepeat, bind, Except.bind,
          decodeFuncBody_encFuncBody fn _ hf.1.1.2 hf.1.2 hf.2,
          ih rest (fun g hg => hfs g (by simp [hg]))]
    simp only [hgo m.funcs [] hfuncsWF, finishExact]

  have hdecData : decodeDataSection dataPayload = .ok m.data := by
    unfold decodeDataSection
    have hvec := decodeVec_encVec encDataSeg decodeDataSeg m.data [] hdataLen (fun seg hseg r => by
      have hs := hdataWF seg hseg
      simp only [dataSegWF, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact decodeDataSeg_encDataSeg seg r hs.1 hs.2)
    simp only [dataPayload, bind, Except.bind, List.append_nil] at hvec ⊢
    rw [hvec]; rfl

  -- Assemble full module decoding
  unfold encodeModule decodeModule
  change
    (do
      let (hdr, bs0) ← takeBytes 8
        (wasmHeader ++ encSection 1 typePayload ++ encSection 3 funcPayload ++
         encSection 5 memPayload ++ encSection 7 expPayload ++
         encSection 10 codePayload ++ encSection 11 dataPayload)
      if hdr != wasmHeader then .error "invalid Wasm magic/version header"
      else do
        let (types, bs1) ← decodeOptSection 1 [] decodeTypeSection bs0
        let (funcTypeIdxs, bs2) ← decodeOptSection 3 [] decodeFuncSection bs1
        let (minPages, bs3) ← decodeOptSection 5 0 decodeMemSection bs2
        let (rawExports, bs4) ← decodeOptSection 7 [] decodeExportSection bs3
        let exports ← extractFuncExports rawExports
        let (bodies, bs5) ← decodeOptSection 10 [] decodeCodeSection bs4
        let (data, bs6) ← decodeOptSection 11 [] decodeDataSection bs5
        let bsEnd ← skipCustomSections bs6
        if !bsEnd.isEmpty then .error "trailing bytes after final section"
        else do
          let funcs ← assembleFuncs types funcTypeIdxs bodies
          .ok ({ minPages, funcs, exports, data } : Module)) = .ok m.stripNames
  simp only [List.append_assoc, bind, Except.bind]
  have hhdr : takeBytes 8 (wasmHeader ++
      (encSection 1 typePayload ++ (encSection 3 funcPayload ++
       (encSection 5 memPayload ++ (encSection 7 expPayload ++
        (encSection 10 codePayload ++ encSection 11 dataPayload)))))) =
      .ok (wasmHeader,
        encSection 1 typePayload ++ (encSection 3 funcPayload ++
        (encSection 5 memPayload ++ (encSection 7 expPayload ++
         (encSection 10 codePayload ++ encSection 11 dataPayload))))) :=
    takeBytes_append wasmHeader _
  have hsec11 : decodeOptSection 11 [] decodeDataSection (encSection 11 dataPayload) = .ok (m.data, []) := by
    simpa using decodeOptSection_encSection 11 (by decide) [] _ decodeDataSection dataPayload []
      hdataPayloadLen hdecData
  simp only [hhdr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    decodeOptSection_encSection 1 (by decide) [] _ decodeTypeSection typePayload _ htypePayloadLen hdecTypes,
    decodeOptSection_encSection 3 (by decide) [] _ decodeFuncSection funcPayload _ hfuncPayloadLen hdecFuncs,
    decodeOptSection_encSection 5 (by decide) 0 _ decodeMemSection memPayload _ hmemPayloadLen hdecMem,
    decodeOptSection_encSection 7 (by decide) [] _ decodeExportSection expPayload _ hexpPayloadLen hdecExports,
    hextractExps,
    decodeOptSection_encSection 10 (by decide) [] _ decodeCodeSection codePayload _ hcodePayloadLen hdecCodes,
    hsec11,
    skipCustomSections,
    assembleFuncs_range m.funcs]
  rfl

/-! ## Semantic Invariance Under `Module.stripNames` -/

theorem initMem_stripNames (m : Module) (pages : Nat) :
    initMem m.stripNames pages = initMem m pages := rfl

theorem lookupExport_stripNames (m : Module) (name : String) :
    lookupExport m.stripNames name = lookupExport m name := rfl

private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β} :
    (x >>= f) = .ok r ↔ ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

private theorem eval_stripNames_mutual (m : Module) :
    ∀ (fuel : Nat),
      (∀ i st r, evalInstr m.stripNames fuel i st = .ok r ↔ evalInstr m fuel i st = .ok r) ∧
      (∀ body st r, evalLoop m.stripNames fuel body st = .ok r ↔ evalLoop m fuel body st = .ok r) ∧
      (∀ is st r, evalInstrs m.stripNames fuel is st = .ok r ↔ evalInstrs m fuel is st = .ok r)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩ <;> intro _ _ _ <;> simp [evalInstr, evalLoop, evalInstrs]
  | fuel + 1 => by
    obtain ⟨ihInstr, ihLoop, ihInstrs⟩ := eval_stripNames_mutual m fuel
    refine ⟨?_, ?_, ?_⟩
    · intro i st r
      cases i with
      | block body =>
        simp only [evalInstr, except_bind_eq_ok]
        constructor <;> rintro ⟨⟨out, st', tr⟩, hev, hrest⟩
        · exact ⟨⟨out, st', tr⟩, (ihInstrs body st _).mp hev, hrest⟩
        · exact ⟨⟨out, st', tr⟩, (ihInstrs body st _).mpr hev, hrest⟩
      | loop body =>
        simpa [evalInstr] using ihLoop body st r
      | ifElse tb eb =>
        simp only [evalInstr, except_bind_eq_ok]
        constructor <;> rintro ⟨⟨c, rest⟩, hpop, ⟨⟨out, st', tr⟩, hev, hrest⟩⟩
        · exact ⟨⟨c, rest⟩, hpop, ⟨⟨out, st', tr⟩, (ihInstrs _ _ _).mp hev, hrest⟩⟩
        · exact ⟨⟨c, rest⟩, hpop, ⟨⟨out, st', tr⟩, (ihInstrs _ _ _).mpr hev, hrest⟩⟩
      | call fIdx =>
        simp only [evalInstr, Module.stripNames, List.getElem?_map]
        cases hget : m.funcs[fIdx]? with
        | none => simp
        | some fn =>
          simp only [Option.map_some, Func.stripName, except_bind_eq_ok]
          constructor
          · rintro ⟨⟨args, rest⟩, hpop, hcheck⟩
            refine ⟨⟨args, rest⟩, hpop, ?_⟩
            by_cases ha : checkArgTypes args fn.params
            · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, except_bind_eq_ok] at hcheck ⊢
              rcases hcheck with ⟨⟨out, calleeSt, tr⟩, hev, hout⟩
              exact ⟨⟨out, calleeSt, tr⟩, (ihInstrs fn.body _ _).mp hev, by
                cases out with
                | branch _ => simp at hout
                | normal =>
                  simp only [except_bind_eq_ok] at hout ⊢
                  rcases hout with ⟨⟨resVals, rem⟩, hpopR, hres⟩
                  refine ⟨⟨resVals, rem⟩, hpopR, ?_⟩
                  by_cases hr : checkArgTypes resVals fn.results <;> simp_all
                | returning =>
                  simp only [except_bind_eq_ok] at hout ⊢
                  rcases hout with ⟨⟨resVals, rem⟩, hpopR, hres⟩
                  refine ⟨⟨resVals, rem⟩, hpopR, ?_⟩
                  by_cases hr : checkArgTypes resVals fn.results <;> simp_all⟩
            · simp [ha] at hcheck
          · rintro ⟨⟨args, rest⟩, hpop, hcheck⟩
            refine ⟨⟨args, rest⟩, hpop, ?_⟩
            by_cases ha : checkArgTypes args fn.params
            · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, except_bind_eq_ok] at hcheck ⊢
              rcases hcheck with ⟨⟨out, calleeSt, tr⟩, hev, hout⟩
              exact ⟨⟨out, calleeSt, tr⟩, (ihInstrs fn.body _ _).mpr hev, by
                cases out with
                | branch _ => simp at hout
                | normal =>
                  simp only [except_bind_eq_ok] at hout ⊢
                  rcases hout with ⟨⟨resVals, rem⟩, hpopR, hres⟩
                  refine ⟨⟨resVals, rem⟩, hpopR, ?_⟩
                  by_cases hr : checkArgTypes resVals fn.results <;> simp_all
                | returning =>
                  simp only [except_bind_eq_ok] at hout ⊢
                  rcases hout with ⟨⟨resVals, rem⟩, hpopR, hres⟩
                  refine ⟨⟨resVals, rem⟩, hpopR, ?_⟩
                  by_cases hr : checkArgTypes resVals fn.results <;> simp_all⟩
            · simp [ha] at hcheck
      | _ => rfl
    · intro body st r
      simp only [evalLoop, except_bind_eq_ok]
      constructor <;> rintro ⟨⟨out, st1, tr1⟩, hev1, hrest⟩
      · refine ⟨⟨out, st1, tr1⟩, (ihInstrs body st _).mp hev1, ?_⟩
        cases out with
        | branch d =>
          cases d with
          | zero =>
            simp only [except_bind_eq_ok] at hrest ⊢
            rcases hrest with ⟨⟨out2, st2, tr2⟩, hev2, hok⟩
            exact ⟨⟨out2, st2, tr2⟩, (ihLoop body st1 _).mp hev2, hok⟩
          | succ d' => exact hrest
        | normal => exact hrest
        | returning => exact hrest
      · refine ⟨⟨out, st1, tr1⟩, (ihInstrs body st _).mpr hev1, ?_⟩
        cases out with
        | branch d =>
          cases d with
          | zero =>
            simp only [except_bind_eq_ok] at hrest ⊢
            rcases hrest with ⟨⟨out2, st2, tr2⟩, hev2, hok⟩
            exact ⟨⟨out2, st2, tr2⟩, (ihLoop body st1 _).mpr hev2, hok⟩
          | succ d' => exact hrest
        | normal => exact hrest
        | returning => exact hrest
    · intro is st r
      cases is with
      | nil => simp [evalInstrs]
      | cons i is' =>
        simp only [evalInstrs, except_bind_eq_ok]
        constructor <;> rintro ⟨⟨out, st1, tr1⟩, hev1, hrest⟩
        · refine ⟨⟨out, st1, tr1⟩, (ihInstr i st _).mp hev1, ?_⟩
          cases out with
          | normal =>
            simp only [except_bind_eq_ok] at hrest ⊢
            rcases hrest with ⟨⟨out2, st2, tr2⟩, hev2, hok⟩
            exact ⟨⟨out2, st2, tr2⟩, (ihInstrs is' st1 _).mp hev2, hok⟩
          | branch _ => exact hrest
          | returning => exact hrest
        · refine ⟨⟨out, st1, tr1⟩, (ihInstr i st _).mpr hev1, ?_⟩
          cases out with
          | normal =>
            simp only [except_bind_eq_ok] at hrest ⊢
            rcases hrest with ⟨⟨out2, st2, tr2⟩, hev2, hok⟩
            exact ⟨⟨out2, st2, tr2⟩, (ihInstrs is' st1 _).mpr hev2, hok⟩
          | branch _ => exact hrest
          | returning => exact hrest

theorem evalInstr_stripNames_iff (m : Module) (fuel : Nat) (i : Instr) (st : State)
    (r : Outcome × State × List WasmLeak) :
    evalInstr m.stripNames fuel i st = .ok r ↔ evalInstr m fuel i st = .ok r :=
  (eval_stripNames_mutual m fuel).1 i st r

theorem evalLoop_stripNames_iff (m : Module) (fuel : Nat) (body : List Instr) (st : State)
    (r : Outcome × State × List WasmLeak) :
    evalLoop m.stripNames fuel body st = .ok r ↔ evalLoop m fuel body st = .ok r :=
  (eval_stripNames_mutual m fuel).2.1 body st r

theorem evalInstrs_stripNames_iff (m : Module) (fuel : Nat) (is : List Instr) (st : State)
    (r : Outcome × State × List WasmLeak) :
    evalInstrs m.stripNames fuel is st = .ok r ↔ evalInstrs m fuel is st = .ok r :=
  (eval_stripNames_mutual m fuel).2.2 is st r

theorem evalInstrs_stripNames (m : Module) (fuel : Nat) (is : List Instr) (st : State)
    (r : Outcome × State × List WasmLeak)
    (h : evalInstrs m fuel is st = .ok r) :
    evalInstrs m.stripNames fuel is st = .ok r :=
  (evalInstrs_stripNames_iff m fuel is st r).mpr h

theorem evalExport_stripNames_iff (m : Module) (fuel : Nat) (name : String)
    (args : List Val) (mem : Mem) (r : List Val × Mem × List WasmLeak) :
    evalExport m.stripNames fuel name args mem = .ok r ↔
      evalExport m fuel name args mem = .ok r := by
  unfold evalExport
  rw [lookupExport_stripNames]
  cases lookupExport m name with
  | none => simp
  | some fIdx =>
    dsimp only
    have hget : m.stripNames.funcs[fIdx]? = m.funcs[fIdx]?.map Func.stripName := by
      simp [Module.stripNames, List.getElem?_map]
    rw [hget]
    cases m.funcs[fIdx]? with
    | none => simp
    | some fn =>
      simp only [Option.map_some, Func.stripName]
      by_cases ha : checkArgTypes args fn.params
      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, except_bind_eq_ok]
        constructor <;> rintro ⟨⟨out, st, tr⟩, hev, hrest⟩
        · exact ⟨⟨out, st, tr⟩, (evalInstrs_stripNames_iff m fuel fn.body _ _).mp hev, hrest⟩
        · exact ⟨⟨out, st, tr⟩, (evalInstrs_stripNames_iff m fuel fn.body _ _).mpr hev, hrest⟩
      · simp [ha]

theorem evalExport_stripNames (m : Module) (fuel : Nat) (name : String)
    (args : List Val) (mem : Mem) (r : List Val × Mem × List WasmLeak)
    (h : evalExport m fuel name args mem = .ok r) :
    evalExport m.stripNames fuel name args mem = .ok r :=
  (evalExport_stripNames_iff m fuel name args mem r).mpr h

theorem RunsExport_stripNames (m : Module) (name : String) (args : List Val) (mem : Mem)
    (res : List Val) (mem' : Mem) (trace : List WasmLeak) :
    RunsExport m.stripNames name args mem res mem' trace ↔
      RunsExport m name args mem res mem' trace := by
  simp only [RunsExport, evalExport_stripNames_iff]

/-! ## Concrete Instantiation: `Wasm.PrimitivesModule.primitivesModule` -/

theorem primitivesModule_wf : moduleWF Wasm.PrimitivesModule.primitivesModule = true := by
  decide +kernel

theorem primitivesModule_codec_roundtrip :
    Wasm.Decode.decodeModule (Wasm.Encode.encodeModule Wasm.PrimitivesModule.primitivesModule) =
      .ok Wasm.PrimitivesModule.primitivesModule.stripNames :=
  decodeModule_encodeModule Wasm.PrimitivesModule.primitivesModule primitivesModule_wf

end Wasm.CodecProof
