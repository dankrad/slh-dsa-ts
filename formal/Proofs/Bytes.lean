import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Core
import Proofs.Params

namespace Proofs.Bytes

open CoreTS
open Generated.Core
open Proofs.Params

@[simp] theorem toByte_length (x n : Nat) : (Spec.toByte x n).length = n := by
  simp [Spec.toByte]

theorem nat_and_two_pow_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  exact Nat.and_two_pow_sub_one_eq_mod x k

theorem shift_or_byte (acc byte : Nat) (bound : byte < 256) :
    (acc <<< 8) ||| byte = 256 * acc + byte := by
  have h : byte < 2 ^ 8 := bound
  rw [← Nat.shiftLeft_add_eq_or_of_lt h acc]
  simp [Nat.shiftLeft_eq, Nat.mul_comm]

theorem toByteBig_correct (value len : Nat) (hlen : len ≤ 1024) :
    toByteBig value len = .ok (Spec.toByte value len) := by
  simp only [toByteBig]
  have hmap : tsMapRange len (fun i => do
      let __t1 ← tsSub len 1
      let __t2 ← tsSub __t1 i
      let __t3 ← tsMul __t2 8
      let __r4 ← tsBigOfNum __t3
      let shift : Nat := __r4
      let __t5 ← tsBigShr value shift
      let __t6 ← tsBigBitAnd __t5 255
      let __r7 ← tsNumOfBig __t6
      pure __r7) =
      .ok ((List.range len).map (fun i => (value >>> (8 * (len - 1 - i))) % 256)) := by
    apply tsMapRange_eq_map _ _ len (by unfold MAX_SAFE_INT; omega)
    intro i hi
    have h1 : tsSub len 1 = .ok (len - 1) := tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega)
    have h2 : tsSub (len - 1) i = .ok (len - 1 - i) := tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega)
    have h3 : tsMul (len - 1 - i) 8 = .ok ((len - 1 - i) * 8) :=
      tsMul_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega)
    have h4 : tsBigOfNum ((len - 1 - i) * 8) = .ok ((len - 1 - i) * 8) :=
      tsBigOfNum_ok (by unfold MAX_SAFE_INT; omega)
    have hmod : (value >>> ((len - 1 - i) * 8)) &&& 255 = (value >>> (8 * (len - 1 - i))) % 256 := by
      rw [Nat.mul_comm]
      exact nat_and_two_pow_sub_one _ 8
    have hlt : (value >>> (8 * (len - 1 - i))) % 256 ≤ MAX_SAFE_INT := by
      have := Nat.mod_lt (value >>> (8 * (len - 1 - i))) (by decide : 0 < 256)
      unfold MAX_SAFE_INT; omega
    simp [h1, h2, h3, h4, tsBigShr, tsBigBitAnd, hmod, tsNumOfBig_ok hlt, bind_ok]
  rw [hmap, bind_ok]
  have hall : ((List.range len).map (fun i => (value >>> (8 * (len - 1 - i))) % 256)).all (· < 256) = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact decide_eq_true (Nat.mod_lt _ (by decide))
  simp only [tsBytesFromNums, hall, ite_true, Spec.toByte, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

theorem toByte_correct (value len : Nat) (hv : value ≤ MAX_SAFE_INT) (hlen : len ≤ 1024) :
    toByte value len = .ok (Spec.toByte value len) := by
  simp [toByte, tsBigOfNum_ok hv, toByteBig_correct value len hlen, bind_ok]

private theorem foldl_range_getElem {α β : Type} [Inhabited α] (l : List α) (f : β → α → β) (init : β) :
    (List.range l.length).foldl (fun acc i => f acc l[i]!) init = l.foldl f init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.length_cons, list_range_succ_front, List.foldl_cons, List.foldl_map]
    have h0 : (a :: t)[0]! = a := rfl
    rw [h0]
    have hf : (fun acc i => f acc (a :: t)[Nat.succ i]!) = (fun acc i => f acc t[i]!) := by
      funext acc i; rfl
    rw [hf, ih]

theorem toInt_correct (bytes : Bytes) (hlen : bytes.length ≤ MAX_SAFE_INT) :
    toInt bytes = .ok (Spec.toInt bytes) := by
  simp only [toInt, tsBytesLen_ok hlen, bind_ok]
  have hloop : tsForRange bytes.length 0 (fun value i => do
      let __t2 ← tsBigShl value 8
      let __el3 ← tsBytesGet bytes i
      let __r4 ← tsBigOfNum __el3
      let __t5 ← tsBigBitOr __t2 __r4
      let value := __t5
      pure value) =
      .ok ((List.range bytes.length).foldl (fun acc i => 256 * acc + bytes[i]!.toNat) 0) := by
    apply tsForRange_eq_foldl _ _ bytes.length 0 hlen
    intro i s hi _
    have hget : tsBytesGet bytes i = .ok bytes[i].toNat := tsBytesGet_ok hi
    have hlt : bytes[i].toNat ≤ MAX_SAFE_INT := by
      have := bytes[i].isLt; unfold MAX_SAFE_INT; omega
    have heq : bytes[i] = bytes[i]! := by simp [hi]
    simp only [tsBigShl, hget, tsBigOfNum_ok hlt, tsBigBitOr, bind_ok, pure, Except.pure]
    rw [shift_or_byte s bytes[i].toNat bytes[i].isLt, heq]
  rw [hloop]
  exact congrArg Except.ok (foldl_range_getElem bytes (fun t b => 256 * t + b.toNat) 0)

theorem block_correct (p : CoreTS.Parameters) (sp : Spec.Params) (hp : ParamsMatch p sp)
    (bytes : Bytes) (index : Nat)
    (hbound : (index + 1) * sp.n ≤ bytes.length)
    (hsafe : (index + 1) * sp.n ≤ MAX_SAFE_INT) :
    block p bytes index = .ok (Spec.block sp bytes index) := by
  have hn : p.n = sp.n := hp.n_eq
  have hn_pos : 1 ≤ sp.n := by have := valid_n_ge hp.valid; omega
  have hidx_le : index ≤ MAX_SAFE_INT := by
    have : index * 1 ≤ index * sp.n := Nat.mul_le_mul_left index hn_pos
    have : index * sp.n ≤ (index + 1) * sp.n := Nat.mul_le_mul_right sp.n (Nat.le_succ index)
    omega
  have hn_le : sp.n ≤ MAX_SAFE_INT := by have := valid_n_le hp.valid; unfold MAX_SAFE_INT; omega
  have hstart_le : index * sp.n ≤ MAX_SAFE_INT := by
    have : index * sp.n ≤ (index + 1) * sp.n := Nat.mul_le_mul_right sp.n (Nat.le_succ index)
    omega
  have hend_eq : index * sp.n + sp.n = (index + 1) * sp.n := by
    rw [Nat.add_mul, Nat.one_mul]
  simp only [block, hn]
  rw [tsMul_ok hidx_le hn_le hstart_le, bind_ok]
  rw [tsAdd_ok hstart_le hn_le (by omega), bind_ok]
  rw [tsBytesSlice_ok (by omega) (by omega) (by omega)]
  simp [Spec.block]

/-! ## base2b -/

private theorem base2bFill_mod (bytes : Bytes) (b inp bits total : Nat) :
    let r1 := Spec.base2bFill bytes b inp bits (total % 2 ^ bits)
    let r2 := Spec.base2bFill bytes b inp bits total
    r1.1 = r2.1 ∧ r1.2.1 = r2.2.1 ∧ r1.2.2 % 2 ^ r1.2.1 = r2.2.2 % 2 ^ r2.2.1 := by
  unfold Spec.base2bFill
  split
  · rename_i hlt
    have hstep : (((total % 2 ^ bits) <<< 8) + bytes[inp]!.toNat) % 2 ^ (bits + 8) =
        ((total <<< 8) + bytes[inp]!.toNat) % 2 ^ (bits + 8) := by
      simp only [Nat.shiftLeft_eq]
      rw [Nat.pow_add]
      have h1 : (total % 2 ^ bits) * 2 ^ 8 % (2 ^ bits * 2 ^ 8) = (total * 2 ^ 8) % (2 ^ bits * 2 ^ 8) := by
        rw [Nat.mul_mod_mul_right, Nat.mod_mod, ← Nat.mul_mod_mul_right]
      rw [Nat.add_mod, h1, ← Nat.add_mod]
    have ih1 := base2bFill_mod bytes b (inp + 1) (bits + 8) (((total % 2 ^ bits) <<< 8) + bytes[inp]!.toNat)
    have ih2 := base2bFill_mod bytes b (inp + 1) (bits + 8) ((total <<< 8) + bytes[inp]!.toNat)
    rw [hstep] at ih1
    exact ⟨ih1.1.symm.trans ih2.1, ih1.2.1.symm.trans ih2.2.1, ih1.2.2.symm.trans ih2.2.2⟩
  · simp
termination_by b - bits

private theorem base2bFill_eval (bytes : Bytes) (b inp bits total : Nat)
    (hb1 : 1 ≤ b) (hb14 : b ≤ 14) (hbits_le : bits < b + 8)
    (htot : total < 2 ^ bits)
    (hinp_le : 8 * inp + b ≤ 8 * bytes.length + bits) (hinp_safe : inp + (b - bits + 7) / 8 ≤ 1000) :
    tsWhileFill bytes b inp bits total = .ok (Spec.base2bFill bytes b inp bits total) ∧
    let res := Spec.base2bFill bytes b inp bits total
    b ≤ res.2.1 ∧ res.2.1 < b + 8 ∧ res.2.2 < 2 ^ res.2.1 ∧
    8 * res.1 + bits = 8 * inp + res.2.1 := by
  unfold tsWhileFill Spec.base2bFill
  by_cases hlt : bits < b
  · simp only [hlt, ite_true]
    have hpow13 : 2 ^ bits ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
    have htot_lt : total < 2 ^ 13 := by omega
    have hshl : tsShl32 total 8 = .ok (total <<< 8) :=
      tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega)
    have hinp_lt : inp < bytes.length := by omega
    have hget : tsBytesGet bytes inp = .ok bytes[inp].toNat := tsBytesGet_ok hinp_lt
    have hbyte_eq : bytes[inp] = bytes[inp]! := by simp [hinp_lt]
    have hbyte_lt : bytes[inp].toNat < 256 := bytes[inp].isLt
    have hshl_val : total <<< 8 = total * 256 := by rw [Nat.shiftLeft_eq]
    have hadd1 : tsAdd (total <<< 8) bytes[inp]!.toNat = .ok ((total <<< 8) + bytes[inp]!.toNat) :=
      tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by rw [← hbyte_eq]; unfold MAX_SAFE_INT; omega) (by rw [← hbyte_eq]; unfold MAX_SAFE_INT; omega)
    have hadd2 : tsAdd inp 1 = .ok (inp + 1) :=
      tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega)
    have hadd3 : tsAdd bits 8 = .ok (bits + 8) :=
      tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega)
    have htot' : (total <<< 8) + bytes[inp]!.toNat < 2 ^ (bits + 8) := by
      rw [Nat.pow_add, hshl_val, ← hbyte_eq]
      have : (total + 1) * 256 ≤ 2 ^ bits * 256 := Nat.mul_le_mul_right 256 (by omega)
      omega
    have ih := base2bFill_eval bytes b (inp + 1) (bits + 8) ((total <<< 8) + bytes[inp]!.toNat)
      hb1 hb14 (by omega) htot' (by omega) (by omega)
    simp only [hshl, hget, hbyte_eq, hadd1, hadd2]
    refine ⟨?_, ih.2.1, ih.2.2.1, ih.2.2.2.1, by have := ih.2.2.2.2; omega⟩
    split
    · rename_i he; rw [hadd3] at he; cases he
    · rename_i hok; rw [hadd3] at hok; cases hok; exact ih.1
  · simp only [hlt, ite_false]
    exact ⟨trivial, by omega, hbits_le, htot, trivial⟩
termination_by b - bits

private theorem div_mod_two_pow_eq (x y b s : Nat) (h : x % 2 ^ (s + b) = y % 2 ^ (s + b)) :
    (x >>> s) % 2 ^ b = (y >>> s) % 2 ^ b := by
  simp only [Nat.shiftRight_eq_div_pow]
  have h1 : (x / 2 ^ s) % 2 ^ b = (x % (2 ^ s * 2 ^ b)) / 2 ^ s := by
    rw [Nat.mod_mul_right_div_self]
  have h2 : (y / 2 ^ s) % 2 ^ b = (y % (2 ^ s * 2 ^ b)) / 2 ^ s := by
    rw [Nat.mod_mul_right_div_self]
  rw [h1, h2, ← Nat.pow_add, h]

private theorem base2bGo_loop (bytes : Bytes) (b : Nat) (hb1 : 1 ≤ b) (hb14 : b ≤ 14) :
    ∀ (out start inp bits total1 total2 : Nat) (acc : List Nat),
      bits < 8 → total1 < 2 ^ bits → total1 = total2 % 2 ^ bits →
      8 * inp + b * out ≤ 8 * bytes.length + bits → inp + 2 * out ≤ 900 →
      ∃ total' inp' bits',
        tsForRangeGo (fun (st : Nat × Nat × Nat × List Nat) (_ : Nat) => do
          let (total, inp, bits, digits) := st
          let (inp, bits, total) ← tsWhileFill bytes b inp bits total
          let __t3 ← tsSub bits b
          let bits := __t3
          let __t4 ← tsUshr32 total bits
          let __t5 ← tsBitAnd32 __t4 (1 <<< b - 1)
          let digits := digits ++ [__t5]
          let __t6 ← tsShl32 1 bits
          let __t7 ← tsSub __t6 1
          let __t8 ← tsBitAnd32 total __t7
          let total := __t8
          pure (total, inp, bits, digits)) start out (total1, inp, bits, acc) =
        .ok (total', inp', bits', acc ++ Spec.base2bGo bytes b out inp bits total2) := by
  intro out
  induction out with
  | zero =>
    intro start inp bits total1 total2 acc _ _ _ _ _
    exact ⟨total1, inp, bits, by simp [tsForRangeGo, Spec.base2bGo]⟩
  | succ out ih =>
    intro start inp bits total1 total2 acc hbits_lt htot1 hmod hlen hinp
    simp only [tsForRangeGo, Spec.base2bGo]
    have hlen1 : 8 * inp + b ≤ 8 * bytes.length + bits := by
      have : b * (out + 1) = b * out + b := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hfill := base2bFill_eval bytes b inp bits total1 hb1 hb14 (by omega) htot1 hlen1 (by omega)
    have hfill_mod := base2bFill_mod bytes b inp bits total2
    rw [← hmod] at hfill_mod
    generalize hr1def : Spec.base2bFill bytes b inp bits total1 = r1 at hfill hfill_mod
    generalize hr2def : Spec.base2bFill bytes b inp bits total2 = r2 at hfill_mod ⊢
    rcases r1 with ⟨inp1, bits1, tot1⟩
    rcases r2 with ⟨inp2, bits2, tot2⟩
    dsimp only at hfill hfill_mod
    rcases hfill_mod with ⟨hinp_eq, hbits_eq, htot_eq⟩
    have hr1_ok : tsWhileFill bytes b inp bits total1 = .ok (inp1, bits1, tot1) := hfill.1
    have hb_le : b ≤ bits1 := hfill.2.1
    have hr1_bits_lt : bits1 < b + 8 := hfill.2.2.1
    have hr1_tot_lt : tot1 < 2 ^ bits1 := hfill.2.2.2.1
    have hr1_inp_eq : 8 * inp1 + bits = 8 * inp + bits1 := hfill.2.2.2.2
    have hpow21 : 2 ^ bits1 ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) (by omega)
    have hsub1 : tsSub bits1 b = .ok (bits1 - b) :=
      tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) hb_le
    have hushr : tsUshr32 tot1 (bits1 - b) = .ok (tot1 >>> (bits1 - b)) :=
      tsUshr32_ok (by unfold U32_LIMIT; omega) (by omega)
    have hmask_val : 1 <<< b = 2 ^ b := by simp [Nat.shiftLeft_eq]
    have hpowb : 2 ^ b ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hb14
    have hushr_lt : tot1 >>> (bits1 - b) < U32_LIMIT := by
      rw [Nat.shiftRight_eq_div_pow]
      have := Nat.div_le_self tot1 (2 ^ (bits1 - b))
      unfold U32_LIMIT; omega
    have hand1 : tsBitAnd32 (tot1 >>> (bits1 - b)) (1 <<< b - 1) =
        .ok ((tot1 >>> (bits1 - b)) &&& (1 <<< b - 1)) :=
      tsBitAnd32_ok hushr_lt (by unfold U32_LIMIT; omega)
    have hshl2 : tsShl32 1 (bits1 - b) = .ok (1 <<< (bits1 - b)) :=
      tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by
        have : 2 ^ (bits1 - b) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        unfold I32_POS_LIMIT; omega)
    have hshl2_val : 1 <<< (bits1 - b) = 2 ^ (bits1 - b) := by simp [Nat.shiftLeft_eq]
    have hpowrem : 2 ^ (bits1 - b) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpowrem_pos : 1 ≤ 2 ^ (bits1 - b) := Nat.one_le_two_pow
    have hsub2 : tsSub (1 <<< (bits1 - b)) 1 = .ok (1 <<< (bits1 - b) - 1) :=
      tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega)
    have hand2 : tsBitAnd32 tot1 (1 <<< (bits1 - b) - 1) =
        .ok (tot1 &&& (1 <<< (bits1 - b) - 1)) :=
      tsBitAnd32_ok (by unfold U32_LIMIT; omega) (by unfold U32_LIMIT; omega)
    rw [hr1_ok, bind_ok, hsub1, bind_ok, hushr, bind_ok, hand1, bind_ok, hshl2, bind_ok, hsub2, bind_ok, hand2, bind_ok]
    dsimp only [pure, Except.pure]
    rw [bind_ok]
    have hdigit_eq : (tot1 >>> (bits1 - b)) &&& (1 <<< b - 1) = (tot2 >>> (bits2 - b)) % 2 ^ b := by
      rw [hmask_val, nat_and_two_pow_sub_one, ← hbits_eq]
      apply div_mod_two_pow_eq tot1 tot2 b (bits1 - b)
      have hexp : bits1 - b + b = bits1 := Nat.sub_add_cancel hb_le
      rw [hexp, htot_eq, hbits_eq]
    have hrem_eq : tot1 &&& (1 <<< (bits1 - b) - 1) = tot2 % 2 ^ (bits2 - b) := by
      rw [hshl2_val, nat_and_two_pow_sub_one, ← hbits_eq]
      have hdiv : 2 ^ (bits1 - b) ∣ 2 ^ bits1 := Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd tot1 hdiv, htot_eq, hbits_eq, Nat.mod_mod_of_dvd _ (by rw [← hbits_eq]; exact hdiv)]
    have htot1' : tot1 &&& (1 <<< (bits1 - b) - 1) < 2 ^ (bits1 - b) := by
      rw [hshl2_val, nat_and_two_pow_sub_one]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hrem_len : 8 * inp1 + b * out ≤ 8 * bytes.length + (bits1 - b) := by
      have : b * (out + 1) = b * out + b := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hr1_inp_le : inp1 + 2 * out ≤ 900 := by omega
    have ⟨t', i', b', hrest⟩ := ih (start + 1) inp1 (bits1 - b)
      (tot1 &&& (1 <<< (bits1 - b) - 1)) tot2 (acc ++ [(tot2 >>> (bits2 - b)) % 2 ^ b])
      (by omega) htot1' (by rw [hrem_eq, hbits_eq]) hrem_len hr1_inp_le
    rw [hdigit_eq, ← hinp_eq, ← hbits_eq]
    refine ⟨t', i', b', ?_⟩
    rw [← hbits_eq] at hrest
    dsimp only [pure, Except.pure] at hrest
    rw [hrest]
    simp [List.append_assoc]

theorem base2b_correct (bytes : Bytes) (b count : Nat)
    (hb1 : 1 ≤ b) (hb14 : b ≤ 14) (hcount : count ≤ 67)
    (hlen : b * count ≤ 8 * bytes.length) :
    base2b bytes b count = .ok (Spec.base2b bytes b count) := by
  simp only [base2b]
  have hpowb : 2 ^ b ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hb14
  have hshl : tsShl32 1 b = .ok (1 <<< b) :=
    tsShl32_ok (by unfold U32_LIMIT; omega) (by omega) (by unfold I32_POS_LIMIT; omega)
  have hshl_val : 1 <<< b = 2 ^ b := by simp [Nat.shiftLeft_eq]
  have hpow_pos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hsub : tsSub (1 <<< b) 1 = .ok (1 <<< b - 1) :=
    tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by omega)
  simp only [hshl, hsub, bind_ok, tsForRange, show count ≤ MAX_SAFE_INT by unfold MAX_SAFE_INT; omega, ite_true]
  have ⟨t', i', b', hgo⟩ := base2bGo_loop bytes b hb1 hb14 count 0 0 0 0 0 []
    (by omega) (by decide) (by decide) (by omega) (by omega)
  rw [hgo]
  rfl

@[simp] theorem base2bGo_length (bytes : Bytes) (b out inp bits total : Nat) :
    (Spec.base2bGo bytes b out inp bits total).length = out := by
  induction out generalizing inp bits total with
  | zero => rfl
  | succ out ih => simp [Spec.base2bGo, ih]

@[simp] theorem base2b_length (bytes : Bytes) (b count : Nat) :
    (Spec.base2b bytes b count).length = count := by
  simp [Spec.base2b]

theorem base2bGo_lt (bytes : Bytes) (b out inp bits total : Nat) (x : Nat)
    (hx : x ∈ Spec.base2bGo bytes b out inp bits total) : x < 2 ^ b := by
  induction out generalizing inp bits total with
  | zero => simp [Spec.base2bGo] at hx
  | succ out ih =>
    simp only [Spec.base2bGo, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact Nat.mod_lt _ (Nat.two_pow_pos b)
    · exact ih _ _ _ hrest

theorem base2b_lt (bytes : Bytes) (b count : Nat) (x : Nat)
    (hx : x ∈ Spec.base2b bytes b count) : x < 2 ^ b :=
  base2bGo_lt bytes b count 0 0 0 x hx

theorem digestTree_correct (p : CoreTS.Parameters) (sp : Spec.Params) (hp : ParamsMatch p sp)
    (digest : Bytes) (hlen : digest.length = sp.m) :
    digestTree p digest = .ok (Spec.digestTree sp digest) := by
  have hmd := hp.mdBytes_eq; have htr := hp.treeBytes_eq; have hh := hp.h_eq; have hhp := hp.hp_eq
  have hmd_le := valid_mdBytes_le hp.valid
  have htr_le := valid_treeBytes_le hp.valid
  have hm_eq := hp.valid.m_eq
  have hh_le := valid_h_le hp.valid
  have hdiv := valid_h_div_d hp.valid
  have hhp_le_h : sp.hp ≤ sp.h := by
    have := hp.valid.h_eq; have := hp.valid.d_ge
    have : 1 * sp.hp ≤ sp.d * sp.hp := Nat.mul_le_mul_right sp.hp (by omega)
    omega
  simp only [digestTree, hmd, htr, hh, hhp]
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsBytesSlice_ok (by omega) (by omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  have hsub_len : ((digest.drop sp.mdBytes).take (sp.mdBytes + sp.treeBytes - sp.mdBytes)).length ≤ MAX_SAFE_INT := by
    simp; unfold MAX_SAFE_INT; omega
  rw [toInt_correct _ hsub_len, bind_ok]
  rw [tsSub_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) hhp_le_h, bind_ok]
  rw [tsBigOfNum_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
  have hshl1 : 1 <<< (sp.h - sp.hp) = 2 ^ (sp.h - sp.hp) := by simp [Nat.shiftLeft_eq]
  have hpow_pos : 1 ≤ 2 ^ (sp.h - sp.hp) := Nat.one_le_two_pow
  simp only [tsBigShl, bind_ok, hshl1]
  rw [tsBigSub_ok hpow_pos, bind_ok]
  simp only [tsBigBitAnd, nat_and_two_pow_sub_one, Spec.digestTree, hdiv, Nat.add_sub_cancel_left]

theorem digestLeaf_correct (p : CoreTS.Parameters) (sp : Spec.Params) (hp : ParamsMatch p sp)
    (digest : Bytes) (hlen : digest.length = sp.m) :
    digestLeaf p digest = .ok (Spec.digestLeaf sp digest) := by
  have hmd := hp.mdBytes_eq; have htr := hp.treeBytes_eq; have hlf := hp.leafBytes_eq; have hhp := hp.hp_eq
  have hmd_le := valid_mdBytes_le hp.valid
  have htr_le := valid_treeBytes_le hp.valid
  have hlf_le := valid_leafBytes_le hp.valid
  have hm_eq := hp.valid.m_eq
  have hdiv := valid_h_div_d hp.valid
  have hhp_le := hp.valid.hp_le
  simp only [digestLeaf, hmd, htr, hlf, hhp]
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsAdd_ok (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [tsBytesSlice_ok (by omega) (by omega) (by unfold MAX_SAFE_INT; omega), bind_ok]
  have hsub_len : ((digest.drop (sp.mdBytes + sp.treeBytes)).take (sp.mdBytes + sp.treeBytes + sp.leafBytes - (sp.mdBytes + sp.treeBytes))).length ≤ MAX_SAFE_INT := by
    simp; unfold MAX_SAFE_INT; omega
  rw [toInt_correct _ hsub_len, bind_ok]
  rw [tsBigOfNum_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
  have hshl1 : 1 <<< sp.hp = 2 ^ sp.hp := by simp [Nat.shiftLeft_eq]
  have hpow_pos : 1 ≤ 2 ^ sp.hp := Nat.one_le_two_pow
  simp only [tsBigShl, bind_ok, hshl1]
  rw [tsBigSub_ok hpow_pos, bind_ok]
  simp only [tsBigBitAnd, bind_ok, nat_and_two_pow_sub_one]
  have hmod_le : Spec.toInt ((digest.drop (sp.mdBytes + sp.treeBytes)).take (sp.mdBytes + sp.treeBytes + sp.leafBytes - (sp.mdBytes + sp.treeBytes))) % 2 ^ sp.hp ≤ MAX_SAFE_INT := by
    have hlt := Nat.mod_lt (Spec.toInt ((digest.drop (sp.mdBytes + sp.treeBytes)).take (sp.mdBytes + sp.treeBytes + sp.leafBytes - (sp.mdBytes + sp.treeBytes)))) (Nat.two_pow_pos sp.hp)
    have hpow9 : 2 ^ sp.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp_le
    unfold MAX_SAFE_INT; omega
  rw [tsNumOfBig_ok hmod_le]
  simp [Spec.digestLeaf, hdiv, Nat.add_sub_cancel_left]

theorem withContext_correct (msg ctx : Bytes) (hctx : ctx.length ≤ 255) :
    withContext msg ctx = .ok (Spec.withContext msg ctx) := by
  simp only [withContext]
  rw [toByte_correct 0 1 (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
  rw [tsBytesLen_ok (by unfold MAX_SAFE_INT; omega), bind_ok]
  rw [toByte_correct ctx.length 1 (by unfold MAX_SAFE_INT; omega) (by omega), bind_ok]
  simp [tsBytesConcat, Spec.withContext, List.append_assoc]

end Proofs.Bytes
