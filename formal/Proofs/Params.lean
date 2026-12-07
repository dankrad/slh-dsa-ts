import Spec.SlhDsa
import CoreTS.Semantics
import Generated.Params

namespace Proofs.Params

open CoreTS

def familyToSpec : CoreTS.HashFamily → Spec.HashFamily
  | .sha2 => .sha2
  | .shake => .shake

structure ParamsMatch (p : CoreTS.Parameters) (sp : Spec.Params) : Prop where
  valid : sp.Valid
  family_eq : familyToSpec p.family = sp.family
  n_eq : p.n = sp.n
  h_eq : p.h = sp.h
  d_eq : p.d = sp.d
  hp_eq : p.hp = sp.hp
  a_eq : p.a = sp.a
  k_eq : p.k = sp.k
  lgw_eq : p.lgw = sp.lgw
  w_eq : p.w = sp.w
  m_eq : p.m = sp.m
  len1_eq : p.len1 = sp.len1
  len2_eq : p.len2 = sp.len2
  len_eq : p.len = sp.len
  mdBytes_eq : p.mdBytes = sp.mdBytes
  treeBytes_eq : p.treeBytes = sp.treeBytes
  leafBytes_eq : p.leafBytes = sp.leafBytes
  forsSigBytes_eq : p.forsSignatureBytes = sp.forsSigBytes
  xmssSigBytes_eq : p.xmssSignatureBytes = sp.xmssSigBytes
  sigBytes_eq : p.signatureBytes = sp.sigBytes
  pkBytes_eq : p.publicKeyBytes = 2 * sp.n
  skBytes_eq : p.secretKeyBytes = 4 * sp.n

theorem shake_128s_valid : Spec.shake_128s.Valid := by constructor <;> decide
theorem shake_128f_valid : Spec.shake_128f.Valid := by constructor <;> decide
theorem shake_192s_valid : Spec.shake_192s.Valid := by constructor <;> decide
theorem shake_192f_valid : Spec.shake_192f.Valid := by constructor <;> decide
theorem shake_256s_valid : Spec.shake_256s.Valid := by constructor <;> decide
theorem shake_256f_valid : Spec.shake_256f.Valid := by constructor <;> decide

theorem valid_n_le {sp : Spec.Params} (hv : sp.Valid) : sp.n ≤ 32 := by
  rcases hv.n_cases with h | h | h <;> omega

theorem valid_n_ge {sp : Spec.Params} (hv : sp.Valid) : 16 ≤ sp.n := by
  rcases hv.n_cases with h | h | h <;> omega

theorem valid_w_eq {sp : Spec.Params} (hv : sp.Valid) : sp.w = 16 := by
  simp [Spec.Params.w, hv.lgw_eq]

theorem valid_len1_eq {sp : Spec.Params} (hv : sp.Valid) : sp.len1 = 2 * sp.n := by
  simp [Spec.Params.len1, hv.lgw_eq]
  rcases hv.n_cases with h | h | h <;> omega

theorem valid_len2_eq {sp : Spec.Params} (hv : sp.Valid) : sp.len2 = 3 := by
  have h1 := valid_len1_eq hv
  have hw := valid_w_eq hv
  simp only [Spec.Params.len2, h1, hw, hv.lgw_eq]
  rcases hv.n_cases with h | h | h <;> simp [h] <;> decide

theorem valid_len_eq {sp : Spec.Params} (hv : sp.Valid) : sp.len = 2 * sp.n + 3 := by
  simp [Spec.Params.len, valid_len1_eq hv, valid_len2_eq hv]

theorem valid_len_le {sp : Spec.Params} (hv : sp.Valid) : sp.len ≤ 67 := by
  have := valid_len_eq hv; have := valid_n_le hv; omega

theorem valid_h_div_d {sp : Spec.Params} (hv : sp.Valid) : sp.h / sp.d = sp.hp := by
  rw [hv.h_eq, Nat.mul_div_cancel_left _ (by have := hv.d_ge; omega)]

theorem valid_h_le {sp : Spec.Params} (hv : sp.Valid) : sp.h ≤ 198 := by
  have := hv.h_eq; have := hv.d_le; have := hv.hp_le
  have : sp.d * sp.hp ≤ 22 * 9 := Nat.mul_le_mul ‹sp.d ≤ 22› ‹sp.hp ≤ 9›
  omega

theorem valid_mdBytes_le {sp : Spec.Params} (hv : sp.Valid) : sp.mdBytes ≤ 62 := by
  simp only [Spec.Params.mdBytes]
  have hka : sp.k * sp.a ≤ 35 * 14 := Nat.mul_le_mul hv.k_le hv.a_le
  omega

theorem valid_treeBytes_le {sp : Spec.Params} (hv : sp.Valid) : sp.treeBytes ≤ 8 := by
  simp only [Spec.Params.treeBytes, valid_h_div_d hv]
  have := hv.tree_le; omega

theorem valid_leafBytes_le {sp : Spec.Params} (hv : sp.Valid) : sp.leafBytes ≤ 2 := by
  simp only [Spec.Params.leafBytes, valid_h_div_d hv]
  have := hv.hp_le; omega

theorem valid_m_le {sp : Spec.Params} (hv : sp.Valid) : sp.m ≤ 72 := by
  have := hv.m_eq; have := valid_mdBytes_le hv; have := valid_treeBytes_le hv; have := valid_leafBytes_le hv; omega

theorem valid_xmssSigBytes_le {sp : Spec.Params} (hv : sp.Valid) : sp.xmssSigBytes ≤ 2432 := by
  simp only [Spec.Params.xmssSigBytes]
  have h1 := valid_len_le hv; have h2 := hv.hp_le; have h3 := valid_n_le hv
  exact Nat.mul_le_mul (by omega : sp.len + sp.hp ≤ 76) h3

theorem valid_forsSigBytes_le {sp : Spec.Params} (hv : sp.Valid) : sp.forsSigBytes ≤ 16800 := by
  simp only [Spec.Params.forsSigBytes]
  have hka : sp.k * (1 + sp.a) ≤ 35 * 15 := Nat.mul_le_mul hv.k_le (by have := hv.a_le; omega)
  exact Nat.mul_le_mul hka (valid_n_le hv)

theorem valid_sigBytes_le {sp : Spec.Params} (hv : sp.Valid) : sp.sigBytes ≤ 70400 := by
  simp only [Spec.Params.sigBytes]
  have hka : sp.k * (1 + sp.a) ≤ 35 * 15 := Nat.mul_le_mul hv.k_le (by have := hv.a_le; omega)
  have hdl : sp.d * sp.len ≤ 22 * 67 := Nat.mul_le_mul hv.d_le (valid_len_le hv)
  have hh := valid_h_le hv
  exact Nat.mul_le_mul (by omega : 1 + sp.k * (1 + sp.a) + sp.h + sp.d * sp.len ≤ 2200) (valid_n_le hv)

private theorem check_param (t : TSM CoreTS.Parameters) (p : CoreTS.Parameters) (sp : Spec.Params)
    (ht : t = .ok p) (hv : sp.Valid)
    (h1 : familyToSpec p.family = sp.family)
    (h2 : p.n = sp.n) (h3 : p.h = sp.h) (h4 : p.d = sp.d) (h5 : p.hp = sp.hp)
    (h6 : p.a = sp.a) (h7 : p.k = sp.k) (h8 : p.lgw = sp.lgw) (h9 : p.w = sp.w)
    (h10 : p.m = sp.m) (h11 : p.len1 = sp.len1) (h12 : p.len2 = sp.len2) (h13 : p.len = sp.len)
    (h14 : p.mdBytes = sp.mdBytes) (h15 : p.treeBytes = sp.treeBytes) (h16 : p.leafBytes = sp.leafBytes)
    (h17 : p.forsSignatureBytes = sp.forsSigBytes) (h18 : p.xmssSignatureBytes = sp.xmssSigBytes)
    (h19 : p.signatureBytes = sp.sigBytes) (h20 : p.publicKeyBytes = 2 * sp.n)
    (h21 : p.secretKeyBytes = 4 * sp.n) :
    ∃ q, t = .ok q ∧ ParamsMatch q sp :=
  ⟨p, ht, ⟨hv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩⟩

macro "prove_param_set" name:ident gen:ident sp:ident valid:ident : command =>
  `(theorem $name : ∃ p, $gen = .ok p ∧ ParamsMatch p $sp := by
      refine check_param $gen _ $sp rfl $valid ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)

prove_param_set sha2_128s_matches Generated.Params.SLH_DSA_SHA2_128S Spec.sha2_128s Spec.sha2_128s_valid
prove_param_set sha2_128f_matches Generated.Params.SLH_DSA_SHA2_128F Spec.sha2_128f Spec.sha2_128f_valid
prove_param_set sha2_192s_matches Generated.Params.SLH_DSA_SHA2_192S Spec.sha2_192s Spec.sha2_192s_valid
prove_param_set sha2_192f_matches Generated.Params.SLH_DSA_SHA2_192F Spec.sha2_192f Spec.sha2_192f_valid
prove_param_set sha2_256s_matches Generated.Params.SLH_DSA_SHA2_256S Spec.sha2_256s Spec.sha2_256s_valid
prove_param_set sha2_256f_matches Generated.Params.SLH_DSA_SHA2_256F Spec.sha2_256f Spec.sha2_256f_valid
prove_param_set shake_128s_matches Generated.Params.SLH_DSA_SHAKE_128S Spec.shake_128s shake_128s_valid
prove_param_set shake_128f_matches Generated.Params.SLH_DSA_SHAKE_128F Spec.shake_128f shake_128f_valid
prove_param_set shake_192s_matches Generated.Params.SLH_DSA_SHAKE_192S Spec.shake_192s shake_192s_valid
prove_param_set shake_192f_matches Generated.Params.SLH_DSA_SHAKE_192F Spec.shake_192f shake_192f_valid
prove_param_set shake_256s_matches Generated.Params.SLH_DSA_SHAKE_256S Spec.shake_256s shake_256s_valid
prove_param_set shake_256f_matches Generated.Params.SLH_DSA_SHAKE_256F Spec.shake_256f shake_256f_valid

end Proofs.Params
