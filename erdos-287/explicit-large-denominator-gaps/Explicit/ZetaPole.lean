import Explicit.ZetaFraction
import LargeGaps.Pole
namespace Explicit
open MeasureTheory Filter LargeGaps
noncomputable section
variable {s : ℂ}

theorem zeta_split (h : 1 < s.re) :
    riemannZeta s = s * ((s-1)⁻¹ - ∫ t in Set.Ioi 1, fracTerm s t) := by
  have m : (-s).re < -1 := by rw [Complex.neg_re]; linarith
  have a : (s-1)⁻¹ = ∫ t in Set.Ioi (1:ℝ), (t:ℂ)^(-s) := by
    rw [integral_Ioi_cpow_of_lt m zero_lt_one,Complex.ofReal_one,Complex.one_cpow,
      show -s+1 = -(s-1) by ring,neg_div_neg_eq,one_div]
  rw [zeta_floor h,a,← integral_sub (integrableOn_Ioi_cpow_of_lt m zero_lt_one) (frac_integrable h)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have u : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
  have b : (t:ℂ)^(-s) = t * (t:ℂ)^(-(s+1)) := by
    rw [show -s = 1 + -(s+1) by ring,Complex.cpow_add _ _ u,Complex.cpow_one]
  rw [b,fracTerm]
  ring

theorem zeta_regular (h : 1 < s.re) :
    ‖riemannZeta s - (s-1)⁻¹‖ ≤ 1 + ‖s‖ := by
  have nz : s-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at h)
  rw [zeta_split h,mul_sub,sub_right_comm,← sub_one_mul,mul_inv_cancel₀ nz]
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) (frac_bound h))

theorem pole_error {x : ℂ} {t : ℝ} (p : 0 < x.re) (v : 0 < t) (h : t*‖x‖ ≤ 1) :
    ‖pole x t * x - 1‖ ≤ 3 * (t*‖x‖) := by
  have a : 1 < (shifted x t).re := by
    rw [shifted,Complex.add_re,Complex.one_re,Complex.re_ofReal_mul]
    nlinarith
  have b : ‖shifted x t‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos v]
    linarith
  have c : (t:ℂ)*x ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr v.ne')
    (by rintro rfl;simp at p)
  have e : pole x t * x - 1 =
      (riemannZeta (shifted x t) - (shifted x t-1)⁻¹) * ((t:ℂ)*x) := by
    rw [pole,sub_mul,show shifted x t-1 = (t:ℂ)*x by simp [shifted],inv_mul_cancel₀ c]
    ring
  rw [e,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos v]
  exact mul_le_mul_of_nonneg_right ((zeta_regular a).trans (by linarith)) (by positivity)
end
end Explicit
