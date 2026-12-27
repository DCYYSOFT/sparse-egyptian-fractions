import Explicit.RealLower
import Mathlib.Analysis.Calculus.ParametricIntegral
namespace Explicit.Distribution
open Real MeasureTheory Filter
noncomputable section
variable {s : ℂ} {t C : ℝ} {A : ℝ → ℂ}
def kernel (A : ℝ → ℂ) (s : ℂ) (t : ℝ) := A t * (t:ℂ)^(-(s+1))
def kernelD (A : ℝ → ℂ) (s : ℂ) (t : ℝ) :=
  A t * ((t:ℂ)^(-(s+1)) * Complex.log t * (-1))
def transform (A : ℝ → ℂ) (s : ℂ) := ∫ t in Set.Ioi (1:ℝ), kernel A s t

theorem kernel_le (h : 1/8 < s.re) (u : 1 < t) (a : ‖A t‖ ≤ C) :
    ‖kernel A s t‖ ≤ C*t^(-9/8:ℝ) := by
  have p := zero_lt_one.trans u
  rw [kernel,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos p]
  refine mul_le_mul a (rpow_le_rpow_of_exponent_le u.le ?_) (by positivity)
    ((norm_nonneg _).trans a)
  simp only [Complex.neg_re,Complex.add_re,Complex.one_re]
  linarith

theorem kernelD_le (h : 1/8 < s.re) (u : 1 < t) (a : ‖A t‖ ≤ C) :
    ‖kernelD A s t‖ ≤ (16*C)*t^(-17/16:ℝ) := by
  have p := zero_lt_one.trans u
  have c := (norm_nonneg _).trans a
  rw [kernelD,← mul_assoc,← mul_assoc,norm_mul,norm_mul,norm_neg,norm_one,mul_one,
    ← Complex.ofReal_log p.le,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (log_pos u)]
  refine (mul_le_mul (kernel_le h u a) (log_le_rpow_div p.le (by norm_num : (0:ℝ)<1/16))
    (log_pos u).le (by positivity)).trans ?_
  rw [show (-17/16:ℝ) = -9/8+1/16 by norm_num,rpow_add p]
  exact le_of_eq (by ring)

theorem kernel_meas (a : Measurable A) (s : ℂ) : Measurable (kernel A s) := by
  unfold kernel
  fun_prop

theorem kernel_int (a : Measurable A) (b : ∀ t : ℝ, 1 < t → ‖A t‖ ≤ C)
    (h : 1/8 < s.re) : IntegrableOn (kernel A s) (Set.Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-9/8:ℝ) < -1)
    (by norm_num : (0:ℝ)<1)).const_mul C).mono' (kernel_meas a s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t u
  exact kernel_le h u (b t u)

theorem transform_norm (b : ∀ t : ℝ, 1 < t → ‖A t‖ ≤ C)
    (h : 1/8 < s.re) : ‖transform A s‖ ≤ 8*C := by
  unfold transform
  refine (norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-9/8:ℝ)< -1)
    (by norm_num : (0:ℝ)<1)).const_mul C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t u
    exact kernel_le h u (b t u)
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num),one_rpow]
    exact le_of_eq (by ring)
end
end Explicit.Distribution
