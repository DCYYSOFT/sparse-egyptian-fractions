import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace Explicit
open MeasureTheory Filter Finset
noncomputable section
def fracTerm (s : ℂ) (t : ℝ) := ((t:ℂ) - ⌊t⌋₊) * (t:ℂ)^(-(s+1))
variable {s : ℂ}

theorem frac_le (h : 1 < s.re) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (1:ℝ)), ‖fracTerm s t‖ ≤ t^(-2:ℝ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have a : 1 < t := ht
  have p : 0 < t := by linarith
  rw [fracTerm,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos p,
    ← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le p.le))]
  apply le_trans (mul_le_of_le_one_left (by positivity) (by linarith [Nat.lt_floor_add_one t]))
  apply Real.rpow_le_rpow_of_exponent_le a.le
  simp only [Complex.neg_re,Complex.add_re,Complex.one_re]
  linarith

theorem frac_integrable (h : 1 < s.re) : IntegrableOn (fracTerm s) (Set.Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)).mono' ?_ (frac_le h)
  apply Measurable.aestronglyMeasurable
  unfold fracTerm
  fun_prop

theorem frac_bound (h : 1 < s.re) : ‖∫ t in Set.Ioi 1, fracTerm s t‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt
    (by norm_num : (-2:ℝ) < -1) (by norm_num : (0:ℝ) < 1)) (frac_le h)).trans ?_
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  norm_num

theorem zeta_floor (h : 1 < s.re) :
    riemannZeta s = s * ∫ t in Set.Ioi (1:ℝ), (⌊t⌋₊:ℂ) * (t:ℂ)^(-(s+1)) := by
  rw [← LSeries_one_eq_riemannZeta h,LSeries_eq_mul_integral' _ zero_le_one h]
  · simp [Nat.card_Icc]
  · apply Asymptotics.isBigO_of_le
    intro n
    simp [Nat.card_Icc]
end
end Explicit
