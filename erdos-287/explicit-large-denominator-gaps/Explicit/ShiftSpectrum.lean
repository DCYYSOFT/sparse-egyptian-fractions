import Explicit.DensityTransform
namespace Explicit
open MeasureTheory Finset LargeGaps Filter
noncomputable section
def rotation (v : ℝ) := vertical v - 1
def inflation (v : ℝ) := 1+2*Real.pi*‖v‖
theorem inflation_ge (v : ℝ) : 1 ≤ inflation v := le_add_of_nonneg_right (by positivity)
theorem rotation_re (v : ℝ) : (rotation v).re = 0 := by simp [rotation,vertical_re]
theorem rotation_norm (v : ℝ) : ‖rotation v‖ = 2*Real.pi*‖v‖ := by
  simp [rotation,vertical,abs_of_pos Real.pi_pos]

theorem rotation_bound (v : ℝ) (z : ℂ) (h : z.re = 1) :
    ‖z+rotation v‖ ≤ inflation v * ‖z‖ := by
  have p := h.symm.le.trans (Complex.re_le_norm z)
  refine (norm_add_le _ _).trans ?_
  rw [rotation_norm,inflation,add_mul,one_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) p)

theorem inflation_int (f : TestLine) (n : ℕ) :
    Integrable (fun v => ‖f v‖ * inflation v ^ n) := by
  have h := (f.integrable.norm.add (f.integrable_pow_mul MeasureTheory.volume n)).mul_const
    ((1+2*Real.pi)^n)
  refine h.mono' (by unfold inflation;fun_prop) ?_
  filter_upwards with v
  change ‖‖f v‖ * inflation v ^ n‖ ≤ (‖f v‖ + ‖v‖^n * ‖f v‖) * (1+2*Real.pi)^n
  have p := zero_le_one.trans (inflation_ge v)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases u : ‖v‖ ≤ 1
  · have b : inflation v ≤ 1+2*Real.pi :=
      add_le_add le_rfl (mul_le_of_le_one_right (by positivity) u)
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (pow_le_pow_left₀ p b _)
      (by positivity) (by positivity)
  · have b : inflation v ≤ ‖v‖*(1+2*Real.pi) := by unfold inflation;linarith
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p b n) (norm_nonneg _)).trans ?_
    rw [mul_pow,← mul_assoc,mul_comm ‖f v‖]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
end
end Explicit
