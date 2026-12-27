import Explicit.FourierPower
namespace Explicit
open MeasureTheory FourierTransform LargeGaps Real
open scoped ContDiff
noncomputable section

theorem inflation_sq (v : ℝ) : 1+v^2 ≤ inflation v ^ 2 := by
  have t : ‖v‖ ≤ 2*π*‖v‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith [pi_gt_three])
  have e : ‖v‖^2 = v^2 := by rw [Real.norm_eq_abs,sq_abs]
  unfold inflation
  nlinarith [norm_nonneg v]

theorem inflation_decay {v a B : ℝ} (n : ℕ) (u : 0 ≤ a) (b : a ≤ B)
    (h : (2*π*‖v‖)^(n+2)*a ≤ B) :
    a*inflation v^n ≤ (2^(n+2)*B)*(1+v^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have e := zero_le_one.trans (inflation_ge v)
  refine (mul_le_mul_of_nonneg_left (inflation_sq v) (by positivity :
    0 ≤ a*inflation v^n)).trans ?_
  rw [mul_assoc,← pow_add,mul_comm]
  by_cases m : 2*π*‖v‖ ≤ 1
  · exact mul_le_mul (pow_le_pow_left₀ e (by unfold inflation;linarith) _) b u (by positivity)
  · have g : inflation v ≤ 2*(2*π*‖v‖) := by unfold inflation;linarith
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e g _) u).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)

theorem line_cost_bound (g : TestLine) (c : HasCompactSupport (g : ℝ → ℂ)) (n : ℕ) {B : ℝ}
    (a : (∫ x, ‖g x‖) ≤ B) (b : (∫ x, ‖iteratedDeriv (n+2) (g : ℝ → ℂ) x‖) ≤ B) :
    lineCost (𝓕⁻ g) n ≤ 2^(n+2)*B*π := by
  have z (v : ℝ) : ‖𝓕⁻ g v‖ ≤ B := by
    have u := inverse_power g c 0 v
    simp only [pow_zero,one_mul,iteratedDeriv_zero] at u
    exact u.trans a
  rw [lineCost,← integral_univ_inv_one_add_sq,← integral_const_mul]
  exact integral_mono (inflation_int _ _) (integrable_inv_one_add_sq.const_mul _)
    fun v => inflation_decay n (norm_nonneg _) (z v) ((inverse_power g c (n+2) v).trans b)
end
end Explicit
