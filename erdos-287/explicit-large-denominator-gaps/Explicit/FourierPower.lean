import Explicit.TensorCost
namespace Explicit
open MeasureTheory FourierTransform LargeGaps Real
open scoped ContDiff
noncomputable section
variable {f : ℝ → ℂ}

theorem iterated_int (a : ContDiff ℝ ∞ f) (c : HasCompactSupport f) (n : ℕ) :
    Integrable (iteratedDeriv n f) := by
  apply (a.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
  clear a
  induction n with
  | zero => simpa
  | succ n h => rw [iteratedDeriv_succ]; exact h.deriv

theorem fourier_power (a : ContDiff ℝ ∞ f) (c : HasCompactSupport f) (n : ℕ) (v : ℝ) :
    ‖𝓕 (iteratedDeriv n f) v‖ = (2*π*‖v‖)^n * ‖𝓕 f v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := iterated_int a c (n+1)
    rw [iteratedDeriv_succ] at u
    rw [iteratedDeriv_succ,Real.fourier_deriv (iterated_int a c n)
      (a.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n))) u,norm_smul,ih]
    simp [abs_of_pos pi_pos,pow_succ]
    ring

theorem fourier_point (i : Integrable f) (v : ℝ) : ‖𝓕 f v‖ ≤ ∫ x, ‖f x‖ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply norm_integral_le_of_norm_le i.norm
  filter_upwards with x
  simp [Complex.norm_exp]

theorem inverse_power (g : TestLine) (c : HasCompactSupport (g : ℝ → ℂ)) (n : ℕ) (v : ℝ) :
    (2*π*‖v‖)^n * ‖𝓕⁻ g v‖ ≤ ∫ x, ‖iteratedDeriv n (g : ℝ → ℂ) x‖ := by
  have a : ContDiff ℝ ∞ (g : ℝ → ℂ) := g.smooth _
  have t := fourier_point (iterated_int a c n) (-v)
  rw [fourier_power a c,norm_neg] at t
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg]
  exact t
end
end Explicit
