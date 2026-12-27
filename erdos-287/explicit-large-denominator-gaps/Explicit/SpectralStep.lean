import Explicit.WindowBound
namespace Explicit.Smoothing
open FourierTransform Real MeasureTheory
open scoped ContDiff
noncomputable section
def spectral (f : ℝ → ℂ) (x : ℝ) := ‖𝓕 f x‖ + ‖deriv (𝓕 f) x‖

theorem freq_diff {f : ℝ → ℂ} (c : Continuous f) (s : HasCompactSupport f) (x : ℝ) :
    HasDerivAt (𝓕 f) (𝓕 (fun t : ℝ => (-2 * (π:ℂ) * Complex.I * t) • f t) x) x :=
  Real.hasDerivAt_fourier (c.integrable_of_hasCompactSupport s)
    ((continuous_id.smul c).integrable_of_hasCompactSupport s.smul_left) x

theorem spectral_step {f : ℝ → ℂ} (d : ContDiff ℝ ∞ f) (s : HasCompactSupport f) (x : ℝ) :
    (1+|x|)*spectral f x ≤ 2*spectral f x + spectral (deriv f) x := by
  let C := 2 * (π:ℂ) * Complex.I
  have cp : 1 ≤ ‖C‖ := by
    simp only [C,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,Complex.norm_ofNat,
      abs_of_pos pi_pos]
    linarith [pi_gt_three]
  have t : 𝓕 (deriv f) = fun u : ℝ => C*u*𝓕 f u :=
    Real.fourier_deriv (d.continuous.integrable_of_hasCompactSupport s)
      (d.differentiable (by simp)) ((d.continuous_deriv (by simp)).integrable_of_hasCompactSupport s.deriv)
  have z := ((freq_diff d.continuous s x).differentiableAt).hasDerivAt
  have q := (((hasDerivAt_id' x).ofReal_comp.const_mul C).mul z).deriv
  simp only [Complex.ofReal_one,mul_one] at q
  have a : |x| * ‖𝓕 f x‖ ≤ ‖𝓕 (deriv f) x‖ := by
    rw [t]; simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) cp) (norm_nonneg _)
  have b : |x| * ‖deriv (𝓕 f) x‖ ≤ ‖deriv (𝓕 (deriv f)) x‖ + ‖𝓕 f x‖ := by
    rw [t]; erw [q, mul_assoc C (x:ℂ),← mul_add,norm_mul]
    apply le_trans _ (add_le_add (le_mul_of_one_le_left (norm_nonneg _) cp) le_rfl)
    simpa [Complex.norm_real] using norm_sub_le (𝓕 f x + (x:ℂ)*deriv (𝓕 f) x) (𝓕 f x)
  unfold spectral
  linarith [norm_nonneg (deriv (𝓕 f) x)]
end
end Explicit.Smoothing
