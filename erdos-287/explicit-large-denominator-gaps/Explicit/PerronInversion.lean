import Explicit.PerronDecay
namespace Explicit.Perron
open Real MeasureTheory FourierTransform Distribution
noncomputable section
variable {η c : ℝ}

theorem inversion (h : 1/2 ≤ c) (u : c ≤ 2) (p : 0 ≤ η) (v : η ≤ 1/10) (x : ℝ) :
    (taper η x:ℂ) = ((2*π:ℝ)⁻¹) •
      ∫ t : ℝ, Complex.exp (-atHeight c t*x) * kernel η (atHeight c t) := by
  have z : 0 < c := by linarith
  have w := (packet_int (s := c) (by simpa using z) η).fourierInv_fourier_eq
    (fourier_int h u p v) (packet_cont η c).continuousAt (v := x)
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at w
  rw [show (2*π:ℝ)⁻¹ = |(-2*π:ℝ)⁻¹| by rw [abs_inv,neg_mul,abs_neg,abs_of_pos (by positivity)],
    ← Measure.integral_comp_mul_left]
  apply mul_left_cancel₀ (Complex.exp_ne_zero ((c:ℂ)*x))
  rw [mul_comm _ (taper η x:ℂ),← packet,← w,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [packet_fourier z p,smul_eq_mul,← mul_assoc,← Complex.exp_add]
  unfold atHeight
  push_cast
  ring_nf
end
end Explicit.Perron
