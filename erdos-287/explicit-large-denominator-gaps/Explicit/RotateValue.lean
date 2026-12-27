import Explicit.Rotate
namespace Explicit
open MeasureTheory Finset LargeGaps Filter FourierTransform
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β} [SigmaFinite μ]
variable (T : Transform ι μ) (f : TestLine)

theorem rot_line (r : ℝ) : (∫ v, f v * Complex.exp (-rotation v*r)) = 𝓕 f r := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_eq_mul,mul_comm]
  unfold rotation vertical
  push_cast
  congr 2
  ring

theorem rotate_value (r : ι → ℝ) :
    (rotate T f).inverse r = 𝓕 f (∑ i, r i) * T.inverse r := by
  rw [← rot_line,Transform.inverse,Transform.inverse,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [rotate,neg_add,add_mul,Complex.exp_add,prod_mul_distrib,
    ← Complex.exp_sum,← mul_sum,Complex.ofReal_sum]
  ring
end
end Explicit
