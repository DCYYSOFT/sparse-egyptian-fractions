import Explicit.PerronKernel
namespace Explicit.Perron
open Real MeasureTheory Set FourierTransform Distribution
noncomputable section
variable {η c : ℝ}

theorem height_sq (c t : ℝ) : ‖atHeight c t‖^2 = c^2+t^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,axis_height,im_height,sq,sq]

theorem kernel_decay (h : 1/2 ≤ c) (u : c ≤ 2) (_p : 0 ≤ η) (v : η ≤ 1/10) (t : ℝ) :
    ‖kernel η (atHeight c t)‖ ≤ 12*(1+t^2)⁻¹ := by
  have z : 0 < c := by linarith
  have e : exp (c*η) ≤ 2 := by
    have i := Real.add_one_le_exp (-(c*η))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at i
    have j : c*η ≤ 1/5 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right j (exp_pos (c*η)).le]
  rw [kernel,norm_div,norm_pow,height_sq,← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
  rw [Complex.norm_exp,Complex.mul_re,axis_height,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,norm_one]
  refine (div_le_div_of_nonneg_right (show exp (c*η)+1 ≤ 3 by linarith) (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg t]

theorem kernel_int (h : 1/2 ≤ c) (u : c ≤ 2) (p : 0 ≤ η) (v : η ≤ 1/10) :
    Integrable (fun t => kernel η (atHeight c t)) := by
  apply (integrable_inv_one_add_sq.const_mul (12:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold kernel atHeight
    fun_prop
  exact Filter.Eventually.of_forall (kernel_decay h u p v)

theorem fourier_int (h : 1/2 ≤ c) (u : c ≤ 2) (p : 0 ≤ η) (v : η ≤ 1/10) :
    Integrable (𝓕 (packet η c)) := by
  have e : 𝓕 (packet η c) = fun t => kernel η (atHeight c (-2*π*t)) :=
    funext (packet_fourier (by linarith) p)
  rw [e]
  exact (kernel_int h u p v).comp_mul_left' (show -2*π ≠ 0 by have := pi_pos;positivity)
end
end Explicit.Perron
