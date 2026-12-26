import LargeGaps.Tensor
namespace LargeGaps.Transform
open MeasureTheory Finset Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (T : Transform ι μ)

theorem integrable_inverse (r : ι → ℝ) :
    Integrable (fun z => T.g z * ∏ i, Complex.exp (-T.x z i * r i)) μ := by
  apply (T.finite.norm.mul_const (∏ i, Real.exp (-r i))).mono'
  · apply T.finite.aestronglyMeasurable.mul
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro i _
    exact Complex.continuous_exp.measurable.comp ((T.xm i).neg.mul_const _)
  · apply Eventually.of_forall
    intro z
    simp [norm_prod,Complex.norm_exp,Complex.mul_re,T.hx]

theorem integrable_mixed (r : ι → ℝ) :
    Integrable (fun z => T.g z * laplace (T.x z) r) μ := by
  apply (T.moment.mul_const (∏ i, Real.exp (-r i))).mono'
  · apply T.finite.aestronglyMeasurable.mul
    apply Measurable.aestronglyMeasurable
    unfold laplace
    apply Finset.measurable_prod
    intro i _
    exact (T.xm i).neg.mul (Complex.continuous_exp.measurable.comp ((T.xm i).neg.mul_const _))
  · apply Eventually.of_forall
    intro z
    simp only [laplace,norm_mul,norm_prod,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro i _
    have h := Complex.re_le_norm (T.x z i)
    rw [T.hx] at h
    simpa [Complex.norm_exp,Complex.mul_re,T.hx] using
      mul_le_mul_of_nonneg_right (le_self_pow₀ h (by decide : (2:ℕ) ≠ 0))
        (Real.exp_pos (-r i)).le
end
end LargeGaps.Transform
