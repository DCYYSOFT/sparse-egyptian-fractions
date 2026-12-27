import Explicit.ErasedLimit
namespace Explicit.Design
open LargeGaps MeasureTheory Real Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p : ℕ} (D : Design k H p) (A : Spectrum ι μ)
theorem erase_integrable (d : Fintype.card ι ≤ H) (prime : Bool) {L : ℝ} (a : 10 ≤ L)
    (q : Above (H^2)) (hq : ¬q.val ∣ D.forbidden) :
    Integrable (fun z => A.g z * (D.pruned A (selector prime) L⁻¹ z /
      localFactor A q (selector prime) L⁻¹ z)) μ := by
  have t : 0 < L⁻¹ := by exact inv_pos.mpr (by linarith)
  have m := measurable_of_tendsto_metrizable' atTop
    (fun B => A.measurable_partial (selector prime) L⁻¹ ((D.poolAt B).erase q))
    (tendsto_pi_nhds.mpr (D.erased_limit A q hq d (selector_le prime) t))
  refine ((D.pruned_integrable A d prime a).norm.mul_const (2:ℝ)).mono'
    (A.finite.aestronglyMeasurable.mul m.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [div_eq_mul_inv,← mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (D.factor_bounds A q d (selector_le prime) t z).2.1 (norm_nonneg _)
end
end Explicit.Design
