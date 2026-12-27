import Explicit.KernelError
namespace Explicit.Design
open LargeGaps Finset MeasureTheory Real Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p : ℕ} (D : Design k H p) (A : Spectrum ι μ)

theorem pruned_integrable (d : Fintype.card ι ≤ H) (prime : Bool) {L : ℝ} (a : 10 ≤ L) :
    Integrable (fun z => A.g z * D.pruned A (selector prime) L⁻¹ z) μ := by
  have h : Measurable (D.pruned A (selector prime) L⁻¹) :=
    measurable_of_tendsto_metrizable' atTop
      (fun B => A.measurable_partial _ _ (D.poolAt B))
      (tendsto_pi_nhds.mpr (D.pool_limit A d (selector_le prime) (inv_pos.mpr (by linarith))))
  refine (A.finite.norm.mul_const ((2*L)^(6*H))).mono'
    (A.finite.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (D.full_bound A d (selector_le prime) (by linarith) z)
    (norm_nonneg _)

theorem principal_integrable (t : ℝ) :
    Integrable (fun z => A.g z * D.principal A t z) μ := by
  have h : Measurable (D.principal A t) := by
    apply measurable_const.mul
    apply Finset.measurable_prod
    intro i _
    exact ((A.xm i).mul (A.ym i)).div ((A.xm i).add (A.ym i))
  refine (A.moment.mul_const ‖(D.multiplierAt (Fintype.card ι) t:ℂ)‖).mono'
    (A.finite.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro z
  rw [norm_mul,principal,norm_mul,mul_assoc,mul_comm _ ‖(D.multiplierAt _ _:ℂ)‖]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (kernel_weight A z)
    (norm_nonneg _)) (norm_nonneg _)
end
end Explicit.Design
