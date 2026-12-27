import Explicit.MarkKernel
namespace Explicit.Design
open LargeGaps MeasureTheory Real Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β} [SigmaFinite μ]
variable {k H p M : ℕ} (D : Design k H p) (T U : Transform ι μ)
theorem mark_error (m : onset H ≤ M) (d : Fintype.card ι + 1 = H)
    (q : Above (H^2)) (hq : ¬q.val ∣ D.forbidden)
    (h : 1+log (scale M) ≤ (q.val:ℝ)) (w : Integrable (loneWeight T H) μ)
    (v : Integrable (loneWeight U H) μ) :
    let L := log (scale M)
    let C := D.multiplierAt (Fintype.card ι) L⁻¹
    let S := crossSpectrum T U
    ‖D.erasedIntegral S q (selector true) L⁻¹ -
      (C:ℂ)*(∫ r, T.mixed r * U.mixed r ∂orthant ι)‖ ≤
      (16+48*H)*C*L^(-(3/8):ℝ)*((∫ z, loneWeight T H z ∂μ)*(∫ z, loneWeight U H z ∂μ)) := by
  intro L C S
  have j : Integrable (weighted (crossSpectrum T U) H) (μ.prod μ) :=
    (w.mul_prod v).congr (Eventually.of_forall fun z => (cross_weight T U H z).symm)
  have b : (∫ z, weighted (crossSpectrum T U) H z ∂μ.prod μ) = ((∫ z, loneWeight T H z ∂μ)*(∫ z, loneWeight U H z ∂μ)) := by
    simp_rw [cross_weight]
    rw [integral_prod_mul]
  have eq : (C:ℂ)*S.energyTerm =
      ∫ z, S.g z * D.principal S L⁻¹ z ∂μ.prod μ := by
    rw [Spectrum.energyTerm,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _)
  rw [← cross_energy,eq,erasedIntegral,← integral_sub
    (D.erase_integrable S (by omega) true (log_ten D.large m) q hq)
    (D.principal_integrable S _),← b,← integral_const_mul]
  exact norm_integral_le_of_norm_le (j.const_mul _) (Eventually.of_forall
    (D.mark_kernel S m d q h))
end
end Explicit.Design
