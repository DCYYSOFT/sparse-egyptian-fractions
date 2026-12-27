import Explicit.ErasePoint
namespace Explicit.Design
open LargeGaps MeasureTheory Real Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β} [SigmaFinite μ]
variable {k H p M : ℕ} (D : Design k H p) (T : Transform ι μ)
theorem erase_error (m : onset H ≤ M) (d : Fintype.card ι = H)
    (q : Above (H^2)) (hq : ¬q.val ∣ D.forbidden)
    (i : ι) (u : 0 ≤ coord (scale M) q.val) (w : Integrable (loneWeight T H) μ) :
    let L := log (scale M)
    let C := D.multiplierAt (Fintype.card ι) L⁻¹
    let S := shiftTransform T i u
    ‖D.erasedIntegral S.square q (selector false) L⁻¹ -
      (C:ℂ)*(∫ r, S.mixed r ^ 2 ∂orthant ι)‖ ≤
      (16+48*H)*C*L^(-(3/8):ℝ)*(∫ z, loneWeight T H z ∂μ)^2 := by
  intro L C S
  have j : Integrable (weighted T.square H) (μ.prod μ) :=
    (w.mul_prod w).congr (Eventually.of_forall fun z => (square_weight T H z).symm)
  have b : (∫ z, weighted T.square H z ∂μ.prod μ) = (∫ z, loneWeight T H z ∂μ)^2 := by
    simp_rw [square_weight]
    rw [integral_prod_mul,sq]
  have eq : (C:ℂ)*S.square.energyTerm =
      ∫ z, S.square.g z * D.principal S.square L⁻¹ z ∂μ.prod μ := by
    rw [Spectrum.energyTerm,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _)
  rw [← S.square_energy,eq,erasedIntegral,← integral_sub
    (D.erase_integrable S.square d.le false (log_ten D.large m) q hq)
    (D.principal_integrable S.square _),← b,← integral_const_mul]
  exact norm_integral_le_of_norm_le (j.const_mul _) (Eventually.of_forall
    (D.erase_point T m d q i u))
end
end Explicit.Design
