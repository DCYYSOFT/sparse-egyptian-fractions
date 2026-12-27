import Explicit.CrossSpectrum
namespace Explicit.Design
open LargeGaps Finset MeasureTheory Real Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p M : ℕ} (D : Design k H p)
variable (T U : Transform ι μ) [SigmaFinite μ]
omit [SigmaFinite μ] in
theorem cross_weight (H : ℕ) (z : β × β) :
    weighted (crossSpectrum T U) H z = loneWeight T H z.1 * loneWeight U H z.2 := by
  simp only [weighted,envelope,loneWeight,momentWeight,crossSpectrum,norm_mul,prod_mul_distrib]
  ring

theorem cross_error (m : onset H ≤ M) (prime : Bool)
    (d : Fintype.card ι + prime.toNat = H) (i : Integrable (loneWeight T H) μ)
    (j : Integrable (loneWeight U H) μ) :
    let L := log (scale M)
    let C := D.multiplierAt (Fintype.card ι) L⁻¹
    ‖D.mainIntegral (crossSpectrum T U) (selector prime) L⁻¹ -
      (C:ℂ)*(∫ r, T.mixed r * U.mixed r ∂orthant ι)‖ ≤
      2*C*L^(-(3/8):ℝ)*((∫ z, loneWeight T H z ∂μ)*(∫ z, loneWeight U H z ∂μ)) := by
  have v : Integrable (weighted (crossSpectrum T U) H) (μ.prod μ) :=
    (i.mul_prod j).congr (Eventually.of_forall fun z => (cross_weight T U H z).symm)
  have e := D.integrated_error (crossSpectrum T U) m prime d v
  simp_rw [cross_weight,cross_energy] at e
  rw [integral_prod_mul] at e
  exact e
end
end Explicit.Design
