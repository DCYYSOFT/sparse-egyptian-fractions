import Explicit.Integrability
namespace Explicit.Design
open LargeGaps Finset MeasureTheory Real Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p M : ℕ} (D : Design k H p) (A : Spectrum ι μ)

def weighted (H : ℕ) (z : β) := ‖A.g z‖ * envelope A H z

theorem integrated_error (m : onset H ≤ M) (prime : Bool)
    (d : Fintype.card ι + prime.toNat = H) (i : Integrable (weighted A H) μ) :
    let L := log (scale M)
    let C := D.multiplierAt (Fintype.card ι) L⁻¹
    ‖D.mainIntegral A (selector prime) L⁻¹ - (C:ℂ)*A.energyTerm‖ ≤
      2*C*L^(-(3/8):ℝ)*(∫ z, weighted A H z ∂μ) := by
  intro L C
  have eq : (C:ℂ)*A.energyTerm = ∫ z, A.g z * D.principal A L⁻¹ z ∂μ := by
    rw [Spectrum.energyTerm,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _)
  rw [eq,mainIntegral,← integral_sub (D.pruned_integrable A (by omega) prime (log_ten D.large m))
    (D.principal_integrable A _),← integral_const_mul]
  apply norm_integral_le_of_norm_le (i.const_mul _)
  refine Eventually.of_forall fun z => ?_
  rw [← mul_sub,norm_mul,weighted,mul_left_comm (2*C*_)]
  exact mul_le_mul_of_nonneg_left (D.kernel_error A m prime d z) (norm_nonneg _)

def loneWeight (T : Transform ι μ) (H : ℕ) (z : β) :=
  ‖T.g z‖ * spike H (T.x z) * ∏ i, ‖T.x z i‖^2

variable [SigmaFinite μ]
omit [SigmaFinite μ] in
theorem square_weight (T : Transform ι μ) (H : ℕ) (z : β × β) :
    weighted T.square H z = loneWeight T H z.1 * loneWeight T H z.2 := by
  simp only [weighted,envelope,loneWeight,momentWeight,Transform.square,norm_mul,prod_mul_distrib]
  ring

theorem square_error (T : Transform ι μ) (m : onset H ≤ M) (prime : Bool)
    (d : Fintype.card ι + prime.toNat = H) (i : Integrable (loneWeight T H) μ) :
    let L := log (scale M)
    let C := D.multiplierAt (Fintype.card ι) L⁻¹
    ‖D.mainIntegral T.square (selector prime) L⁻¹ -
      (C:ℂ)*(∫ r, T.mixed r ^ 2 ∂orthant ι)‖ ≤
      2*C*L^(-(3/8):ℝ)*(∫ z, loneWeight T H z ∂μ)^2 := by
  have j : Integrable (weighted T.square H) (μ.prod μ) :=
    (i.mul_prod i).congr (Eventually.of_forall fun z => (square_weight T H z).symm)
  have e := D.integrated_error T.square m prime d j
  simp_rw [square_weight,T.square_energy] at e
  rw [integral_prod_mul,← sq] at e
  exact e
end
end Explicit.Design
