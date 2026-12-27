import Explicit.Spike
namespace Explicit.Design
open LargeGaps Finset MeasureTheory Real
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p M : ℕ} (D : Design k H p) (A : Spectrum ι μ)

theorem kernel_error (m : onset H ≤ M) (prime : Bool)
    (d : Fintype.card ι + prime.toNat = H) (z : β) :
    let L := log (scale M)
    let C := D.multiplierAt (Fintype.card ι) L⁻¹
    ‖D.pruned A (selector prime) L⁻¹ z - D.principal A L⁻¹ z‖ ≤
      2*C*L^(-(3/8):ℝ)*envelope A H z := by
  intro L C
  have a := log_ten D.large m
  have u : 0 < L := D.log_pos_scale m
  have b : Fintype.card ι ≤ H := by omega
  have c : 0 ≤ C := (by positivity : 0 ≤ L⁻¹^(2*H)).trans (D.multiplier_floor a b)
  by_cases h : low A L z
  · refine (D.low_frequency A m prime d z h).trans ?_
    have f : ‖D.principal A L⁻¹ z‖ ≤ C * envelope A H z := by
      rw [principal,norm_mul,Complex.norm_of_nonneg c]
      exact mul_le_mul_of_nonneg_left ((kernel_weight A z).trans (envelope_ge A H z)) c
    have g := mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ L^(-(3/8):ℝ))
    have t := mul_nonneg (norm_nonneg (D.principal A L⁻¹ z))
      (by positivity : 0 ≤ L^(-(3/8):ℝ))
    change ‖D.principal A L⁻¹ z‖ * L^(-(3/8):ℝ) ≤ _
    linarith
  · exact (D.high_frequency A a prime b z).trans
      (mul_le_mul_of_nonneg_left (envelope_high A u H z h) (by change 0 ≤ 2*C*_;positivity))
end
end Explicit.Design
