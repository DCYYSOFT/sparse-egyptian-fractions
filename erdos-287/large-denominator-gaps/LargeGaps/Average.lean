import LargeGaps.Base
import Mathlib.Algebra.Order.Chebyshev
namespace LargeGaps
open Finset
variable {α : Type*}

/-- Apply after bounding the unweighted progression errors and their divisor-weighted sum. -/
theorem weighted_error (s : Finset α) (E b : α → ℝ) (h : ∀ i ∈ s, 0 ≤ E i) :
    (∑ i ∈ s, b i * E i)^2 ≤ (∑ i ∈ s, E i) * ∑ i ∈ s, b i ^ 2 * E i := by
  have a := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (E i))
    (fun i => b i * Real.sqrt (E i))
  simp only [mul_pow] at a
  have clean : ∀ i ∈ s, Real.sqrt (E i) ^ 2 = E i := fun i hi => Real.sq_sqrt (h i hi)
  have eq : ∀ i ∈ s, Real.sqrt (E i) * (b i * Real.sqrt (E i)) = b i * E i := by
    intro i hi
    rw [mul_left_comm, ← sq, clean i hi]
  rw [sum_congr rfl eq, sum_congr rfl clean,
    sum_congr rfl (fun i hi => congrArg (b i ^ 2 * ·) (clean i hi))] at a
  exact a

/-- Fourth-power form of the averaged collision estimate. -/
theorem average (s : Finset α) (B C E : α → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (hc : ∀ i ∈ s, 0 ≤ C i) (he : ∀ i ∈ s, 0 ≤ E i)
    (bound : ∀ i ∈ s, B i ^ 4 ≤ K * (C i * E i)) :
    (∑ i ∈ s, B i)^4 ≤ (s.card : ℝ)^2 * (K * ((∑ i ∈ s, C i) * ∑ i ∈ s, E i)) := by
  have h : ∑ i ∈ s, B i ^ 2 ≤ Real.sqrt K *
      ∑ i ∈ s, Real.sqrt (C i) * Real.sqrt (E i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← Real.sqrt_mul (hc i hi), ← Real.sqrt_mul hk]
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact bound i hi
  have h2 := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (C i)) (fun i => Real.sqrt (E i))
  rw [sum_congr rfl (fun i hi => Real.sq_sqrt (hc i hi)),
      sum_congr rfl (fun i hi => Real.sq_sqrt (he i hi))] at h2
  rw [show 4 = 2*2 by decide,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) sq_sum_le_card_mul_sum_sq 2).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _)) h 2).trans
  rw [mul_pow,Real.sq_sqrt hk]
  exact mul_le_mul_of_nonneg_left h2 hk
end LargeGaps
