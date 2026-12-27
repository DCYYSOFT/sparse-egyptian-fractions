import Explicit.FourthMoment
namespace Explicit.Distribution
open LargeGaps Finset Real
noncomputable section
variable {R : ℕ} {I : Finset PrimitiveChar}

theorem weighted_fourth (u : ∀ x ∈ I, x.q ≤ R) (H : ℕ)
    (F : PrimitiveChar → ℝ) (n : ∀ x ∈ I, 0 ≤ F x) :
    (∑ x ∈ I, conductorWeight H x.q * F x)^4 ≤
      (∑ x ∈ I, F x / x.q)^2 * ((1+log R)^((100*H)^4+1) * ∑ x ∈ I, F x ^ 2) := by
  have a := weighted_error I (fun x => F x / x.q) (fun x => bonus H x.q)
    (fun x t => div_nonneg (n x t) (Nat.cast_nonneg _))
  have b := sum_mul_sq_le_sq_mul_sq I (fun x => bonus H x.q ^ 2 / x.q) F
  have c := b.trans (mul_le_mul_of_nonneg_right (fourth_charge u H)
    (sum_nonneg fun _ _ => sq_nonneg _))
  have d := pow_le_pow_left₀ (sq_nonneg _) a 2
  rw [← pow_mul,mul_pow] at d
  unfold conductorWeight
  unfold bonus at c d
  simp only [div_mul_eq_mul_div,← mul_div_assoc] at *
  exact d.trans (mul_le_mul_of_nonneg_left c (sq_nonneg _))
end
end Explicit.Distribution
