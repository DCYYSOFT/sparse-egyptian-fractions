import Explicit.FourCosts
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound ArithmeticFunction
noncomputable section
variable {A D : ℕ} {S : Finset ℕ}

theorem mu_size (D : ℕ) (v : bounded S A) :
    size S (afVal (longMu D)) ≤ √A * (1+Real.log A)^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,mul_pow,sq_sqrt (Nat.cast_nonneg A),← pow_mul]
  simp only [afVal,Complex.norm_real,Real.norm_eq_abs]
  exact (sum_le_sum_of_subset_of_nonneg (fun n t => mem_Ioc.mpr (v n t))
    (fun _ _ _ => sq_nonneg _)).trans (longMu_square D A)

theorem lambda_size (D : ℕ) (v : bounded S A) :
    size S (afVal (longLambda D)) ≤ √A * (1+Real.log A)^2 := by
  have l := log_natCast_nonneg A
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,mul_pow,sq_sqrt (Nat.cast_nonneg A)]
  have b (n) (t : n ∈ S) : ‖afVal (longLambda D) n‖ ≤ (1+Real.log A)^2 := by
    rw [afVal,longLambda_value]
    split
    · simp [sq_nonneg]
    rw [Complex.norm_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans ((log_le_log (Nat.cast_pos.mpr (v n t).1)
      (Nat.cast_le.mpr (v n t).2)).trans (by nlinarith))
  refine (sum_le_sum (fun n t => pow_le_pow_left₀ (norm_nonneg _) (b n t) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have g : S ⊆ Ioc 0 A := fun n t => mem_Ioc.mpr (v n t)
  have e := card_le_card g
  rw [Nat.card_Ioc,Nat.sub_zero] at e
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (sq_nonneg _)
end
end Explicit.Distribution
