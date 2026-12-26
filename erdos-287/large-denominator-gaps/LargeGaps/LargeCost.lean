import LargeGaps.Cost
namespace LargeGaps
open scoped SchwartzMap
noncomputable section

theorem large_cost (ψ : 𝓢(ℝ,ℂ)) {C K : ℝ} (cp : 0 ≤ C) (kp : 0 ≤ K)
    {s X : ℕ} (p : 0 < s) (r : (s^16)^100 ≤ X) (le : logSize X ≤ (s:ℝ)^4) :
    2*K*((s^16:ℕ):ℝ)^3*((s^16)^18:ℕ)^2*logSize X^2 +
      blockCost ψ X X (2*logSize X^2) C ≤
      (2*K+waveCost ψ*2*C)*(X*(s:ℝ)^15) := by
  have sp : (1:ℝ) ≤ s := by exact_mod_cast p
  have l := logSize_one X
  have a : ((s^16:ℕ):ℝ)^3*((s^16)^18:ℕ)^2 ≤ X := by
    exact_mod_cast (show (s^16)^3*((s^16)^18)^2 ≤ X by
      rw [← pow_mul (s^16) 18 2,← pow_add]
      exact (Nat.pow_le_pow_right (by positivity : 0 < s^16) (by decide : 3+18*2 ≤ 100)).trans r)
  have z : logSize X^3 ≤ (s:ℝ)^15 :=
    (pow_le_pow_left₀ (by linarith) le 3).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ sp (by decide))
  rw [add_mul]
  apply add_le_add
  · rw [mul_assoc (2*K),mul_assoc (2*K)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul a ((pow_le_pow_right₀ l (by decide : 2 ≤ 3)).trans z)
      (sq_nonneg _) (by positivity)) (by positivity)
  apply (block_cost ψ X X (by positivity) cp).trans
  have w := waveCost_nn ψ
  convert mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ waveCost ψ*2*C*X) using 1 <;> ring
end
end LargeGaps
