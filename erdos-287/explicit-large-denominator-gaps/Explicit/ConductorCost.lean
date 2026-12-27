import Explicit.MultipleCost
namespace Explicit.Distribution
open LargeGaps Finset Real
noncomputable section
variable {α : Type*} {Q H F : ℕ}

def conductorWeight (H n : ℕ) := ((100:ℝ)*H)^n.primeFactors.card / n

theorem conductor_cost (h : 1 ≤ H) (hf : 0 < F) (S : Finset ℕ)
    (s : ∀ n ∈ S, F*n ∈ Icc 1 Q) (T : Finset α) (r : α → ℕ) (v : α → ℝ)
    (hr : ∀ x ∈ T, 0 < r x) (hv : ∀ x ∈ T, 0 ≤ v x) :
    (∑ q ∈ S, Design.copies H q * (((F*q).totient:ℝ)⁻¹ *
      ∑ x ∈ T, if r x ∣ F*q then v x else 0)) ≤
      (1+log Q)^(8*H) * ∑ x ∈ T, conductorWeight H (r x) * v x := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x u
  have a := level_cost h hf (hr x u) S s
  have z : charge (8*H-1) (r x) ≤ conductorWeight H (r x) := by
    unfold charge conductorWeight
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) H]
  have b := mul_le_mul_of_nonneg_right (a.trans (mul_le_mul_of_nonneg_right z
    (pow_nonneg (by linarith [Real.log_natCast_nonneg Q]) _))) (hv x u)
  rw [sum_mul,mul_comm (conductorWeight _ _),mul_assoc ((1+log Q)^_)] at b
  refine le_trans (le_of_eq ?_) b
  apply sum_congr rfl
  intro q _
  split <;> ring
end
end Explicit.Distribution
