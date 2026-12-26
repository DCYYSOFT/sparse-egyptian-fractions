import LargeGaps.BlockMean
namespace LargeGaps.PrimitiveChar
open Finset Filter ArithmeticFunction
noncomputable section

def energy (I : Finset PrimitiveChar) (a b : ℕ) (z : ℕ → ℂ) :=
  ∑ x ∈ I, ‖∑ n ∈ Ioc a b, z n*x.val n‖^2

theorem energy_split (I : Finset PrimitiveChar) (N : ℕ) (z : ℕ → ℂ) :
    energy I 0 (2*N) z ≤ 2*energy I 0 N z + 2*energy I N (2*N) z := by
  unfold energy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_Ioc_consecutive _ (Nat.zero_le N) (by omega : N ≤ 2*N)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith [sq_nonneg (‖∑ n ∈ Ioc 0 N, z n*x.val n‖ - ‖∑ n ∈ Ioc N (2*N), z n*x.val n‖)]

theorem psi_prefix (N : ℕ) (p : 0 < N) :
    (∑ n ∈ Ioc 0 N, vonMangoldt n) ≤ 16*(N:ℝ) := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (t := range (N+1))
    (fun n m => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp m).2)) (fun _ _ _ => vonMangoldt_nonneg))
  apply (Chebyshev.sum_range_vonMangoldt_le (N+1)).trans
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  push_cast
  have k : (1:ℝ) ≤ N := by exact_mod_cast p
  nlinarith

theorem energy_trivial {I : Finset PrimitiveChar} {R : ℕ} (h : ∀ x ∈ I, x.q ≤ R)
    {N : ℕ} (p : 0 < N) {z : ℕ → ℂ} (u : ∀ n ∈ Ioc 0 N, ‖z n‖ ≤ vonMangoldt n) :
    energy I 0 N z ≤ (R:ℝ)^2 * (16*N)^2 := by
  have e (x : PrimitiveChar) (_ : x ∈ I) :
      ‖∑ n ∈ Ioc 0 N, z n*x.val n‖^2 ≤ (16*(N:ℝ))^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    apply le_trans _ (psi_prefix N p)
    apply sum_le_sum
    intro n m
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (x.bound _)).trans (u n m)
  apply (sum_le_sum e).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count h) (sq_nonneg _)
end
end LargeGaps.PrimitiveChar
