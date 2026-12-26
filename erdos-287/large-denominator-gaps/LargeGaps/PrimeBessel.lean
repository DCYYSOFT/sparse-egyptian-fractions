import LargeGaps.PrimeGram
namespace LargeGaps.PrimitiveChar
open Finset Filter
noncomputable section

theorem prime_bessel :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (I : Finset PrimitiveChar) (R : ℕ),
      R^16 ≤ N → (∀ x ∈ I, x.q ≤ R) → ∀ z : ℕ → ℂ,
      (∀ n ∈ Ioc N (2*N), ¬n.Prime → z n = 0) →
      (∀ n ∈ Ioc N (2*N), ‖z n‖ ≤ 2*Real.log N) →
      (∑ x ∈ I, ‖∑ n ∈ Ioc N (2*N), z n*x.val n‖^2) ≤ C*(N:ℝ)^2 := by
  obtain ⟨C,c,g⟩ := prime_gram
  obtain ⟨D,d,s⟩ := odd_total
  refine ⟨4*(C+1)*D,by positivity,?_⟩
  filter_upwards [g,s,eventually_ge_atTop 2] with N gram total hn I R hr h z supp ub
  have l := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have eq (x : PrimitiveChar) :
      ∑ n ∈ Ioc N (2*N), z n*x.val n =
      ∑ n ∈ Ioc N (2*N), (oddWeight N n:ℂ)*z n*x.val n := by
    apply sum_congr rfl
    intro n m
    by_cases p : n.Prime
    · rw [odd_prime hn p (mem_Ioc.mp m).1,Complex.ofReal_one,one_mul]
    · rw [supp n m p,mul_zero]
  simp_rw [eq]
  apply (gram I R hr h z).trans
  have e : (∑ n ∈ Ioc N (2*N), oddWeight N n*‖z n‖^2) ≤
      D*N*(4*Real.log N) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right total (by positivity : 0 ≤ 4*Real.log N))
    rw [mul_assoc,show Real.log N*(4*Real.log N) = (2*Real.log N)^2 by ring,sum_mul]
    exact sum_le_sum fun n m => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (ub n m) 2) (odd_nonneg _ _)
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (C+1)*N/Real.log N)).trans
  exact le_of_eq (by field_simp)
end
end LargeGaps.PrimitiveChar
