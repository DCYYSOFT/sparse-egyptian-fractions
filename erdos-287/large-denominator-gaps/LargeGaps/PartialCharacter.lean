import LargeGaps.CharBlocks
namespace LargeGaps
open Finset
noncomputable section

theorem char_abel {a b q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (ne : χ ≠ 1)
    (f : ℕ → ℂ) (v : ℕ → ℝ) (p : 0 < b)
    (h : ∀ k ∈ Ico 1 b, ‖f (k+1)-f k‖ ≤ v (k+1)-v k) :
    ‖∑ n ∈ Ioc a b, f n * χ (n:ZMod q)‖ ≤ (‖f 1‖+v b-v 1)*(2*q) := by
  have eq : ∑ n ∈ Ioc a b, f n * χ (n:ZMod q) =
      f 1 * ∑ n ∈ Ioc a b, χ (n:ZMod q) +
        ∑ k ∈ Ico 1 b, (f (k+1)-f k) * ∑ n ∈ Ioc (max a k) b, χ (n:ZMod q) := by
    have u (k : ℕ) : Ioc (max a k) b = (Ioc a b).filter fun n => k < n := by
      ext n; simp only [mem_filter,mem_Ioc]; omega
    simp_rw [u,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm (s := Ico 1 b),← sum_add_distrib]
    apply sum_congr rfl
    intro n m
    have k := mem_Ioc.mp m
    rw [← sum_filter,show (Ico 1 b).filter (fun i => i < n) = Ico 1 n by
      ext i; simp only [mem_filter,mem_Ico]; omega,← sum_mul,sum_Ico_sub f (by omega : 1 ≤ n)]
    ring
  rw [eq,add_sub_assoc,← sum_Ico_sub v p,add_mul,sum_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (char_interval ne _ _) (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k m
  rw [norm_mul]
  exact mul_le_mul (h k m) (char_interval ne _ _) (norm_nonneg _) ((norm_nonneg _).trans (h k m))
end
end LargeGaps
