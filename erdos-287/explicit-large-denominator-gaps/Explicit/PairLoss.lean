import Explicit.Normalization
namespace Explicit.Weights
open Finset
noncomputable section

theorem young8 (x y z : ℝ) (h : |z| ≤ 8) :
    |z*x*y| ≤ 4*(10^21*x^2+(1/10^21)*y^2) := by
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg _))
    (abs_nonneg _)).trans ?_
  have a := sq_nonneg (10^21*|x|-|y|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at a
  linarith

theorem pair_loss (W : Weights ℕ) {K : ℝ} (p : 0 < K) (X Y A B : ℕ → ℝ)
    (t : ∀ n ∈ W.space, |X n-Y n| ≤ 4*(10^21*A n+(1/10^21)*B n))
    (a : W.raw A/K ≤ 4/10^37) (b : W.raw B/K ≤ 300000) :
    |W.raw X/K-W.raw Y/K| ≤ 3/10^15 := by
  have g : |W.raw X-W.raw Y| ≤ 4*(10^21*W.raw A+(1/10^21)*W.raw B) := by
    unfold raw
    rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n u => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (W.nn n u)]
    exact (mul_le_mul_of_nonneg_left (t n u) (W.nn n u)).trans_eq (by ring)
  rw [← sub_div,abs_div,abs_of_pos p]
  refine (div_le_div_of_nonneg_right g p.le).trans ?_
  rw [mul_div_assoc,add_div,mul_div_assoc,mul_div_assoc]
  linarith
end
end Explicit.Weights
