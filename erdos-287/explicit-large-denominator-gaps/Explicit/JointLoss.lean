import Explicit.SoftMatrix
namespace Explicit.Lattice.Rays
open Mark Finset
noncomputable section
variable {m j : ℕ}
theorem cost_nonneg (i : Entry) (j m d : ℕ) (y : Fin d → ℕ) :
    0 ≤ cost i j m d y := by
  have t (f : SeqR) : 0 ≤ penalty m f d y := by
    unfold penalty fourth
    rw [show delta f d y*delta f d y*delta f d y*delta f d y = (delta f d y)^4 by ring]
    exact mul_nonneg (tiny_pos _ _) (by positivity)
  exact add_nonneg (t _) (t _)

theorem joint_loss (v : 0 < j) (q : Fine m) (i k : Entry) :
    |m*expect m (restrict m (joint i k j m))-m*expect m (joint i k j m)| ≤ 1/10^56 := by
  have e : |expect m (restrict m (joint i k j m))-expect m (joint i k j m)| ≤
      expect m (fun d y => 25*(cost i j m d y+cost k j m d y)) := by
    apply expect_compare
    intro d y _ t
    unfold restrict
    split
    · rw [sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (cost_nonneg _ _ _ _ _) (cost_nonneg _ _ _ _ _))
    next h =>
      rw [zero_sub,abs_neg,joint,abs_le]
      have a := row_sq q t i j h
      have b := row_sq q t k j h
      constructor <;> nlinarith [sq_nonneg (row i j m d y-row k j m d y),
        sq_nonneg (row i j m d y+row k j m d y)]
  rw [expect_mul,expect_add] at e
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans ?_
  linarith only [cost_bound v q i,cost_bound v q k]
end
end Explicit.Lattice.Rays
