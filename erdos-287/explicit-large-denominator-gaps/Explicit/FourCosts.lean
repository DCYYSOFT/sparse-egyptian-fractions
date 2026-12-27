import Explicit.LongRange
namespace Explicit.Distribution.LongRange
open Real
noncomputable section
variable {N A B R : ℕ} (s : LongRange N A B R)
include s

theorem left_pos : (0:ℝ) < A := (exp_pos _).trans_le s.left
theorem right_pos : (0:ℝ) < B := (exp_pos _).trans_le s.right
theorem log_prod : log A + log B ≤ log N + Z N/100 := by
  rw [← log_mul s.left_pos.ne' s.right_pos.ne']
  exact (log_le_iff_le_exp (mul_pos s.left_pos s.right_pos)).mpr s.total
theorem log_left (z : 0 ≤ Z N) : log A ≤ log N - 9*Z N := by
  linarith [s.log_prod,(le_log_iff_exp_le s.right_pos).mpr s.right]
theorem log_right (z : 0 ≤ Z N) : log B ≤ log N - 9*Z N := by
  linarith [s.log_prod,(le_log_iff_exp_le s.left_pos).mpr s.left]
theorem root_prod : √((A:ℝ)*B) ≤ exp (log N/2 + Z N/200) := by
  rw [root_exp (mul_pos s.left_pos s.right_pos),exp_le_exp,
    log_mul s.left_pos.ne' s.right_pos.ne']
  linarith only [s.log_prod]
theorem four (z : 0 ≤ Z N) :
    √((A:ℝ)*B)/R + √A + √B + R ≤ 4 * exp (log N/2 - 99*Z N/100) := by
  let W := exp (log N/2 - 99*Z N/100)
  have i : √((A:ℝ)*B)/R ≤ W := by
    rw [div_le_iff₀ ((exp_pos _).trans_le s.low)]
    refine s.root_prod.trans (le_trans ?_ (mul_le_mul_of_nonneg_left s.low (exp_pos _).le))
    rw [← exp_add,exp_le_exp]
    linarith
  have j : √A ≤ W := by
    rw [root_exp s.left_pos]
    exact exp_le_exp.mpr (by linarith [s.log_left z])
  have k : √B ≤ W := by
    rw [root_exp s.right_pos]
    exact exp_le_exp.mpr (by linarith [s.log_right z])
  have t : (R:ℝ) ≤ W := s.high.trans (exp_le_exp.mpr (by linarith))
  change _ ≤ 4*W
  linarith only [i,j,k,t]
end
end Explicit.Distribution.LongRange
