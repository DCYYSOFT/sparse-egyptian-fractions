import Explicit.ShortChoice
namespace Explicit.Design
open Geometry Real Finset Mark Products Distribution
noncomputable section
variable {k H p M n : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

include l in
theorem short_point (m : onset H ≤ M) (g : n ∈ D.grid (scale M)) (b : Label k)
    {x : ℝ} (r : eps < x) :
    |D.shortAt (scale M) b x n| ≤ exp (log (scale M)/10^76) := by
  have u : 0 < D.reduced n b := strip_positive _ _
  have v : (1:ℝ) ≤ H := by exact_mod_cast D.dim_pos
  refine (sieve_abs (Nat.mul_pos (by decide : 0 < 1000) D.dim_pos) r u _).trans
    ((omega_room D.large l m u (D.reduced_log m (mem_filter.mp g).1 b)).trans ?_)
  apply exp_le_exp.mpr
  exact div_le_div_of_nonneg_left (D.log_pos_scale m).le (by positivity)
    (le_mul_of_one_le_right (by positivity) v)

theorem factor_point (m : onset H ≤ M) (g : n ∈ D.grid (scale M)) (b : Label k)
    (w : ShortChoice) : |w.factor (scale M) (D.F n b)| ≤ 8 := by
  unfold ShortChoice.factor
  split
  · norm_num
  · exact D.grid_marks m g b _

include l in
theorem test_point (m : onset H ≤ M) (g : n ∈ D.grid (scale M)) (b : Label k)
    (w : ShortChoice) :
    |w.test D (scale M) b n| ≤ 8*exp (log (scale M)/10^76)^2 := by
  have v := (supported w.j).1
  have r : eps < w.left := by
    unfold ShortChoice.left
    split
    · exact v
    exact v.trans_le (supported w.j).2.1
  rw [ShortChoice.test,abs_mul,abs_mul,sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul (D.factor_point m g b w) (D.short_point l m g b r)
    (abs_nonneg _) (by norm_num)) (D.short_point l m g b v) (abs_nonneg _) (by positivity)
end
end Explicit.Design
