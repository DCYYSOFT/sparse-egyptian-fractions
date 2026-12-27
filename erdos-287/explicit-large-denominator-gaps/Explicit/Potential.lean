import Mathlib.NumberTheory.Chebyshev
namespace Explicit.Sieve
open Real
noncomputable section

def f (x : ℝ) := 1/(x*log x)
def potential (x : ℝ) := log (log x) - 1/log x

theorem lower_log_difference {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    (y-x)/y ≤ log y - log x := by
  have h := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne'] at h
  rw [sub_div,div_self b.ne']
  linarith

theorem potential_step {x : ℝ} (h : 1 < x) :
    x*(f x - f (x+1)) ≤ potential (x+1)-potential x := by
  have a : 0 < x := by linarith
  have b : 0 < x+1 := by linarith
  have p := log_pos h
  have q := log_pos (show 1 < x+1 by linarith)
  have t := lower_log_difference a b
  have v := lower_log_difference p q
  have g : 1/((x+1)*log (x+1)) ≤ log (log (x+1)) - log (log x) := by
    rw [← div_div]
    exact (div_le_div_of_nonneg_right (by simpa using t) q.le).trans v
  have m : x * (f x - f (x+1)) =
      1/log x - 1/log (x+1) + 1/((x+1)*log (x+1)) := by
    unfold f
    field_simp
    ring
  rw [m,potential,potential]
  linarith

theorem weighted_step {x : ℝ} (h : 1 < x) :
    Chebyshev.theta x * (f x - f (x+1)) ≤ log 4 * (potential (x+1)-potential x) := by
  have a : 0 < x := by linarith
  have t : f (x+1) ≤ f x :=
    one_div_le_one_div_of_le (mul_pos a (log_pos h)) (mul_le_mul (by linarith)
      (log_le_log a (by linarith)) (log_pos h).le (by linarith))
  refine (mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x a.le)
    (sub_nonneg.mpr t)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (potential_step h) (log_nonneg (by norm_num))
end
end Explicit.Sieve
