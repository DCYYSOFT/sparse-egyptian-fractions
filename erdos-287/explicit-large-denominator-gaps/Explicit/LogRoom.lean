import Explicit.Onset
namespace Explicit
open Real
variable {H M : ℕ}

theorem log_room (h : 10000 ≤ H) (m : onset H ≤ M) :
    1000*(H:ℝ)^10 ≤ log (scale M) := by
  have p : (10000:ℝ) ≤ H := by exact_mod_cast h
  have a : (H:ℝ)^11 ≤ height H :=
    pow_le_pow_right₀ (by linarith) (by nlinarith : 11 ≤ 10000*H^2)
  have b : (1:ℝ) ≤ (H:ℝ)^10 := one_le_pow₀ (by linarith)
  have t := log_le_log (exp_pos _) (onset_lower m).le
  rw [log_exp] at t
  nlinarith [mul_le_mul_of_nonneg_left p (show 0 ≤ (H:ℝ)^10 by positivity)]

theorem log_losses {x L : ℝ} (p : 10000 ≤ x) (a : 1000*x^10 ≤ L) :
    100+x^10+2*x*log 2+x*log L ≤ L/10 := by
  have u : 0 < x := by linarith
  have v : 0 < L := lt_of_lt_of_le (by positivity) a
  have t := log_le_sub_one_of_pos (show 0 < L/(100*x) by positivity)
  rw [log_div v.ne' (by positivity),le_sub_iff_add_le,le_div_iff₀ (by positivity)] at t
  have b : 10000*x^2 ≤ x^10 := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide : 3 ≤ 10))
    nlinarith [mul_le_mul_of_nonneg_right p (sq_nonneg x)]
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < 100*x)) u.le,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le u.le]
end Explicit
