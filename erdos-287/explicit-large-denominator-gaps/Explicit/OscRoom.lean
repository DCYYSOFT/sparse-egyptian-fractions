import Explicit.Oscillation
namespace Explicit.Oscillation
open Real Distribution
noncomputable section
variable {H M : ℕ}
def reach : ℝ := 0.27143700001
theorem tiny_pos : 0 < tinyPower := by norm_num [tinyPower]
theorem reach_pos : 0 < reach := by norm_num [reach]
theorem reach_lt : reach < 1 := by norm_num [reach]
theorem saving :
    11*reach+1+8*delta+16*tinyPower ≤ 4 ∧
    14*reach+10*delta+16*tinyPower ≤ 4 := by norm_num [reach,delta,tinyPower]

theorem absorb (h : 10000 ≤ H) (m : onset H ≤ M) :
    exp (Z (scale M)/10000) ≤ (scale M:ℝ)^(tinyPower/10000) := by
  rw [rpow_def_of_pos (scale_pos h m),exp_le_exp,tinyPower]
  linarith only [level_room h m,Z_lower h m]

theorem osc_constant (h : 10000 ≤ H) (m : onset H ≤ M) {K : ℝ}
    (a : 0 < K) (b : K ≤ exp ((H:ℝ)^10)) :
    2*(2*(16*((K+K)+(K+K)))^4) ≤ (scale M:ℝ)^tinyPower := by
  have t : log K ≤ (H:ℝ)^10 := (log_le_iff_le_exp a).mpr b
  rw [← log_le_log_iff (by positivity) (by have := scale_pos h m; positivity),
    log_rpow (scale_pos h m),show 2*(2*(16*((K+K)+(K+K)))^4) = 2^26*K^4 by ring,
    log_mul (by positivity) (by positivity),log_pow,log_pow,tinyPower]
  norm_num
  linarith only [t,level_room h m,Z_lower h m,saving_ten h m,log_two_lt_d9]
end
end Explicit.Oscillation
