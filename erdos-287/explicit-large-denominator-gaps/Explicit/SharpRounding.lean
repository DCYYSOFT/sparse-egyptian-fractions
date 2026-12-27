import Explicit.RelativeCost
import Explicit.ProductRoom
namespace Explicit.Distribution
open Real
noncomputable section
variable {H M : ℕ}

theorem sharp_rounding (h : 10000 ≤ H) (m : onset H ≤ M) {W r : ℝ}
    (v : exp (-((H:ℝ)^10)) ≤ W * (log (scale M))^H / scale M) (b : r ≤ 0.98) :
    10^100*(2*((scale M:ℝ)^r * (1+log (scale M))^(2*H))) ≤ W := by
  let N := scale M
  have y := Design.log_ten h m
  have u : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ scale M by have := (onset_room h m).1;omega)
  have d : (10:ℝ)^100 ≤ exp (Z N) := by linarith only [Products.room h m,add_one_le_exp (Z N)]
  have j : 10^100*(N:ℝ)^r ≤ N*exp (-Z N/10) := by
    refine (mul_le_mul d (rpow_le_rpow_of_exponent_le u b) (by positivity) (exp_pos _).le).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (exp_pos _).ne' (by positivity),
      log_mul (scale_pos h m).ne' (exp_pos _).ne',log_exp,log_exp,log_rpow (scale_pos h m)]
    linarith only [level_room h m,Z_lower h m]
  have t : 1 ≤ 1+log N := by linarith [log_natCast_nonneg N]
  have z := pow_le_pow_right₀ t (by omega : 2*H ≤ 8*H)
  refine le_trans ?_ (relative_cost h m v)
  have k := mul_le_mul z j (by positivity) (by positivity)
  have e : 0 ≤ (1+log N)^(8*H)*(N*exp (-Z N/10)) := by positivity
  unfold N at *
  linarith only [k,e]
end
end Explicit.Distribution
