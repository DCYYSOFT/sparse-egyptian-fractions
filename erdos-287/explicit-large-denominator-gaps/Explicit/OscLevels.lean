import Explicit.OscRoom
import Explicit.EffectiveBundle
namespace Explicit.Oscillation
open Real Distribution LargeGaps
noncomputable section
variable {H M : ℕ}
set_option maxHeartbeats 800000
theorem osc_log (h : 10000 ≤ H) (m : onset H ≤ M) :
    (1+log (scale M))^8 ≤ (scale M:ℝ)^(tinyPower/2) := by
  have v : (10000:ℝ) ≤ H := by exact_mod_cast h
  have t := Design.log_ten h m
  have a : (1:ℝ) ≤ scale M := by exact_mod_cast (show 1 ≤ scale M by
    have := (onset_room h m).1;omega)
  refine (log_absorb h m le_rfl (j := 8) ?_).trans
    ((absorb h m).trans (rpow_le_rpow_of_exponent_le a (by norm_num [tinyPower])))
  push_cast; exact (by linarith : (8:ℝ) ≤ H).trans (le_self_pow₀ (by linarith) (by decide : 80 ≠ 0))

theorem osc_levels (h : 10000 ≤ H) (m : onset H ≤ M) :
    ((levels (scale M ^ 4)).card:ℝ) ≤ (scale M:ℝ)^(tinyPower/2) := by
  let N := scale M
  have t : 10 ≤ log N := Design.log_ten h m
  have a := Real.natLog_le_logb (N^4) 2
  rw [logb] at a
  push_cast at a
  rw [log_pow] at a
  norm_num at a
  have v : (Nat.log 2 (N^4):ℝ)+1 ≤ (1+log N)^2 := by
    have b := (le_div_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)).mp a
    nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (N^4)))]
  rw [levels_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  refine (pow_le_pow_left₀ (by positivity) v 4).trans ?_
  rw [← pow_mul]
  exact osc_log h m

theorem osc_reach_log (h : 10000 ≤ H) (m : onset H ≤ M) :
    (1+log ((scale M:ℝ)^reach))^2 ≤ (scale M:ℝ)^tinyPower := by
  have y := Design.log_ten h m
  have a : (1:ℝ) ≤ scale M := by exact_mod_cast (show 1 ≤ scale M by
    have := (onset_room h m).1;omega)
  rw [log_rpow (scale_pos h m)]
  refine le_trans ?_ ((osc_log h m).trans
    (rpow_le_rpow_of_exponent_le a (by norm_num [tinyPower])))
  apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ 1+log (scale M)) (by decide : 2 ≤ 8))
  have := reach_pos
  have p : 0 < log (scale M) := by linarith
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (mul_le_of_le_one_left (by linarith) reach_lt.le)) _
end
end Explicit.Oscillation
