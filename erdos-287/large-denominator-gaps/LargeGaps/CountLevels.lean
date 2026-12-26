import LargeGaps.SplitFour
import LargeGaps.BundleTotal
import Mathlib.Analysis.SpecialFunctions.Log.Base
namespace LargeGaps
open Filter

theorem count_levels (k : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ((levels (N^k)).card:ℝ) ≤ (N:ℝ)^η := by
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let r : ℝ := (k+1)/Real.log 2
  have rp : 0 < r := by unfold r; positivity
  filter_upwards [absorb_log rp (show 0 < η/2 by positivity),eventually_gt_atTop 1] with N h n
  have np : 1 < (N:ℝ) := by exact_mod_cast n
  have p : 0 < (N:ℝ) := by linarith
  have a := Real.natLog_le_logb (N^k) 2
  rw [Real.logb] at a
  push_cast at a
  rw [Real.log_pow] at a
  have u : (Nat.log 2 (N^k):ℝ) + 1 ≤ 1+Real.log ((N:ℝ)^r) := by
    rw [add_comm,Real.log_rpow p]
    apply add_le_add le_rfl
    apply a.trans
    unfold r
    rw [div_mul_eq_mul_div]
    have := Real.log_pos np
    gcongr
    linarith
  rw [levels_card]
  push_cast
  have e := pow_le_pow_left₀ (by positivity) u 4
  apply e.trans
  rw [show 4 = 2*2 by decide,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
  rw [sq,← Real.rpow_add p,add_halves]
end LargeGaps
