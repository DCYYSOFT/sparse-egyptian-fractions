import Explicit.SharpVaughan
namespace Explicit.Distribution
open Real Finset LargeGaps
noncomputable section
variable {H M N R : ℕ}

def maxLevel (N : ℕ) := ⌊(N:ℝ)^(0.4999999:ℝ)⌋₊
def switch (N : ℕ) := ⌊exp (10*Z N)⌋₊

theorem level_room (h : 10000 ≤ H) (m : onset H ≤ M) :
    10^10*Z (scale M) ≤ log (scale M) := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have a : (10:ℝ)^10 ≤ (H:ℝ)^100 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (by decide : 10 ≤ 100))
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have g := Design.log_ten h m
  refine (mul_le_mul_of_nonneg_right a (by linarith [Z_lower h m] :
    0 ≤ Z (scale M))).trans ((Z_room h m).2.trans ?_)
  exact rpow_le_self_of_one_le (by linarith) (by norm_num : (1:ℝ)/3 ≤ 1)

theorem level_exp (h : 10000 ≤ H) (m : onset H ≤ M) (u : R ≤ maxLevel (scale M)) :
    (R:ℝ) ≤ exp (log (scale M)/2 - 100*Z (scale M)) := by
  have t : (0:ℝ) < scale M := by linarith [exp_pos ((H:ℝ)^5),(onset_room h m).2]
  have v := (Nat.cast_le.mpr u).trans (Nat.floor_le
    (by positivity : 0 ≤ (scale M:ℝ)^(0.4999999:ℝ)))
  rw [rpow_def_of_pos t] at v
  exact v.trans (exp_le_exp.mpr (by linarith [level_room h m,Z_lower h m]))

theorem level_square (h : 10000 ≤ H) (m : onset H ≤ M) (u : R ≤ maxLevel (scale M)) :
    (R:ℝ)^2 ≤ scale M * exp (-200*Z (scale M)) := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (level_exp h m u) 2).trans_eq ?_
  rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(log (scale M)/2-100*Z (scale M)) =
    log (scale M) + -200*Z (scale M) by push_cast;ring,exp_add,exp_log
    (by linarith [exp_pos ((H:ℝ)^5),(onset_room h m).2] : (0:ℝ) < scale M)]

theorem level_le (h : 10000 ≤ H) (m : onset H ≤ M) (u : R ≤ maxLevel (scale M)) :
    R^2 ≤ scale M := by
  have t := (level_square h m u).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith [Z_lower h m])))
  exact_mod_cast t
end
end Explicit.Distribution
