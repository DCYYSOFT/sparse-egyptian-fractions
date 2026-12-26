import LargeGaps.LogSize
namespace LargeGaps
open Filter
noncomputable section
set_option exponentiation.threshold 400

theorem switch_upper :
    ∀ᶠ X : ℕ in atTop, switchAt X ^ 4 ≤ X ∧ (logSize (switchAt X))^6 ≤ logSize X := by
  have l := Real.tendsto_log_atTop.comp logSize_limit
  have u := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [logSize_limit.eventually (small_log_pow 6 162),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (small_log_pow 320 4),
    l.eventually (eventually_ge_atTop (1+Real.log 2)),u.eventually (eventually_ge_atTop 1)]
    with X h k p q
  change 1 ≤ Real.log X at q
  change 1+Real.log 2 ≤ Real.log (logSize X) at p
  change (4*Real.log X)^320 ≤ (X:ℝ) at k
  have a := logSize_one X
  let Y := ⌈logSize X⌉₊
  have t : (Y:ℝ) ≤ 2*logSize X := by
    have z : (Y:ℝ) < logSize X+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have yp : 0 < (Y:ℝ) := lt_of_lt_of_le (by linarith : 0 < logSize X) (Nat.le_ceil _)
  constructor
  · change (Y^80)^4 ≤ X
    rw [← pow_mul]
    have z : (Y:ℝ)^320 ≤ X := (pow_le_pow_left₀ yp.le
      (t.trans (by unfold logSize; linarith : 2*logSize X ≤ 4*Real.log X)) _).trans k
    exact_mod_cast z
  have g := Real.log_le_log yp t
  rw [Real.log_mul (by norm_num) (by linarith : logSize X ≠ 0)] at g
  apply le_trans _ h
  apply pow_le_pow_left₀ (zero_le_one.trans (logSize_one _))
  change 1+Real.log (↑(Y^80:ℕ)) ≤ 162*Real.log (logSize X)
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]

theorem joint_low {R X : ℕ} (rp : 0 < R) (r : R^100 ≤ X) (t : switchAt X ^ 4 ≤ X) :
    (R^18*R^18)^2 ≤ X ∧ (switchAt X*R^4)^2 ≤ X := by
  constructor
  · rw [← pow_add,← pow_mul]
    exact (Nat.pow_le_pow_right rp (by decide : (18+18)*2 ≤ 100)).trans r
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
    rw [← pow_mul,mul_pow,← pow_mul,sq X]
    exact Nat.mul_le_mul t ((Nat.pow_le_pow_right rp (by decide : 4*(2*2) ≤ 100)).trans r)
end
end LargeGaps
