import Explicit.WeightInsert
namespace Explicit.Distribution
open Real
noncomputable section
variable {H M R j : ℕ}

theorem Z_lower (h : 10000 ≤ H) (m : onset H ≤ M) :
    10000 ≤ Z (scale M) := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  exact r.trans ((le_self_pow₀ (by linarith) (by decide : 100 ≠ 0)).trans (Z_room h m).1)

theorem light_log (h : 10000 ≤ H) (m : onset H ≤ M) :
    (H:ℝ)^90 * log (1+log (scale M)) ≤ Z (scale M) := by
  refine (log_room h m).trans ?_
  exact Real.rpow_le_self_of_one_le (by linarith [Z_lower h m]) (by norm_num)

theorem log_absorb (h : 10000 ≤ H) (m : onset H ≤ M)
    (q : R ≤ scale M) (v : (j:ℝ) ≤ (H:ℝ)^80) :
    (1+log R)^j ≤ exp (Z (scale M)/10000) := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have e : log R ≤ log (scale M) := by
    by_cases t : R = 0
    · simpa [t] using log_natCast_nonneg (scale M)
    exact log_le_log (by positivity) (by exact_mod_cast q)
  have g : 0 < 1+log R := by linarith [log_natCast_nonneg R]
  rw [← log_le_iff_le_exp (by positivity),log_pow,le_div_iff₀ (by norm_num),mul_right_comm]
  have a : (j:ℝ)*10000 ≤ (H:ℝ)^90 := by
    refine (mul_le_mul v r (by norm_num) (by positivity)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  exact (mul_le_mul a (log_le_log g (by linarith)) (log_nonneg
    (by linarith [log_natCast_nonneg R])) (by positivity)).trans (light_log h m)

theorem weight_absorb (h : 10000 ≤ H) (m : onset H ≤ M) (q : R ≤ scale M) :
    (1+log R)^((100*H)^4+1) ≤ exp (Z (scale M)/10000) := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  apply log_absorb h m q
  push_cast
  have a : 100*(H:ℝ) ≤ (H:ℝ)^2 := by nlinarith
  have b := pow_le_pow_left₀ (by positivity) a 4
  rw [← pow_mul] at b
  have c : (100*(H:ℝ))^4 + 1 ≤ (H:ℝ)^9 := by
    rw [show 9=8+1 by decide,pow_succ _ 8]
    norm_num at b
    have t : 1 ≤ (H:ℝ)^8 := one_le_pow₀ (by linarith)
    linarith only [b,t,mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (H:ℝ)^8)]
  exact c.trans (pow_le_pow_right₀ (by linarith) (by decide))
end
end Explicit.Distribution
