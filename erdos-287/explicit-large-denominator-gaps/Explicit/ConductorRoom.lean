import Explicit.P2
namespace Explicit.Distribution
open Real
noncomputable section
variable {H M : ℕ}
theorem power_room (h : 10000 ≤ H) (m : onset H ≤ M) :
    (H:ℝ)^100 ≤ log (scale M) ^ (1/1000:ℝ) := by
  have a : (10000:ℝ) ≤ H := by exact_mod_cast h
  have b : (H:ℝ)^(100*1000) ≤ log (scale M) :=
    (pow_le_pow_right₀ (by linarith) (by nlinarith : 100*1000 ≤ 9999*H^2)).trans
      (onset_power h m)
  have v := rpow_le_rpow (by positivity) b (by norm_num : (0:ℝ) ≤ 1/1000)
  rw [pow_mul,← rpow_natCast_mul (by positivity : 0 ≤ (H:ℝ)^100)] at v
  norm_num at v
  exact v

theorem Z_room (h : 10000 ≤ H) (m : onset H ≤ M) :
    (H:ℝ)^100 ≤ Z (scale M) ∧ (H:ℝ)^100 * Z (scale M) ≤ Y (scale M) := by
  have a := Design.log_ten h m
  have w := power_room h m
  unfold Y Z
  refine ⟨w.trans (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)),?_⟩
  refine (mul_le_mul_of_nonneg_right w (rpow_nonneg (by linarith : 0 ≤ log (scale M)) _)).trans ?_
  rw [← rpow_add (by linarith : 0 < log (scale M))]
  exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

set_option maxRecDepth 8192 in
theorem log_room (h : 10000 ≤ H) (m : onset H ≤ M) :
    (H:ℝ)^90 * log (1+log (scale M)) ≤ Z (scale M) ^ (1/10:ℝ) := by
  have a := Design.log_ten h m
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have w := power_room h m
  have t : 1000*(H:ℝ)^90 ≤ (H:ℝ)^100 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (by decide : 91 ≤ 100))
    rw [show 91 = 90+1 from rfl,pow_succ _ 90,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have y := log_le_rpow_div (by linarith : 0 ≤ 1+log (scale M)) (by norm_num : (0:ℝ)<1/1000)
  have u : 1+log (scale M) ≤ log (scale M)^2 := by nlinarith only [a]
  have v := rpow_le_rpow (by linarith) u (by norm_num : (0:ℝ) ≤ 1/1000)
  refine (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (H:ℝ)^90)).trans ?_
  rw [show ∀ x z : ℝ, x * (z / (1/1000)) = 1000*x*z by intros;ring]
  refine (mul_le_mul (t.trans w) v (rpow_nonneg (by linarith) _) (by positivity)).trans ?_
  rw [← rpow_natCast_mul (by linarith : 0 ≤ log (scale M)),← rpow_add (by linarith : 0 < log (scale M)),
    Z,← rpow_mul (by linarith : 0 ≤ log (scale M))]
  exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
end
end Explicit.Distribution
