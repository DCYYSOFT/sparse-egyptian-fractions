import Explicit.ParameterSize
import Explicit.Scale
namespace Explicit
open Real
variable {H M : ℕ}
theorem labels_pos : 0 < labels := Nat.pow_pos (by decide : 0 < (2:ℕ))
theorem dim_ten : 10000 ≤ dimension := by
  have p : 2^10 ≤ labels := Nat.pow_le_pow_right (by decide) (by decide : 10 ≤ 2800000)
  unfold dimension
  omega

theorem dim_log : 1940400 ≤ log dimension := by
  have p : log labels ≤ log dimension := log_le_log (by exact_mod_cast labels_pos)
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left labels (by decide : 0 < 26)))
  have a : log labels = (2800000:ℝ)*log 2 := by
    unfold labels
    rw [Nat.cast_pow,log_pow]
    push_cast
    rfl
  rw [a] at p
  linarith [log_two_gt_d9]

theorem onset_lower (m : onset H ≤ M) : exp (height H - 2) < scale M := by
  have a : exp (height H) ≤ M := (Nat.le_ceil _).trans (Nat.cast_le.mpr m)
  have c : 0.368 * M ≤ (scale M:ℝ) := Nat.le_ceil _
  rw [exp_sub,div_lt_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp 2,exp_pos (height H)]

theorem height_six (h : 10000 ≤ H) : (H:ℝ)^6 + 2 ≤ height H := by
  have p : (10000:ℝ) ≤ H := by exact_mod_cast h
  have a : (H:ℝ)^7 ≤ height H :=
    pow_le_pow_right₀ (by linarith) (by nlinarith : 7 ≤ 10000*H^2)
  have b : (1:ℝ) ≤ (H:ℝ)^6 := one_le_pow₀ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left p (show 0 ≤ (H:ℝ)^6 by positivity)]

theorem onset_room (h : 10000 ≤ H) (m : onset H ≤ M) :
    120000000 ≤ scale M ∧ exp ((H:ℝ)^5) < scale M := by
  have t := (exp_le_exp.mpr (show (H:ℝ)^6 ≤ height H - 2 by linarith [height_six h])).trans_lt
    (onset_lower m)
  have p : (10000:ℝ) ≤ H := by exact_mod_cast h
  constructor
  · have v := pow_le_pow_left₀ (by norm_num) p 6
    have a : (120000000:ℝ) ≤ scale M := by linarith [add_one_le_exp ((H:ℝ)^6)]
    exact_mod_cast a
  · exact (exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) (by decide : 5 ≤ 6))).trans_lt t
end Explicit
