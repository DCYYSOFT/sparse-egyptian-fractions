import Explicit.ConductorBound
import LargeGaps.OrthogonalAP
namespace Explicit.Distribution
open Real LargeGaps
noncomputable section
variable {H M q : ℕ}
def Y (N : ℕ) := (log N)^(1/3:ℝ)
def Z (N : ℕ) := (log N)^(1/5:ℝ)
def boxWidth (N : ℕ) := 1/(10^10*Y N)
def p1 (q : ℕ) := 1/(10^15*(q:ℝ)^3)

theorem onset_power (h : 10000 ≤ H) (m : onset H ≤ M) :
    (H:ℝ)^(9999*H^2) ≤ log (scale M) := by
  have a : (10000:ℝ) ≤ H := by exact_mod_cast h
  have g : (H:ℝ)^(9999*H^2+1) ≤ height H :=
    pow_le_pow_right₀ (by linarith) (by nlinarith : 9999*H^2+1 ≤ 10000*H^2)
  have e := log_le_log (exp_pos _) (onset_lower m).le
  rw [log_exp] at e
  rw [pow_succ] at g
  have c : 1 ≤ (H:ℝ)^(9999*H^2) := one_le_pow₀ (by linarith)
  nlinarith

theorem smooth_room (h : 10000 ≤ H) (m : onset H ≤ M) (s : q ≤ (H^2)^(H^2)) :
    10^5*(q:ℝ)^3 < Y (scale M) := by
  have a : (10000:ℝ) ≤ H := by exact_mod_cast h
  have t : (q:ℝ) ≤ (H:ℝ)^(2*H^2) := by rw [pow_mul];exact_mod_cast s
  have e : (H:ℝ)^((2+2*H^2*3)*3) ≤ log (scale M) :=
    (pow_le_pow_right₀ (by linarith) (by nlinarith : (2+2*H^2*3)*3 ≤ 9999*H^2)).trans
      (onset_power h m)
  have v := rpow_le_rpow (by positivity) e (show (0:ℝ) ≤ 1/3 by norm_num)
  rw [pow_mul,← rpow_natCast_mul (by positivity : 0 ≤ (H:ℝ)^(2+2*H^2*3))] at v
  norm_num at v
  refine lt_of_lt_of_le ?_ v
  rw [pow_add,pow_mul _ (2*H^2)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t 3)
    (by norm_num : (0:ℝ) ≤ 10^5)).trans_lt (mul_lt_mul_of_pos_right (by nlinarith) (by positivity))

theorem box_excludes_smooth (h : 10000 ≤ H) (m : onset H ≤ M) (u : 0 < q)
    (s : q ≤ (H^2)^(H^2)) : boxWidth (scale M) < p1 q := by
  have v := smooth_room h m s
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
end
end Explicit.Distribution
