import Explicit.MovingAverage
import Explicit.Domain
namespace Explicit.Design
open Real Geometry Sieve
noncomputable section
variable {k H p : ℕ} (D : Design k H p)
def margin := D.width / 10^50

theorem margin_room : 0 < D.margin ∧ 4*D.margin < D.width ∧
    0 < D.start-D.margin ∧ D.stop+D.margin < 1 := by
  have w := (exp_pos _).trans D.endpoints.1
  have r : 10000000 ≤ D.sizeFactor := by
    have t : (1:ℝ) ≤ D.P := by exact_mod_cast D.P_pos
    exact (K_lower D.large).trans (le_mul_of_one_le_right (by positivity) t)
  have s : D.stop < 1/2 := by rw [stop,div_lt_iff₀ D.size_pos]; linarith
  have v := D.endpoints.2.1
  have y := D.endpoints.2.2.1
  unfold margin
  refine ⟨by positivity,by linarith,by linarith,by linarith⟩

theorem margin_cost : 3^12*(9*(2*(48/D.margin)^12)) ≤ exp ((H:ℝ)^10) := by
  have h : (10000:ℝ) ≤ H := by exact_mod_cast D.large
  have p := D.margin_room.1
  have e := log_le_log (exp_pos _) D.endpoints.1.le
  rw [log_exp] at e
  have w := (exp_pos _).trans D.endpoints.1
  have u := le_self_pow₀ (by linarith : (1:ℝ) ≤ H) (by decide : 5 ≠ 0)
  have q : (H:ℝ)^10 = ((H:ℝ)^5)^2 := by rw [← pow_mul]
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_div (by norm_num) p.ne',margin,log_div w.ne' (by positivity),log_pow,q]
  push_cast
  nlinarith only [e,u,h,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 10000) (h.trans u)]
end
end Explicit.Design
