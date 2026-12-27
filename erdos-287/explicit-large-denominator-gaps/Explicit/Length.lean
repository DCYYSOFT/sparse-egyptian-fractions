import Explicit.Energy
namespace Explicit
open Real
noncomputable section
def cutoff (H : ℕ) := exp (0.99990 * log H)
theorem delta_pos : 0 < delta := by unfold delta;norm_num
variable {H : ℕ}

theorem cutoff_low (l : 1940400 ≤ log H) : 1000000 ≤ cutoff H := by
  unfold cutoff
  linarith [add_one_le_exp (0.99990 * log H)]

theorem cutoff_high (p : 0 < H) (l : 1940400 ≤ log H) :
    10^84 * cutoff H ≤ (H:ℝ) := by
  have a : (10:ℝ)^84 ≤ exp 194 := by
    rw [show (194:ℝ) = ↑(194:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show 2.718 ≤ exp 1 by linarith [exp_one_gt_d9]) 194)
  have h : (0:ℝ) < H := by exact_mod_cast p
  unfold cutoff
  refine (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans ?_
  rw [← exp_add,← le_log_iff_exp_le h]
  linarith

theorem cutoff_log (l : 1940400 ≤ log H) :
    0.99989*log H ≤ log (1+cutoff H/2) := by
  have p : 0 < cutoff H := exp_pos _
  refine le_trans ?_ (log_le_log (by positivity : 0 < cutoff H/2) (by linarith))
  rw [log_div p.ne' (by norm_num),cutoff,log_exp]
  linarith [log_two_lt_d9]

theorem unit_pos (p : 0 < H) (l : 1940400 ≤ log H) : 0 < unitLength H := by
  unfold unitLength
  have g : 0 < log H := by linarith
  have := delta_pos
  positivity

theorem unit_id (p : 0 < H) (l : 1940400 ≤ log H) :
    (H:ℝ)*unitLength H*log H = 0.999*delta := by
  unfold unitLength
  have g : 0 < log H := by linarith
  field_simp

theorem small_coordinate (p : 0 < H) (l : 1940400 ≤ log H) :
    unitLength H*cutoff H ≤ 1/10^84 := by
  have v := unit_pos p l
  have b := mul_le_mul_of_nonneg_left (cutoff_high p l) v.le
  have r := unit_id p l
  unfold delta at r
  have c : (H:ℝ)*unitLength H ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ (H:ℝ)*unitLength H by positivity)]
  linarith
end
end Explicit
