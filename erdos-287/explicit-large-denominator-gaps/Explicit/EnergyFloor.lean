import Explicit.ScaleFloor
namespace Explicit.Slice
open Real
noncomputable section
variable {H k : ℕ} (s : Slice (unitLength H) (cutoff H))

theorem d_floor (h : 10000 ≤ H) (l : 1940400 ≤ log H) : 1/(H:ℝ)^3 ≤ s.D := by
  have a : (10000:ℝ) ≤ H := by exact_mod_cast h
  have p : (0:ℝ) < H := by linarith
  have g : 0 < log H := by linarith
  refine le_trans ?_ (s.d_lower l)
  unfold unitLength delta
  field_simp
  nlinarith [log_le_sub_one_of_pos p]

theorem profile_floor (m : 26*k = H) (p : 0 < k) (l : 1940400 ≤ log H) :
    1/(H:ℝ) ≤ (s.profile (by omega) l).beta := by
  have a : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have b := (s.profile (by omega) l).large m p l
  rw [div_le_iff₀ a]
  rw [show (H:ℝ) = 26*k by exact_mod_cast m.symm]
  linarith

theorem log_floor (h : 10000 ≤ H) (l : 1940400 ≤ log H) :
    exp (-((H:ℝ)^5)) ≤ s.D^H * (1/(H:ℝ))^2 * 0.999999999999999999 := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have p : (0:ℝ) < H := by linarith
  have a := pow_le_pow_left₀ (by positivity) (s.d_floor h l) H
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a (sq_nonneg _)) (by norm_num))
  refine le_trans (b := (1/(H:ℝ)^3)^H*(1/(H:ℝ))^2 * (1/(H:ℝ))) ?_
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ p).mpr (by linarith)) (by positivity))
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,one_div,one_div,log_inv,log_inv,log_pow]
  push_cast
  have b := log_le_sub_one_of_pos p
  have c : 10*(H:ℝ)^2 ≤ (H:ℝ)^5 := by
    rw [show (H:ℝ)^5 = (H:ℝ)^3*H^2 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by norm_num) r 3])
      (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left b p.le]
end
end Explicit.Slice
