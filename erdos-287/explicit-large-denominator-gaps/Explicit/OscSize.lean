import Explicit.OscCaps
namespace Explicit.Oscillation
open Real
theorem osc_size {N A R : ℕ} (n : 1 ≤ N) (a : 0 < A)
    (c : 2*((A*R:ℕ):ℝ) ≤ (N:ℝ)^(2*delta+2*(tinyPower/2))) :
    R*⌊(N:ℝ)^reach⌋₊^4 ≤ N^2 := by
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have p : 0 < (N:ℝ) := by linarith
  have r : (R:ℝ) ≤ (N:ℝ)^(2*delta+2*(tinyPower/2)) :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left R a)).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans c)
  have t := mul_le_mul r (pow_le_pow_left₀ (by positivity)
    (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^reach)) 4) (by positivity) (by positivity)
  rw [← rpow_mul_natCast (by positivity),← rpow_add p] at t
  have e := t.trans (rpow_le_rpow_of_exponent_le np
    (by norm_num [delta,tinyPower,reach] : 2*delta+2*(tinyPower/2)+reach*(4:ℕ) ≤ (2:ℝ)))
  norm_num at e
  exact_mod_cast e
end Explicit.Oscillation
