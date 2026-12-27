import Explicit.ForcedCycles
namespace Explicit.Design
open Real Distribution
open Explicit.Oscillation
noncomputable section
variable {H M k p q : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem osc_relative (m : onset H ≤ M) (b : (q:ℝ) ≤ exp (log (scale M)/10^70)) :
    10^100*(q:ℝ)^2*(3*(scale M:ℝ)^(1-tinyPower/2)) ≤ (D.energy m l).K := by
  have h := D.large
  let N := scale M
  have y := D.relative_all m l _ (by simp : (D.energy m l).K ∈ _)
  have n : (0:ℝ) < N := scale_pos h m
  have a : (10:ℝ)^100*3 ≤ exp (Distribution.Z N) := by
    linarith only [Products.room h m,add_one_le_exp (Distribution.Z N)]
  have z : exp (Distribution.Z N)*exp (log N/10^70)^2*(N:ℝ)^(1-tinyPower/2) ≤
      N*exp (-Distribution.Z N/10) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul n.ne' (by positivity),
      log_pow,log_exp,log_exp,log_exp,log_rpow n,tinyPower]
    push_cast
    unfold N
    linarith only [level_room h m,Z_lower h m]
  have g := mul_le_mul_of_nonneg_right (mul_le_mul a
    (pow_le_pow_left₀ (Nat.cast_nonneg q) b 2) (by positivity) (exp_pos _).le)
    (by positivity : 0 ≤ (N:ℝ)^(1-tinyPower/2))
  have t := relative_cost h m y
  have o : 1 ≤ (1+log N)^(8*H) := one_le_pow₀ (by linarith [log_natCast_nonneg N])
  have u : 0 ≤ (N:ℝ)*exp (-Distribution.Z N/10) := by positivity
  unfold N at *
  linarith only [g,z,t,u,mul_le_mul_of_nonneg_right o u]
end
end Explicit.Design
