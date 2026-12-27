import Explicit.SieveMain
namespace Explicit.Sieve
open Real
theorem error_power {H : ℕ} (h : 10000 ≤ H) :
    3 * (2*(H:ℝ)^5)^(10*H) + H < (H:ℝ)^(52*H) * (exp (-4*H)/2) := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have u : (1:ℝ) ≤ H := by linarith
  have m : 0 < H := by omega
  have n : (2*(H:ℝ)^5)^(10*H) ≤ (H:ℝ)^(51*H) := by
    rw [pow_mul,pow_mul,mul_pow,← pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [show 5*10 = 50 by decide,pow_succ (H:ℝ) 50,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b : exp 4 ≤ 81 := by
    rw [show (4:ℝ) = ↑(4:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 4).trans (by norm_num)
  have f : 10 ≤ (H:ℝ)*exp (-4) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    linarith
  have v : 10 ≤ ((H:ℝ)*exp (-4))^H :=
    f.trans (le_self_pow₀ (by linarith) m.ne')
  have q : (H:ℝ) ≤ (H:ℝ)^(51*H) := le_self_pow₀ u (by omega)
  rw [show 52*H = 51*H+H by omega,pow_add,mul_comm (-4:ℝ),exp_nat_mul]
  rw [mul_pow] at v
  linarith [mul_le_mul_of_nonneg_left v (pow_nonneg (Nat.cast_nonneg H) (51*H))]
end Explicit.Sieve
