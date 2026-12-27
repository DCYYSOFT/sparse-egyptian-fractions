import Explicit.Harmonic
namespace Explicit.Sieve
open Real Finset Chebyshev
noncomputable section

def primeLogs (n : ℕ) := ∑ q ∈ Ioc 0 n with q.Prime, log q/q

theorem prime_log_step {x : ℝ} (a : 0 < x) :
    theta x/x - theta x/(x+1) ≤ log 4 * (log (x+1)-log x) := by
  have b := lower_log_difference a (show 0 < x+1 by positivity)
  rw [add_sub_cancel_left] at b
  have t : theta x/x-theta x/(x+1) = theta x/x*(1/(x+1)) := by field_simp;ring
  rw [t]
  exact mul_le_mul ((div_le_iff₀ a).mpr (theta_le_log4_mul_x a.le)) b
    (by positivity) (log_nonneg (by norm_num))

theorem prime_logs_bound {n : ℕ} (p : 1 ≤ n) :
    primeLogs n ≤ theta n/n + log 4 * log n := by
  induction n,p using Nat.le_induction with
  | base =>
    simp [primeLogs,theta,sum_filter]
  | succ n h ih =>
    have e : primeLogs (n+1) = primeLogs n + (theta (n+1:ℝ)-theta n)/(n+1:ℝ) := by
      simp only [primeLogs,sum_filter,sum_Ioc_succ_top (Nat.zero_le n),theta_step,
        Nat.cast_add_one,add_sub_cancel_left]
      split <;> simp
    rw [e,Nat.cast_add_one,sub_div]
    linarith only [ih,prime_log_step (by exact_mod_cast h : 0 < (n:ℝ))]

theorem prime_logs_cap {n : ℕ} (p : 1 ≤ n) :
    primeLogs n ≤ 2*(1+log n) := by
  have v : (0:ℝ) < n := by exact_mod_cast p
  have e := (div_le_iff₀ v).mpr (theta_le_log4_mul_x v.le)
  linarith only [prime_logs_bound p,e,four_bound,
    mul_le_mul_of_nonneg_right four_bound (log_natCast_nonneg n),log_natCast_nonneg n]
end
end Explicit.Sieve
