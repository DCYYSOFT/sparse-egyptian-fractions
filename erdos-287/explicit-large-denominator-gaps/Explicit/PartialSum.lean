import Explicit.Potential
namespace Explicit.Sieve
open Real Finset Chebyshev
noncomputable section

theorem theta_step (n : ℕ) :
    theta (n+1:ℝ) = theta n + if (n+1).Prime then log (n+1:ℝ) else 0 := by
  rw [← Nat.cast_add_one]
  simp only [theta,Nat.floor_natCast,sum_filter,sum_Ioc_succ_top (Nat.zero_le n)]

def recip (m n : ℕ) := ∑ p ∈ Ioc m n with p.Prime, 1/(p:ℝ)

theorem recip_step {m n : ℕ} (hm : 2 ≤ m) (h : m ≤ n) :
    recip m (n+1) = recip m n + (theta (n+1:ℝ)-theta n)*f (n+1:ℝ) := by
  have p : 1 < (n:ℝ)+1 := by exact_mod_cast (show 1 < n+1 by omega)
  simp only [recip,sum_filter,sum_Ioc_succ_top h,Nat.cast_add_one,theta_step,add_sub_cancel_left]
  split
  · unfold f
    have q := log_pos p
    field_simp
  · simp

theorem partial_bound {m n : ℕ} (hm : 2 ≤ m) (h : m ≤ n) :
    recip m n ≤ theta n * f n + log 4 * (potential n - potential m) := by
  induction n, h using Nat.le_induction with
  | base =>
    have a : 1 < (m:ℝ) := by exact_mod_cast hm
    have b : 0 ≤ f m := by unfold f; have := log_pos a; positivity
    simpa [recip] using mul_nonneg (theta_nonneg m) b
  | succ n h ih =>
    have a : 1 < (n:ℝ) := by exact_mod_cast (hm.trans h)
    rw [recip_step hm h,Nat.cast_add_one]
    linarith only [ih,weighted_step a]

theorem reciprocal_interval {m n : ℕ} (hm : 2 ≤ m) (h : m ≤ n) :
    recip m n ≤ log 4 * (log (log n) - log (log m) + 1/log m) := by
  have a : 1 < (n:ℝ) := by exact_mod_cast (hm.trans h)
  have p := log_pos a
  have t : theta n * f n ≤ log 4 / log n := by
    refine (mul_le_mul_of_nonneg_right (theta_le_log4_mul_x (by positivity : (0:ℝ) ≤ n))
      (show 0 ≤ f n by unfold f; positivity)).trans ?_
    unfold f
    have g : (0:ℝ) < n := by linarith
    field_simp
    exact le_rfl
  refine (partial_bound hm h).trans ?_
  unfold potential
  rw [div_eq_mul_one_div (log 4)] at t
  linarith
end
end Explicit.Sieve
