import Explicit.KernelCost
import Explicit.SlopeBounds
namespace Explicit.Mark
open Real Smoothing
open scoped ContDiff
noncomputable section
variable {j n : ℕ} {s c : ℝ}

theorem slope_cost (p : 0 < j) (v : n ≤ j) (u : 1/101 ≤ s-eps) (x : ℝ) :
    |iteratedDeriv n (slopeMass j s) x| ≤ 101*(10^27*j)^n := by
  have a : eps < s := by linarith
  cases n with
  | zero =>
    obtain ⟨q,r⟩ := slope_range p a x
    rw [iteratedDeriv_zero,pow_zero,mul_one,abs_of_nonneg q]
    exact r.trans ((div_le_iff₀ (by linarith : 0 < s-eps)).mpr (by linarith))
  | succ n =>
    rw [iteratedDeriv_succ',show deriv (slopeMass j s) = -kernel j s from
      funext fun t => (slope_deriv p a t).deriv,iteratedDeriv_neg,abs_neg,pow_succ',
      ← mul_assoc]
    have g : (1:ℝ) ≤ j := by exact_mod_cast p
    exact (kernel_cost p (by omega : n ≤ j) u x).trans (mul_le_mul (by linarith)
      (pow_le_pow_left₀ (by positivity) (by linarith) n) (by positivity) (by positivity))

theorem scaled_cost (p : 0 < j) (v : n ≤ j) (u : 1/101 ≤ s-eps)
    (a : 0 < c) (b : c ≤ 10^70) (x : ℝ) :
    |iteratedDeriv n (fun t => slopeMass j s (c*t)/101) x| ≤ (10^97*j)^n := by
  rw [iteratedDeriv_div_const,iteratedDeriv_comp_const_mul
    ((slope_smooth p (by linarith : eps < s)).of_le (by simp)),abs_div,abs_mul,
    abs_of_pos (pow_pos a n),abs_of_pos (by norm_num : (0:ℝ) < 101)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (slope_cost p v u _)
    (pow_pos a _).le) (by norm_num : (0:ℝ) ≤ 101)).trans ?_
  rw [mul_left_comm, mul_div_cancel_left₀ _ (by norm_num : (101:ℝ) ≠ 0),← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by
    linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) j)]) _
end
end Explicit.Mark
