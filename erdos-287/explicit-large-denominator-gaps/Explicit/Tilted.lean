import Explicit.TotalLine
namespace Explicit.Smoothing
open Real
open scoped ContDiff
noncomputable section
variable {a r x : ℝ} {n j : ℕ}
def tilted (a r : ℝ) (n : ℕ) (x : ℝ) :=
  exp x * (safeDecay a n x * step (a*(r/2)) (a*r) n x)

theorem tilted_diff (u : 0 < a) (p : 0 < n) (r : ℝ) :
    ContDiff ℝ ∞ (tilted a r n) :=
  contDiff_exp.mul ((safe_diff u p).mul (step_diff _ _ _))

theorem tilted_support (u : 0 < a) (v : 1 ≤ r) (p : 0 < n) (b : a*r ≤ 1)
    (x : ℝ) (m : 1 < |x|) : tilted a r n x = 0 := by
  unfold tilted
  rcases lt_abs.mp m with h|h
  · rw [step_zero (by nlinarith : a*(r/2)<a*r) p (by linarith : a*r ≤ x),mul_zero,mul_zero]
  · rw [safe_zero u p (by nlinarith : x ≤ -(a/2)),zero_mul,mul_zero]

theorem tilted_bound (u : 0 < a) (v : 1 ≤ r) (p : 0 < n) (t : j ≤ n) (m : |x| ≤ 1) :
    |iteratedDeriv j (tilted a r n) x| ≤ 6*(1+(10*n/a + 4*n/(a*r-a*(r/2))))^j := by
  have h : a*(r/2) < a*r := by nlinarith
  have b (i : ℕ) (hi : i ≤ j) :
      |iteratedDeriv i (fun y => safeDecay a n y * step (a*(r/2)) (a*r) n y) x| ≤
      2*(10*n/a + 4*n/(a*r-a*(r/2)))^i := by
    have z := product_deriv (safe_diff u p).contDiffAt (step_diff _ _ _).contDiffAt
      (fun k hk => safe_bound u p (hk.trans (hi.trans t)) x)
      (fun k hk => (step_deriv h p (hk.trans (hi.trans t)) x).trans_eq (one_mul _).symm)
    rwa [mul_one] at z
  have g (i : ℕ) (_ : i ≤ j) : |iteratedDeriv i exp x| ≤ 3*(1:ℝ)^i := by
    have e := iteratedDeriv_exp_const_mul i 1
    simp only [one_mul,one_pow] at e
    rw [e,one_pow,mul_one,abs_of_pos (exp_pos _)]
    exact (exp_le_exp.mpr (abs_le.mp m).2).trans exp_one_lt_three.le
  have z := product_deriv contDiff_exp.contDiffAt
    ((safe_diff u p).mul (step_diff _ _ _)).contDiffAt g b
  norm_num only [show (3:ℝ)*2 = 6 by norm_num] at z
  exact z
end
end Explicit.Smoothing
