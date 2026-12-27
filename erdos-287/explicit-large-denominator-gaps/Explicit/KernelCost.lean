import Explicit.MixCost
namespace Explicit.Mark
open Real Smoothing
open scoped ContDiff
noncomputable section
variable {j n : ℕ} {s : ℝ}

theorem kernel_cost (p : 0 < j) (v : n ≤ j) (u : 1/101 ≤ s-eps) (x : ℝ) :
    |iteratedDeriv n (kernel j s) x| ≤ 10^27*(10^26*j)^n := by
  have a : 0 < s-eps := by linarith
  have b : ContDiff ℝ ∞ (mix j s) := bump_diff _ _ _
  have c := safe_diff a p
  have d : ContDiff ℝ ∞ (fun t => safeDecay (s-eps) j (t-(s-eps))) := by fun_prop
  rw [kernel_eq p (by linarith),iteratedDeriv_div_const,abs_div,abs_of_pos a]
  have g (i) (w : i ≤ n) :
      |iteratedDeriv i (fun t => safeDecay (s-eps) j (t-(s-eps))) x| ≤
        2*(10*j/(s-eps))^i := by
    rw [iteratedDeriv_comp_sub_const]
    exact safe_bound a p (w.trans v) _
  have t := product_deriv b.contDiffAt d.contDiffAt (fun i w => mix_cost p (w.trans v) s x) g
  refine (div_le_div_of_nonneg_right t a.le).trans ?_
  rw [mul_div_right_comm]
  have z : 10*(j:ℝ)/(s-eps) ≤ 1010*j := (div_le_iff₀ a).mpr (by
    linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) j)])
  exact mul_le_mul ((div_le_iff₀ a).mpr (by linarith))
    (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j]) n)
    (by positivity) (by positivity)
end
end Explicit.Mark
