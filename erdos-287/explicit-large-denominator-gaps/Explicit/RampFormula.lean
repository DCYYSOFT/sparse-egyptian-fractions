import Explicit.MixKernel
namespace Explicit.Mark
open Real Smoothing intervalIntegral
open scoped ContDiff
noncomputable section
variable {j : ℕ} {s x : ℝ}

theorem ramp_formula (p : 0 < j) (h : eps < s) (x : ℝ) :
    ramp j s x = (∫ t in x..s, mix j s t) - x*slopeMass j s x := by
  have b : Continuous (mix j s) := (bump_diff _ _ _).continuous
  have c := (kernel_diff p h).continuous
  let f := fun t => mix j s t - x*kernel j s t
  have a : Continuous f := b.sub (continuous_const.mul c)
  have r := a.max (continuous_const (y := (0:ℝ)))
  rw [slopeMass,← integral_const_mul,← integral_sub (b.intervalIntegrable _ _)
    ((show Continuous (fun t => x*kernel j s t) from continuous_const.mul c).intervalIntegrable _ _)]
  have e : ramp j s x = ∫ t in s-eps..s, max (f t) 0 := by
    apply integral_congr
    intro t _
    dsimp only
    rw [mul_max_of_nonneg _ _ (mix_pos p s t),mul_zero]
    unfold f kernel
    congr 1
    ring
  rw [e]
  have v : (∫ t in x..s-eps, max (f t) 0) = 0 := by
    trans ∫ _t in x..s-eps, (0:ℝ)
    · apply integral_congr
      intro t i
      rcases le_or_gt t (s-eps) with z|z
      · simp [f,kernel,mix_left p z]
      have y : t ≤ x := le_of_not_gt fun j => (not_le_of_gt (max_lt j z)) i.2
      apply max_eq_right
      unfold f kernel
      have t0 : 0 < t := by linarith
      rw [show x*(mix j s t/t) = (x/t)*mix j s t by ring]
      exact sub_nonpos.mpr (le_mul_of_one_le_left (mix_pos p s t) ((one_le_div t0).mpr y))
    simp
  have w := integral_add_adjacent_intervals (r.intervalIntegrable x (s-eps))
    (r.intervalIntegrable (s-eps) s) (μ := MeasureTheory.volume)
  rw [v,zero_add] at w
  rw [w]
  apply integral_congr
  intro t i
  apply max_eq_left
  rcases le_or_gt t (s-eps) with z|z
  · simp [f,kernel,mix_left p z]
  rcases le_or_gt x t with y|y
  · unfold f kernel
    rw [show x*(mix j s t/t) = (x/t)*mix j s t by ring]
    exact sub_nonneg.mpr (mul_le_of_le_one_left (mix_pos p s t) ((div_le_one (by linarith : 0 < t)).mpr y))
  have u : s ≤ t := le_of_not_gt fun j => (not_le_of_gt (lt_min y j)) i.1
  simp [f,kernel,mix_right p u]
end
end Explicit.Mark
