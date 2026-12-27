import Explicit.RepeatSum
namespace Explicit.Mark
open Real Smoothing MeasureTheory
noncomputable section
variable {j : ℕ} {s x y : ℝ}

theorem mix_mass (p : 0 < j) (s : ℝ) : ∫ t in s-eps..s, mix j s t = 1 := by
  have t := bump_integral p (half_pos eps_pos) (s-eps)
  rw [show s-eps+2*(eps/2) = s by ring] at t
  exact t

theorem mix_pos (p : 0 < j) (s t : ℝ) : 0 ≤ mix j s t :=
  (bump_range p (half_pos eps_pos) _ _).1

theorem ramp_int (j : ℕ) (h : eps < s) (x : ℝ) :
    IntervalIntegrable (fun t => mix j s t * max (1-x/t) 0) MeasureTheory.volume (s-eps) s := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by linarith [eps_pos])]
  have m : Continuous (mix j s) := (bump_diff _ _ _).continuous
  have a : ContinuousOn (fun t : ℝ => x/t) (Set.Icc (s-eps) s) :=
    continuousOn_const.div continuousOn_id (fun t i => (show 0 < t by linarith [i.1]).ne')
  fun_prop

theorem ramp_range (p : 0 < j) (h : eps < s) (a : 0 ≤ x) :
    0 ≤ ramp j s x ∧ ramp j s x ≤ 1 := by
  have e : s-eps ≤ s := by linarith [eps_pos]
  constructor
  · exact intervalIntegral.integral_nonneg e fun t _ => mul_nonneg (mix_pos p s t) (le_max_right _ _)
  · refine (intervalIntegral.integral_mono_on e (ramp_int j h x)
      ((show Continuous (mix j s) from (bump_diff _ _ _).continuous).intervalIntegrable _ _) ?_).trans_eq
        (mix_mass p s)
    intro t i
    exact mul_le_of_le_one_right (mix_pos p s t) (max_le
      (sub_le_self _ (div_nonneg a (by linarith [i.1]))) zero_le_one)

theorem ramp_one_sided (p : 0 < j) (h : 1/101 ≤ s-eps) (x y : ℝ) :
    ramp j s x - ramp j s y ≤ 101*|x-y| := by
  have v : eps < s := by linarith
  have e : s-eps ≤ s := by linarith [eps_pos]
  have m : Continuous (mix j s) := (bump_diff _ _ _).continuous
  unfold ramp
  rw [← intervalIntegral.integral_sub (ramp_int j v x) (ramp_int j v y)]
  refine (intervalIntegral.integral_mono_on e ((ramp_int j v x).sub (ramp_int j v y))
    ((show Continuous (fun t => mix j s t * (101*|x-y|)) by fun_prop).intervalIntegrable _ _) ?_).trans_eq ?_
  · intro t i
    have g : 0 < t := by linarith [i.1]
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (mix_pos p s t)
    have z : (y-x)/t ≤ 101*|x-y| := by
      rw [div_le_iff₀ g]
      nlinarith [neg_le_abs (x-y),mul_le_mul_of_nonneg_right (h.trans i.1) (abs_nonneg (x-y))]
    rw [sub_div] at z
    have u := le_max_left (1-y/t) 0
    have w := le_max_right (1-y/t) 0
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith [abs_nonneg (x-y)])
  · rw [intervalIntegral.integral_mul_const,mix_mass p,one_mul]
end
end Explicit.Mark
