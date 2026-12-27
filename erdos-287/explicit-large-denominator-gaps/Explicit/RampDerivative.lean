import Explicit.RampFormula
namespace Explicit.Mark
open Real Smoothing intervalIntegral
open scoped ContDiff
noncomputable section
variable {j : ℕ} {s : ℝ}

theorem ramp_derivative (p : 0 < j) (h : eps < s) (x : ℝ) :
    HasDerivAt (ramp j s) (-slopeMass j s x) x := by
  have b : Continuous (mix j s) := (bump_diff _ _ _).continuous
  have d : HasDerivAt (fun z => ∫ t in z..s, mix j s t) (-mix j s x) x :=
    integral_hasDerivAt_left (b.intervalIntegrable _ _)
      (b.stronglyMeasurableAtFilter _ _) b.continuousAt
  rw [show ramp j s = _ from funext (ramp_formula p h)]
  have y : x * kernel j s x = mix j s x := by
    by_cases t : x = 0
    · rw [t,zero_mul,mix_left p (by linarith : 0 ≤ s-eps)]
    rw [kernel,mul_div_cancel₀ _ t]
  convert d.sub ((hasDerivAt_id' x).mul (slope_deriv p h x)) using 1
  simp only [mul_neg,one_mul,y]
  ring

theorem ramp_smooth (p : 0 < j) (h : eps < s) : ContDiff ℝ ∞ (ramp j s) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (ramp_derivative p h x).differentiableAt,?_⟩
  rw [show deriv (ramp j s) = -slopeMass j s from funext fun x => (ramp_derivative p h x).deriv]
  exact (slope_smooth p h).neg
end
end Explicit.Mark
