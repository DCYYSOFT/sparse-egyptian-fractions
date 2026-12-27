import Explicit.Preserved
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
namespace Explicit.Smoothing
open Real intervalIntegral
open scoped ContDiff
noncomputable section
def average (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := (∫ y in x..x+d, f y)/d
variable {f : ℝ → ℝ} {d : ℝ}

theorem avg_deriv (h : Continuous f) (d x : ℝ) :
    HasDerivAt (average d f) ((f (x+d)-f x)/d) x := by
  let F := fun z => ∫ y in (0:ℝ)..z, f y
  have r (z : ℝ) : HasDerivAt F (f z) z := integral_hasDerivAt_right
    (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  have g : average d f = fun z => (F (z+d) - F z)/d := by
    funext z
    have a := integral_add_adjacent_intervals (h.intervalIntegrable (0:ℝ) z)
      (h.intervalIntegrable z (z+d)) (μ := MeasureTheory.volume)
    unfold F average
    rw [← a,add_sub_cancel_left]
  rw [g]
  simpa only [Function.comp_def,mul_one,Pi.sub_apply] using
    (((r (x+d)).comp x ((hasDerivAt_id' x).add_const d)).sub (r x)).div_const d

theorem avg_diff (h : ContDiff ℝ ∞ f) (d : ℝ) : ContDiff ℝ ∞ (average d f) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (avg_deriv h.continuous d x).differentiableAt,?_⟩
  rw [show deriv (average d f) = fun x => (f (x+d)-f x)/d from
    funext fun x => (avg_deriv h.continuous d x).deriv]
  fun_prop
end
end Explicit.Smoothing
