import LargeGaps.Tensor
import Mathlib.Analysis.Complex.RealDeriv
namespace LargeGaps
open scoped ContDiff
noncomputable section

structure SmoothLine where
  f : ℝ → ℝ
  compact : HasCompactSupport f
  smooth : ContDiff ℝ ∞ f

namespace SmoothLine
variable (v : SmoothLine)

def tilt (r : ℝ) := Complex.exp (r:ℂ)*(v.f r:ℂ)

theorem compact_tilt : HasCompactSupport v.tilt := by
  have h : HasCompactSupport (fun r => (v.f r:ℂ)) :=
    v.compact.comp_left (show Complex.ofReal 0 = 0 by simp)
  exact h.mul_left (f := fun r : ℝ => Complex.exp (r:ℂ))

theorem smooth_tilt : ContDiff ℝ ∞ v.tilt := by
  have h := v.smooth
  unfold tilt
  exact (Complex.ofRealCLM.contDiff.cexp).mul (Complex.ofRealCLM.contDiff.comp h)

def test : TestLine := v.compact_tilt.toSchwartzMap v.smooth_tilt

theorem test_value (r : ℝ) : weightedValue v.test r = (v.f r:ℂ) := by
  change Complex.exp (-(r:ℂ))*(Complex.exp (r:ℂ)*(v.f r:ℂ)) = _
  rw [← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

theorem test_deriv (r : ℝ) : weightedDeriv v.test r = (↑(deriv v.f r):ℂ) := by
  have h := ((v.smooth.differentiable (by simp)) r).hasDerivAt.ofReal_comp
  have d := ((Complex.ofRealCLM.hasDerivAt).cexp).mul h
  change Complex.exp (-(r:ℂ)) * (deriv v.tilt r - v.tilt r) = _
  unfold tilt
  erw [d.deriv]
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,add_sub_cancel_left]
  rw [← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]
end SmoothLine
end
end LargeGaps
