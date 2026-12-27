import Explicit.P1
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.BorelCaratheodory
namespace Explicit.Distribution
open Complex Metric
noncomputable section
variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

theorem log_branch (h : 0 < R) (d : DifferentiableOn ℂ f (ball c R))
    (v : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g c = 0 ∧ (∀ z ∈ ball c R, HasDerivAt g (logDeriv f z) z) ∧
      ∀ z ∈ ball c R, ‖f z‖ = Real.exp (g z).re * ‖f c‖ := by
  have t : DifferentiableOn ℂ (logDeriv f) (ball c R) :=
    (d.deriv isOpen_ball).div d v
  obtain ⟨g,u,w⟩ := t.isExactOn_ball.with_val_at c 0
  refine ⟨g,u,w,?_⟩
  let F := fun z => f z * exp (-g z)
  have a (z) (m : z ∈ ball c R) : HasDerivAt F 0 z := by
    have b := (d.differentiableAt (isOpen_ball.mem_nhds m)).hasDerivAt.mul
      (w z m).neg.cexp
    have e : deriv f z * exp (-g z) + f z * (exp (-g z) * -logDeriv f z) = 0 := by
      rw [logDeriv_apply]
      have := v z m
      field_simp
      ring
    rw [Pi.neg_apply,e] at b
    exact b
  intro z m
  have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    (fun x l => (a x l).differentiableAt.differentiableWithinAt)
    (fun x l => (a x l).deriv) m (mem_ball_self h)
  have r := congrArg norm eq
  simp only [F,u,neg_zero,exp_zero,mul_one,norm_mul,norm_exp,neg_re,Real.exp_neg] at r
  rw [← r]
  field_simp
end
end Explicit.Distribution
