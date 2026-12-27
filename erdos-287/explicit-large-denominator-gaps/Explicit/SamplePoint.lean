import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic
namespace Explicit.SieveBound
open MeasureTheory Set
noncomputable section
variable {f d g : ℝ → ℝ} {x δ : ℝ}
theorem sample (p : 0 < δ) (c : Continuous f) (e : Continuous d) (k : Continuous g)
    (a : ∀ y, HasDerivAt f (d y) y) (b : ∀ y, -d y ≤ g y) (n : ∀ y, 0 ≤ g y) :
    f x ≤ δ⁻¹ * (∫ y in x..x+δ, f y) + ∫ y in x..x+δ, g y := by
  have l : x ≤ x+δ := by linarith
  let A := ∫ y in x..x+δ, g y
  have w (t : ℝ) (v : t ∈ Icc x (x+δ)) : f x - A ≤ f t := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) v.1
      (e.neg.intervalIntegrable x t) (k.intervalIntegrable x t) (fun y _ => b y)
    have u : (∫ y in x..t, g y) ≤ A := intervalIntegral.integral_mono_interval
      le_rfl v.1 v.2 (Filter.Eventually.of_forall n) (k.intervalIntegrable _ _)
    simp only [Pi.neg_apply] at h
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => a y) (e.intervalIntegrable _ _)] at h
    linarith
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) l
    (intervalIntegrable_const (c := f x - A)) (c.intervalIntegrable _ _) w
  rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at h
  rw [← sub_le_iff_le_add,inv_mul_eq_div,le_div_iff₀ p,mul_comm]
  exact h
end
end Explicit.SieveBound
