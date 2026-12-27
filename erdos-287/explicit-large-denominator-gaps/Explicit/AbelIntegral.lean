import Explicit.ProductCost
import Mathlib.NumberTheory.AbelSummation
namespace Explicit.Products
open MeasureTheory
noncomputable section

def totalAt (c : ℕ → ℝ) (x : ℝ) := ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k

theorem abel_integral (c : ℕ → ℝ) {f : ℝ → ℝ} {a b : ℝ} (p : 0 ≤ a) (t : a ≤ b)
    (d : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (v : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - (∫ x in a..b, f x) =
    f b * (totalAt c b-b) - f a * (totalAt c a-a) -
      ∫ x in a..b, deriv f x * (totalAt c x-x) := by
  have u : IntegrableOn (deriv f) (Set.Icc a b) MeasureTheory.volume := v.integrableOn_Icc
  have w : IntervalIntegrable (fun x => deriv f x * totalAt c x) MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t).mpr (integrableOn_mul_sum_Icc c p u)
  have k : IntervalIntegrable (fun x => deriv f x * x) MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t).mpr (v.mul continuousOn_id).integrableOn_Icc
  have r := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (v := fun x : ℝ => x) (u' := deriv f) (v' := fun _ => (1:ℝ))
    (a := a) (b := b) (fun x h => (d x (by rwa [Set.uIcc_of_le t] at h)).hasDerivAt)
    (fun x _ => hasDerivAt_id' x) ((intervalIntegrable_iff_integrableOn_Icc_of_le t).mpr u)
    intervalIntegrable_const
  simp only [mul_one] at r
  rw [sum_mul_eq_sub_sub_integral_mul c p t d u,r]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub w k]
  simp only [intervalIntegral.integral_of_le t,totalAt]
  ring
end
end Explicit.Products
