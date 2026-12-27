import Explicit.ChangeProduct
namespace Explicit.Local
open LargeGaps Finset
noncomputable section
variable {ι : Type*} (s : Finset ι) {e t H : ℝ} (x y : ι → ℂ)

theorem numerator_split (m : (s.card:ℝ) + e = H) (a : 0 ≤ t) (b : t ≤ 1/2)
    (u : e ≤ 1) (c : H*t ≤ 1/2) :
    1 + ∑ i ∈ s, localU e t (x i) (y i) =
    ((1-(H:ℂ)*t)/(1-(e:ℂ)*t)) * (1 + ∑ i ∈ s, rawShift H t (x i) (y i)) := by
  have n : 1-(e:ℂ)*t ≠ 0 := by exact_mod_cast (by nlinarith : 1-e*t ≠ 0)
  have r : 1-(H:ℂ)*t ≠ 0 := by exact_mod_cast (by linarith : 1-H*t ≠ 0)
  let g := (1-(H:ℂ)*t)/(1-(e:ℂ)*t)
  have h (i : ι) : localU e t (x i) (y i) =
      g * rawShift H t (x i) (y i) - t/(1-(e:ℂ)*t) := by
    unfold localU linear g rawShift
    rw [div_mul_div_comm,mul_comm (1-(e:ℂ)*t) _,mul_div_mul_left _ _ r,← sub_div]
    ring
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have w : g = 1-(s.card:ℂ)*(t/(1-(e:ℂ)*t)) := by
    have z : (s.card:ℂ)+e = H := by exact_mod_cast m
    unfold g
    rw [← z]
    field_simp [n]
    ring
  change 1 + (g*_ - _) = g * _
  rw [w]
  ring

theorem correction_split (m : (s.card:ℝ) + e = H) (a : 0 ≤ t) (b : t ≤ 1/2)
    (u : e ≤ 1) (c : H*t ≤ 1/2) (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (hy : ∀ i ∈ s, ‖y i‖ ≤ 1) :
    correction s e t x y =
    ((1-(H:ℂ)*t)/(1-(e:ℂ)*t)/(1-(t:ℂ))^s.card) *
    ((1+∑ i ∈ s, rawShift H t (x i) (y i))/(∏ i ∈ s, (1+shift t (x i) (y i)))) := by
  rw [correction,numerator_split s x y m a b u c,
    prod_congr rfl (fun i hi => shift_eq a b (hx i hi) (hy i hi)),
    prod_mul_distrib,prod_const,mul_div_mul_comm]
end
end Explicit.Local
