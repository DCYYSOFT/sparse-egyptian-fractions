import LargeGaps.Laplace
namespace LargeGaps
open MeasureTheory Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

def damping (r : ι → ℝ) := ∏ i, Real.exp (-2*r i)

theorem damping_integrable (ι : Type*) [Fintype ι] : Integrable damping (orthant ι) := by
  by_contra h
  have u := integral_undef h
  suffices (∫ r, damping r ∂orthant ι) ≠ 0 from this u
  unfold damping orthant
  rw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) (fun _ r => Real.exp (-2*r))]
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
  norm_num

theorem laplace_bound {x y : ι → ℂ} (hx : ∀ i, (x i).re = 1) (hy : ∀ i, (y i).re = 1)
    (r : ι → ℝ) :
    ‖laplace x r * laplace y r‖ ≤ (∏ i, (‖x i‖^2*‖y i‖^2)) * damping r := by
  unfold laplace damping
  rw [← prod_mul_distrib,norm_prod,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [mul_mul_mul_comm,norm_mul,norm_mul,norm_neg,norm_neg,← Complex.exp_add,
    Complex.norm_exp,Complex.add_re,Complex.mul_re,Complex.mul_re,Complex.neg_re,
    Complex.neg_re,hx,hy,Complex.ofReal_re,Complex.ofReal_im]
  have e : -1*r i - (-x i).im*0 + (-1*r i - (-y i).im*0) = -2*r i := by ring
  rw [e]
  have a := Complex.re_le_norm (x i)
  have b := Complex.re_le_norm (y i)
  rw [hx] at a
  rw [hy] at b
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_self_pow₀ a (by decide))
    (le_self_pow₀ b (by decide)) (norm_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
end
end LargeGaps
