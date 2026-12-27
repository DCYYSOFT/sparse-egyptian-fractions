import Explicit.AttachedEnergy
namespace Explicit.Mark.RampData
open Real MeasureTheory
noncomputable section
variable {j : ℕ} (r s : RampData)
theorem gradient_one (p : 0 < j) :
    (∫ x in Set.Ioi (0:ℝ), r.gradient j x) = 1 := by
  rw [← integral_Ici_eq_integral_Ioi,r.gradient_mass p,shape,mul_zero,ramp_zero p]

theorem gradient_int (p : 0 < j) :
    IntegrableOn (r.gradient j) (Set.Ioi (0:ℝ)) := by
  by_contra h
  exact one_ne_zero ((r.gradient_one p).symm.trans (integral_undef h))

theorem gradient_bound (p : 0 < j) (x : ℝ) :
    0 ≤ r.gradient j x ∧ r.gradient j x ≤ r.stretch/(r.edge-eps) := by
  have t := slope_range p r.valid (r.stretch*x)
  exact ⟨mul_nonneg r.pos.le t.1,(mul_le_mul_of_nonneg_left t.2 r.pos.le).trans_eq
    (by ring)⟩

theorem grad_cont (p : 0 < j) : Continuous (r.gradient j) := by
  have t := (slope_smooth p r.valid).continuous
  unfold gradient
  fun_prop

theorem product_int (p : 0 < j) :
    IntegrableOn (fun x => r.gradient j x * s.gradient j x) (Set.Ioi (0:ℝ)) := by
  refine ((s.gradient_int p).const_mul (r.stretch/(r.edge-eps))).mono'
    ((r.grad_cont p).mul (s.grad_cont p)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (r.gradient_bound p _).1 (s.gradient_bound p _).1)]
  exact mul_le_mul_of_nonneg_right (r.gradient_bound p x).2 (s.gradient_bound p x).1

theorem pair_range (p : 0 < j) :
    0 ≤ pairEnergy j r s ∧ pairEnergy j r s ≤ r.stretch/(r.edge-eps) := by
  refine ⟨integral_nonneg fun x => mul_nonneg (r.gradient_bound p x).1 (s.gradient_bound p x).1,?_⟩
  refine (integral_mono (r.product_int s p) ((s.gradient_int p).const_mul (r.stretch/(r.edge-eps)))
    (fun x => mul_le_mul_of_nonneg_right (r.gradient_bound p x).2 (s.gradient_bound p x).1)).trans_eq ?_
  rw [integral_const_mul,s.gradient_one p,mul_one]
end
end Explicit.Mark.RampData
