import Explicit.GradientSize
import Explicit.SlopeFlat
namespace Explicit.Mark.RampData
open Real MeasureTheory Set Filter
noncomputable section
variable {j : ℕ} (r s : RampData)
theorem grad_flat (p : 0 < j) (h : r.stretch = 1) {x : ℝ} (u : x ≤ r.edge-eps) :
    1/r.edge ≤ r.gradient j x := by
  rw [gradient,h,one_mul,one_mul]
  exact slope_flat p r.valid u

theorem energy_lower (p : 0 < j) (a : r.stretch = 1) (b : s.stretch = 1)
    (t : s.edge ≤ r.edge) :
    (s.edge-eps)*(1/r.edge*(1/s.edge)) ≤ pairEnergy j r s := by
  have h : 0 < s.edge-eps := sub_pos.mpr s.valid
  let I := Ioc (0:ℝ) (s.edge-eps)
  have u : I ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
  have e : (∫ _x in I, 1/r.edge*(1/s.edge)) = (s.edge-eps)*(1/r.edge*(1/s.edge)) := by
    rw [show I = Ioc (0:ℝ) (s.edge-eps) from rfl,← intervalIntegral.integral_of_le h.le,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  rw [← e]
  refine le_trans ?_ (setIntegral_mono_set (r.product_int s p)
    (Eventually.of_forall fun x => mul_nonneg (r.gradient_bound p x).1 (s.gradient_bound p x).1)
    (Eventually.of_forall fun _ => @u _))
  refine setIntegral_mono_on (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((r.product_int s p).mono_set u) measurableSet_Ioc ?_
  intro x i
  exact mul_le_mul (r.grad_flat p a (i.2.trans (sub_le_sub t le_rfl)))
    (s.grad_flat p b i.2) (one_div_nonneg.mpr (eps_pos.trans s.valid).le) (r.gradient_bound p x).1
end
end Explicit.Mark.RampData
