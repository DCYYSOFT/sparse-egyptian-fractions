import Explicit.GradientShift
namespace Explicit.Mark.RampData
open Real MeasureTheory Filter
noncomputable section
variable {j : ℕ} {t : ℝ} (r : RampData)

theorem shift_mass (p : 0 < j) (u : r.stretch = 1) (v : 0 ≤ t) :
    (∫ x in Set.Ioi (0:ℝ), r.shiftGrad j t x) ≤ 101*t := by
  let f := fun x => r.shape j x - r.shape j (x+t)
  have g (x) : HasDerivAt f (-r.shiftGrad j t x) x := by
    have d := (r.grad_deriv p x).sub ((r.grad_deriv p (x+t)).comp x ((hasDerivAt_id' x).add_const t))
    simp only [Function.comp_def,mul_one] at d
    unfold shiftGrad
    convert d using 1
    ring
  have b : Tendsto f atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop r.edge] with x h
    unfold f shape
    rw [u,one_mul,one_mul,ramp_empty r.valid h,ramp_empty r.valid
      (show r.edge ≤ x+t by linarith),sub_zero]
  have s := integral_Ioi_of_hasDerivAt_of_nonpos
    (g 0).continuousAt.continuousWithinAt (g' := fun x => -r.shiftGrad j t x)
    (fun x _ => g x) (fun x _ => neg_nonpos.mpr (r.shift_bound p u v x).1) b
  rw [integral_neg,zero_sub,neg_inj] at s
  rw [s]
  simp only [f,shape,u,one_mul,zero_add]
  simpa only [zero_sub,abs_neg,abs_of_nonneg v] using ramp_one_sided p r.lower 0 t

def shiftEnergy (j : ℕ) (t : ℝ) :=
  ∫ x in Set.Ioi (0:ℝ), r.shiftGrad j t x ^ 2

theorem shift_energy (p : 0 < j) (u : r.stretch = 1) (v : 0 ≤ t) :
    r.shiftEnergy j t ≤ 10^30*t^2 := by
  have b := (r.shift_int p u v).const_mul (10^27*t)
  have w (x : ℝ) : ‖r.shiftGrad j t x ^ 2‖ ≤ 10^27*t*r.shiftGrad j t x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul_of_nonneg_right (r.shift_bound p u v x).2 (r.shift_bound p u v x).1
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le b (Eventually.of_forall w)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (r.shift_mass p u v) (by positivity : 0 ≤ 10^27*t)).trans
    (by nlinarith [sq_nonneg t])
end
end Explicit.Mark.RampData
