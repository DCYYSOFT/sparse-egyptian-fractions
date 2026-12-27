import Explicit.EnergyClose
namespace Explicit.Mark.RampData
open Real MeasureTheory Smoothing
noncomputable section
variable {j : ℕ} {t : ℝ} (r : RampData)
def shiftGrad (j : ℕ) (t x : ℝ) := r.gradient j x - r.gradient j (x+t)

theorem shift_bound (p : 0 < j) (u : r.stretch = 1) (v : 0 ≤ t) (x : ℝ) :
    0 ≤ r.shiftGrad j t x ∧ r.shiftGrad j t x ≤ 10^27*t := by
  have c := (kernel_diff p r.valid).continuous
  have e := intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable x (x+t))
    (c.intervalIntegrable _ r.edge) (μ := MeasureTheory.volume)
  have a : x ≤ x+t := by linarith
  simp only [shiftGrad,gradient,u,one_mul,slopeMass,← e,add_sub_cancel_right]
  refine ⟨intervalIntegral.integral_nonneg a (fun y _ => (kernel_range p r.valid y).1),?_⟩
  have b (y : ℝ) : kernel j r.edge y ≤ 10^27 := by
    have z := kernel_cost p (Nat.zero_le _) r.lower y
    simpa using (le_abs_self _).trans z
  refine (intervalIntegral.integral_mono_on a (c.intervalIntegrable _ _)
    intervalIntegrable_const (fun y _ => b y)).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem shifted_nonneg (p : 0 < j) (u : r.stretch = 1) (v : 0 ≤ t) (x : ℝ) :
    0 ≤ r.gradient j (x+t) ∧ r.gradient j (x+t) ≤ r.gradient j x :=
  ⟨(r.gradient_bound p _).1,sub_nonneg.mp (r.shift_bound p u v x).1⟩

theorem shift_int (p : 0 < j) (u : r.stretch = 1) (v : 0 ≤ t) :
    IntegrableOn (r.shiftGrad j t) (Set.Ioi (0:ℝ)) := by
  have c := r.grad_cont p
  apply (r.gradient_int p).mono'
  · exact (show Continuous (r.shiftGrad j t) by unfold shiftGrad;fun_prop).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (r.shift_bound p u v x).1]
  exact sub_le_self _ (r.gradient_bound p _).1
end
end Explicit.Mark.RampData
