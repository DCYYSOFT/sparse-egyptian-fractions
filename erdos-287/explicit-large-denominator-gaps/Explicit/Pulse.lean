import Explicit.SlabCount
namespace Explicit.Products
open Real Distribution MeasureTheory
noncomputable section
variable {N : ℕ} {l u : ℝ} (w : Segment)
def Segment.rho (x : ℝ) := (Set.Ioc w.a w.b).indicator (fun y => (1:ℝ)/y) x
def stripAt (N : ℕ) (l u t : ℝ) := Set.Ioc (log l/log N-t) (log u/log N-t)
def pulse (N : ℕ) (l u t x : ℝ) := log N/(u-l)*exp (log N*(t+x))

theorem Segment.rho_bound (x : ℝ) : |w.rho x| ≤ 10^70 := by
  unfold rho
  by_cases i : x ∈ Set.Ioc w.a w.b
  · have z := w.pos.trans i.1
    rw [Set.indicator_of_mem i,abs_of_pos (by positivity),div_le_iff₀ z]
    linarith [w.low,i.1]
  · simp [i]

theorem Segment.rho_meas : Measurable w.rho :=
  (show Measurable (fun x : ℝ => 1/x) by fun_prop).indicator measurableSet_Ioc

theorem pulse_mass (v : 0 < log N) (a : 0 < l) (b : l < u) (t : ℝ) :
    ∫ x in stripAt N l u t, pulse N l u t x = 1 := by
  have c := a.trans b
  have e (x : ℝ) (_ : x ∈ Set.uIcc (log l/log N-t) (log u/log N-t)) :
      HasDerivAt (fun x => exp (log N*(t+x))/(u-l)) (pulse N l u t x) x := by
    have d := ((((hasDerivAt_id' x).const_add t).const_mul (log N)).exp).div_const (u-l)
    convert d using 1
    unfold pulse
    ring
  have y : log l/log N-t ≤ log u/log N-t :=
    by linarith [div_le_div_of_nonneg_right (log_le_log a b.le) v.le]
  unfold stripAt
  rw [← intervalIntegral.integral_of_le y,intervalIntegral.integral_eq_sub_of_hasDerivAt e
    ((show Continuous (pulse N l u t) by unfold pulse;fun_prop).intervalIntegrable _ _),
    add_sub_cancel,add_sub_cancel,mul_div_cancel₀ _ v.ne',mul_div_cancel₀ _ v.ne',
    exp_log c,exp_log a,← sub_div,div_self (sub_pos.mpr b).ne']

theorem pulse_identity (v : 0 < log N) (a : 0 < l) (b : 0 < u) (t : ℝ) :
    log N/(u-l)*w.cont (slab N l u) t =
      ∫ x in stripAt N l u t, pulse N l u t x*w.rho x := by
  have e (x : ℝ) : pulse N l u t x*w.rho x =
      (Set.Ioc w.a w.b).indicator (fun y => pulse N l u t y/y) x := by
    simp only [Segment.rho,Set.indicator]
    split <;> ring
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioc,stripAt,Set.inter_comm,Set.Ioc_inter_Ioc,
    cont_cut w v a b,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [pulse,mul_add,exp_add]
  ring
end
end Explicit.Products
