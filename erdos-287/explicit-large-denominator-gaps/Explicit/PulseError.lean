import Explicit.Pulse
namespace Explicit.Products
open Real Distribution MeasureTheory
noncomputable section
variable {N : ℕ} {l u K : ℝ} (w : Segment)

theorem pulse_error (v : 0 < log N) (a : 0 < l) (b : l < u) (t : ℝ)
    (e : ∀ x ∈ stripAt N l u t, |w.rho x - w.rho (1-t)| ≤ K) :
    |log N/(u-l)*w.cont (slab N l u) t - w.rho (1-t)| ≤ K := by
  let P := pulse N l u t
  let A := stripAt N l u t
  have i : IntegrableOn P A :=
    (show Continuous P by unfold P pulse;fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have j : IntegrableOn (fun x => P x*w.rho x) A :=
    i.mul_bdd w.rho_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact w.rho_bound x)
  have r (c : ℝ) : ∫ x in A, P x*c = c := by
    rw [integral_mul_const,pulse_mass v a b,one_mul]
  rw [pulse_identity w v a (a.trans b)]
  change |(∫ x in A, P x*w.rho x) - _| ≤ _
  nth_rw 1 [← r (w.rho (1-t))]
  rw [← integral_sub j (i.mul_const _)]
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
    (j.sub (i.mul_const (w.rho (1-t)))).abs (i.mul_const K) measurableSet_Ioc ?_).trans_eq (r K))
  intro x y
  have p : 0 < P x := by unfold P pulse;exact mul_pos (div_pos v (sub_pos.mpr b)) (exp_pos _)
  rw [Pi.sub_apply,← mul_sub,abs_mul,abs_of_pos p]
  exact mul_le_mul_of_nonneg_left (e x y) p.le

def fringe (δ c t : ℝ) := (Set.Icc (1-c-δ) (1-c+δ)).indicator (fun _ => (2:ℝ)*10^70) t

theorem fringe_nn (δ c t : ℝ) : 0 ≤ fringe δ c t := by
  unfold fringe Set.indicator
  split <;> norm_num

theorem rho_error {δ x t : ℝ} (h : |x-(1-t)| ≤ δ) :
    |w.rho x-w.rho (1-t)| ≤ 10^140*δ + fringe δ w.a t + fringe δ w.b t := by
  have z := (abs_nonneg _).trans h
  have d := abs_le.mp h
  have u := (abs_sub _ _).trans (add_le_add (w.rho_bound x) (w.rho_bound (1-t)))
  have i := fringe_nn δ w.a t
  have j := fringe_nn δ w.b t
  by_cases a : t ∈ Set.Icc (1-w.a-δ) (1-w.a+δ)
  · have e : fringe δ w.a t = 2*10^70 := Set.indicator_of_mem a _
    linarith
  by_cases b : t ∈ Set.Icc (1-w.b-δ) (1-w.b+δ)
  · have e : fringe δ w.b t = 2*10^70 := Set.indicator_of_mem b _
    linarith
  simp only [Set.mem_Icc,not_and] at a b
  have m : x ∈ Set.Ioc w.a w.b ↔ 1-t ∈ Set.Ioc w.a w.b := by
    simp only [Set.mem_Ioc]
    constructor <;> intro k <;> constructor <;> by_contra g
    · exact a (by linarith) (by linarith)
    · exact b (by linarith) (by linarith)
    · exact a (by linarith) (by linarith)
    · exact b (by linarith) (by linarith)
  by_cases k : x ∈ Set.Ioc w.a w.b
  · have p := w.pos.trans k.1
    have q := w.pos.trans (m.mp k).1
    unfold Segment.rho
    rw [Set.indicator_of_mem k,Set.indicator_of_mem (m.mp k),
      div_sub_div _ _ p.ne' q.ne',one_mul,mul_one,abs_div,abs_sub_comm,
      abs_of_pos (mul_pos p q)]
    refine le_trans ?_ (show 10^140*δ ≤ _ by linarith)
    rw [div_le_iff₀ (mul_pos p q)]
    have r := mul_le_mul (w.low.trans k.1.le) (w.low.trans (m.mp k).1.le) (by norm_num) p.le
    nlinarith [mul_le_mul_of_nonneg_right r z]
  · unfold Segment.rho
    rw [Set.indicator_of_notMem k,Set.indicator_of_notMem (mt m.mpr k),sub_self,abs_zero]
    positivity
end
end Explicit.Products
