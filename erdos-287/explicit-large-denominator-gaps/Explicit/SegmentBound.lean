import Explicit.SlabError
namespace Explicit.Products
open Real Distribution MeasureTheory
noncomputable section
variable {H M N : ℕ} {f : ℝ → ℝ} {K : ℝ} (w : Segment)

def Regular (f : ℝ → ℝ) := Measurable f ∧ ∃ K, ∀ x, |f x| ≤ K

theorem regular_slab (N : ℕ) (l u : ℝ) : Regular (slab N l u) := by
  refine ⟨(measurable_id.indicator measurableSet_Ioc).comp (by fun_prop), |u|, fun t => ?_⟩
  unfold slab
  by_cases h : exp (log N*t) ∈ Set.Ioc l u
  · rw [Set.indicator_of_mem h,abs_of_pos (exp_pos _)]
    exact h.2.trans (le_abs_self _)
  · simp [h]

theorem Segment.ratio (b : ∀ x, |f x| ≤ K) (t x : ℝ) (i : x ∈ Set.Ioc w.a w.b) :
    ‖f (t+x)/x‖ ≤ 10^70*K := by
  have p := w.pos.trans i.1
  have z := (abs_nonneg _).trans (b t)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos p,div_le_iff₀ p]
  exact (b _).trans (by nlinarith [mul_le_mul_of_nonneg_left (w.low.trans i.1.le) z])

theorem Segment.integrable (r : Regular f) (t : ℝ) :
    IntegrableOn (fun x => f (t+x)/x) (Set.Ioc w.a w.b) := by
  obtain ⟨a,K,b⟩ := r
  exact (integrableOn_const (C := 10^70*K) measure_Ioc_lt_top.ne).mono'
    ((show Measurable (fun x : ℝ => f (t+x)/x) by fun_prop).aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioc).mono (w.ratio b t))

theorem Segment.cont_bound (b : ∀ x, |f x| ≤ K) (t : ℝ) :
    |w.cont f t| ≤ 10^71*K := by
  have z := (abs_nonneg _).trans (b t)
  unfold cont
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (w.ratio b t)).trans ?_
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr w.ord)]
  nlinarith [mul_le_mul_of_nonneg_left (show w.b-w.a ≤ 2 by linarith [w.high,w.pos]) z]

theorem Segment.regular_cont (r : Regular f) : Regular (w.cont f) := by
  obtain ⟨a,K,b⟩ := r
  refine ⟨?_,_,w.cont_bound b⟩
  have e : Measurable (fun x : ℝ × ℝ => f (x.1+x.2)/x.2) := by fun_prop
  exact (e.stronglyMeasurable.integral_prod_right' (ν :=
    MeasureTheory.volume.restrict (Set.Ioc w.a w.b))).measurable

theorem Segment.disc_raw (N : ℕ) (b : ∀ x, |f x| ≤ K) (t : ℝ) :
    |w.disc N f t| ≤ primeMass ((N:ℝ)^w.a) ((N:ℝ)^w.b)*K := by
  unfold disc primeMass
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),one_div, mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (b _) (by positivity)

theorem Segment.regular_disc (N : ℕ) (r : Regular f) : Regular (w.disc N f) := by
  obtain ⟨a,K,b⟩ := r
  exact ⟨by unfold disc; fun_prop,_,w.disc_raw N b⟩

theorem Segment.disc_bound (h : 10000 ≤ H) (m : onset H ≤ M) (b : ∀ x, |f x| ≤ K) (t : ℝ) :
    |w.disc (scale M) f t| ≤ 10^71*K := by
  refine (w.disc_raw _ b t).trans (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (b t)))
  have r := (abs_le.mp (scale_mass h m w.low w.ord w.high)).2
  have p := w.pos
  have g := w.pos.trans_le w.ord
  have j : w.b/w.a ≤ 2*10^70 := (div_le_iff₀ p).mpr (by linarith [w.low,w.high])
  have y : 0 ≤ Y (scale M) := by linarith [(shift_box h m).2.1,Z_lower h m]
  linarith [log_le_sub_one_of_pos (div_pos g p),
    exp_le_one_iff.mpr (show -Y (scale M)/4 ≤ 0 by linarith)]
end
end Explicit.Products
