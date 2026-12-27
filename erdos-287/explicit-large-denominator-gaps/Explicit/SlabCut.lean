import Explicit.Slab
namespace Explicit.Products
open Real Distribution MeasureTheory
noncomputable section
variable {N n : ℕ} {l u : ℝ} (w : Segment)

theorem cont_cut (v : 0 < log N) (p : 0 < l) (q : 0 < u) (t : ℝ) :
    w.cont (slab N l u) t = exp (log N*t) *
      ∫ x in Set.Ioc (max w.a (log l/log N-t)) (min w.b (log u/log N-t)), exp (log N*x)/x := by
  let A := Set.Ioc (log l/log N-t) (log u/log N-t)
  have e (x : ℝ) : slab N l u (t+x)/x =
      A.indicator (fun x => exp (log N*t)*(exp (log N*x)/x)) x := by
    rw [slab_shift v p q]
    by_cases j : x ∈ A
    · exact (by simp [A] at j; simp [A,j,mul_div_assoc])
    · change A.indicator _ x / x = _
      simp [j]
  unfold Segment.cont
  simp_rw [e]
  rw [setIntegral_indicator (show MeasurableSet A from measurableSet_Ioc),show A = Set.Ioc _ _ from rfl,Set.Ioc_inter_Ioc,
    integral_const_mul]

theorem point_coord (v : 0 < log N) (h : n.Prime) (a b : ℝ) :
    coord N n ∈ Set.Ioc a b ↔ (N:ℝ)^a < n ∧ (n:ℝ) ≤ (N:ℝ)^b := by
  have y : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by intro e; simp [e] at v)
  have z : (0:ℝ) < n := Nat.cast_pos.mpr h.pos
  rw [Set.mem_Ioc,coord,lt_div_iff₀ v,div_le_iff₀ v,← log_lt_log_iff
    (by positivity : 0 < (N:ℝ)^a) z,← log_le_log_iff z (by positivity : 0 < (N:ℝ)^b),
    log_rpow y,log_rpow y]

theorem disc_cut (v : 0 < log N) (p : 0 < l) (q : 0 < u) (t : ℝ) :
    w.disc N (slab N l u) t = exp (log N*t) *
      primeCount ((N:ℝ)^(max w.a (log l/log N-t))) ((N:ℝ)^(min w.b (log u/log N-t))) := by
  have y : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by intro e;simp [e] at v)
  let A := Set.Ioc (log l/log N-t) (log u/log N-t)
  let a := max w.a (log l/log N-t)
  let b := min w.b (log u/log N-t)
  have f : (w.points N).filter (fun n => coord N n ∈ A) =
      (Finset.Ioc ⌊(N:ℝ)^a⌋₊ ⌊(N:ℝ)^b⌋₊).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter,w.mem y,accepts,Segment.window,Finset.mem_Ioc,
      Nat.floor_lt (by positivity : 0 ≤ (N:ℝ)^a),Nat.le_floor_iff (by positivity : 0 ≤ (N:ℝ)^b)]
    by_cases h : n.Prime
    · rw [← point_coord v h,← point_coord v h]
      simp only [h,true_and,and_true]
      rw [← Set.mem_inter_iff,show A = Set.Ioc _ _ from rfl,Set.Ioc_inter_Ioc]
    · simp [h]
  unfold Segment.disc primeCount
  rw [← f,mul_comm,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  refine Finset.sum_congr rfl fun n i => ?_
  have z : (0:ℝ) < n := Nat.cast_pos.mpr (Finset.mem_filter.mp i).2.pos
  rw [slab_shift v p q]
  change A.indicator _ _ / _ = _
  by_cases j : coord N n ∈ A
  · rw [Set.indicator_of_mem j,ite_eq_left j,coord,mul_div_cancel₀ _ v.ne',exp_log z,
      mul_div_cancel_right₀ _ z.ne']
  · simp [j]
end
end Explicit.Products
