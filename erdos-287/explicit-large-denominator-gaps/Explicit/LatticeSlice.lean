import Explicit.StairLimit
namespace Explicit.Lattice
open Real MeasureTheory Filter Topology Products Finset
noncomputable section
variable {m : ℕ} (w v : Segment)

def slice (m : ℕ) (v : Segment) : List Segment → ℝ → ℝ
  | [], t => v.rho (1-t)
  | w::ws, t => ∑ i ∈ Ioc 0 (2*m),
      (w.rho (i/m)*slice m v ws (t+i/m))/m

theorem slice_step (p : 0 < m) (ws : List Segment) (t : ℝ) :
    IntegrableOn (fun x => w.rho (stair m x)*slice m v ws (t+stair m x)) (Set.Ioc 0 2) ∧
    (∫ x in Set.Ioc (0:ℝ) 2, w.rho (stair m x)*slice m v ws (t+stair m x)) =
      slice m v (w::ws) t := by
  rw [slice]
  exact stair_two p (fun i => w.rho (i/m)*slice m v ws (t+i/m))

def cap (ws : List Segment) : ℝ := (10^71)^ws.length*10^70

theorem slice_bound (p : 0 < m) (ws : List Segment) (t : ℝ) :
    |slice m v ws t| ≤ cap ws := by
  induction ws generalizing t with
  | nil => simpa [slice,cap] using v.rho_bound (1-t)
  | cons w ws ih =>
    rw [← (slice_step w v p ws t).2,← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
      (C := 10^70*cap ws) ?_).trans ?_
    · intro x _
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (w.rho_bound _) (ih _) (abs_nonneg _) (by norm_num)
    · rw [volume_real_Ioc,sub_zero,max_eq_left (by norm_num),cap,cap,List.length_cons,
        pow_succ' (10^71:ℝ) ws.length]
      linarith only [show 0 ≤ ((10:ℝ)^71)^ws.length by positivity]

theorem cont_full (f : ℝ → ℝ) (t : ℝ) :
    w.cont f t = ∫ x in Set.Ioc (0:ℝ) 2, w.rho x*f (t+x) := by
  have e (x : ℝ) : w.rho x*f (t+x) =
      (Set.Ioc w.a w.b).indicator (fun x => f (t+x)/x) x := by
    simp only [Segment.rho,Set.indicator]
    split <;> ring
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right
    (Set.Ioc_subset_Ioc w.pos.le w.high)]
  rfl
end
end Explicit.Lattice
