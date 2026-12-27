import Explicit.LatticeSlice
namespace Explicit.Lattice
open Real MeasureTheory Filter Topology Products
noncomputable section
variable (v : Segment) {f : ℕ → ℝ} {t : ℝ}

theorem slice_limit (ws : List Segment) (h : Tendsto f atTop (𝓝 t))
    (b : ws = [] → 1-t ≠ v.a ∧ 1-t ≠ v.b) :
    Tendsto (fun m => slice m v ws (f m)) atTop
      (𝓝 (average ws (fun x => v.rho (1-x)) t)) := by
  induction ws generalizing f t with
  | nil =>
    exact rho_limit v (b rfl).1 (b rfl).2 (tendsto_const_nhds.sub h)
  | cons w ws ih =>
    let g := average ws (fun x => v.rho (1-x))
    let F := fun m x => w.rho (stair m x)*slice m v ws (f m + stair m x)
    change Tendsto _ _ (𝓝 (w.cont g t))
    rw [cont_full]
    have r : Tendsto (fun m => ∫ x in Set.Ioc (0:ℝ) 2, F m x) atTop
        (𝓝 (∫ x in Set.Ioc (0:ℝ) 2, w.rho x*g (t+x))) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => 10^70*cap ws)
      · filter_upwards [eventually_gt_atTop 0] with m p
        exact (slice_step w v p ws (f m)).1.aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop 0] with m p
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs]
        unfold F
        rw [abs_mul]
        exact mul_le_mul (w.rho_bound _) (slice_bound v p ws _) (abs_nonneg _) (by norm_num)
      · exact integrableOn_const measure_Ioc_lt_top.ne
      · filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (outside w.a),
          ae_restrict_of_ae (outside w.b),ae_restrict_of_ae (outside (1-t-v.a)),
          ae_restrict_of_ae (outside (1-t-v.b))] with x i a c j k
        have y := stair_limit i.1.le
        have z := ih (h.add y) (fun _ => ⟨by intro e;apply j;linarith,by intro e;apply k;linarith⟩)
        exact (rho_limit w a c y).mul z
    exact r.congr' (by
      filter_upwards [eventually_gt_atTop 0] with m p
      exact (slice_step w v p ws (f m)).2)
end
end Explicit.Lattice
