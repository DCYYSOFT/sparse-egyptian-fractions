import Explicit.Stair
namespace Explicit.Lattice
open Real MeasureTheory Filter Topology Products
noncomputable section

theorem stair_limit {x : ℝ} (h : 0 ≤ x) :
    Tendsto (fun m => stair m x) atTop (𝓝 x) := by
  have t : Tendsto (fun m : ℕ => x + 1/m) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m p
    exact (le_div_iff₀ (Nat.cast_pos.mpr p : (0:ℝ) < m)).mpr (Nat.le_ceil _)
  · filter_upwards [eventually_gt_atTop 0] with m p
    have q : (0:ℝ) < m := Nat.cast_pos.mpr p
    rw [stair,tick,div_le_iff₀ q,add_mul,div_mul_cancel₀ _ q.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg h q.le)).le

theorem outside (a : ℝ) : ∀ᵐ x ∂MeasureTheory.volume, x ≠ a := by
  rw [ae_iff]
  simp

theorem rho_limit (w : Segment) {f : ℕ → ℝ} {x : ℝ} (a : x ≠ w.a) (b : x ≠ w.b)
    (h : Tendsto f atTop (𝓝 x)) : Tendsto (fun n => w.rho (f n)) atTop (𝓝 (w.rho x)) := by
  unfold Segment.rho
  rcases lt_or_gt_of_ne a with i|i
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ioc w.a w.b from fun m => (not_lt.mpr i.le) m.1)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually (gt_mem_nhds i)] with n t
    exact (Set.indicator_of_notMem (show f n ∉ Set.Ioc w.a w.b from fun m => (not_lt.mpr t.le) m.1) (fun y => 1/y)).symm
  rcases lt_or_gt_of_ne b with j|j
  · rw [Set.indicator_of_mem (show x ∈ Set.Ioc w.a w.b from ⟨i,j.le⟩)]
    refine (tendsto_const_nhds.div h (w.pos.trans i).ne').congr' ?_
    filter_upwards [h.eventually (lt_mem_nhds i),h.eventually (gt_mem_nhds j)] with n t u
    exact (Set.indicator_of_mem (show f n ∈ Set.Ioc w.a w.b from ⟨t,u.le⟩) (fun y => 1/y)).symm
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ioc w.a w.b from fun m => (not_le.mpr j) m.2)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually (lt_mem_nhds j)] with n t
    exact (Set.indicator_of_notMem (show f n ∉ Set.Ioc w.a w.b from fun m => (not_le.mpr t) m.2) (fun y => 1/y)).symm
end
end Explicit.Lattice
