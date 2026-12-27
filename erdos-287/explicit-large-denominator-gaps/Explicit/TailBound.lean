import Explicit.MassSum
namespace Explicit.Design
open Geometry Finset MeasureTheory
noncomputable section
variable {k H p : ℕ} (D : Design k H p) (l : 1940400 ≤ Real.log H)

theorem narrow_tail : LargeGaps.narrow (D.tailIntegral l) delta :=
  fun _ _ e => le_of_not_gt fun h => e (D.tail_zero l h.le)

theorem density_le (x : Label k → ℝ) (h : ∀ i, 0 ≤ x i) : |D.density l x| ≤ 1 := by
  rw [density,abs_mul,abs_prod]
  refine (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _) ?_)).trans ?_
  · intro i _
    have a := (D.slice l).lp
    have b : 0 < cutoff H := (D.slice l).rp
    by_cases t : x i ≤ unitLength H * cutoff H
    · obtain ⟨u,v⟩ := (D.slice l).bounds _ ⟨h i,t⟩
      rw [abs_of_nonneg u]
      exact v.trans ((div_le_one (add_pos_of_pos_of_nonneg a (h i))).mpr (le_add_of_nonneg_right (h i)))
    · change |decay _ (x i) * Smoothing.step (unitLength H * (cutoff H/2)) (unitLength H*cutoff H) (1000*H) (x i)| ≤ 1
      rw [Smoothing.step_zero (by nlinarith : unitLength H * (cutoff H/2) < unitLength H*cutoff H)
        (Nat.mul_pos (by decide : 0 < 1000) D.dim_pos) (le_of_not_ge t),mul_zero,abs_zero]
      exact zero_le_one
  · rw [abs_of_nonneg (D.cut.bounds _).1]
    exact (D.cut.bounds _).2

theorem tail_bound (y : Label k → ℝ) (h : ∀ i, 0 ≤ y i) : |D.tailIntegral l y| ≤ 1 := by
  let U := Set.Icc (0 : Label k → ℝ) 1
  let g := (Set.Ici y).indicator (D.density l)
  have z : ∀ x ∉ U, g x = 0 := by
    intro x m
    by_cases e : x ∈ Set.Ici y
    · have a : ∀ i, 0 ≤ x i := fun i => (h i).trans (e i)
      have t : ¬ ∀ i, x i ≤ 1 := fun t => m ⟨a,t⟩
      obtain ⟨i,u⟩ := not_forall.mp t
      have c := single_le_sum (f := x) (fun j _ => a j) (mem_univ i)
      have b : delta ≤ ∑ i, x i := by unfold delta;linarith
      rw [show g x = D.density l x from Set.indicator_of_mem e _,density,D.cut.vanish _ b,mul_zero]
    · exact Set.indicator_of_notMem e _
  have v : MeasureTheory.volume U = 1 := by simp [U,Real.volume_Icc_pi]
  have b : ∀ x ∈ U, ‖g x‖ ≤ 1 := by
    intro x m
    by_cases e : x ∈ Set.Ici y
    · rw [show g x = D.density l x from Set.indicator_of_mem e _,Real.norm_eq_abs]
      exact D.density_le l x m.1
    · rw [show g x = 0 from Set.indicator_of_notMem e _,norm_zero];exact zero_le_one
  rw [tailIntegral,← integral_indicator measurableSet_Ici,← setIntegral_eq_integral_of_forall_compl_eq_zero z,← Real.norm_eq_abs]
  simpa [Measure.real,v] using norm_setIntegral_le_of_norm_le_const
    (by rw [v];simp : MeasureTheory.volume U < ⊤) b
end
end Explicit.Design
