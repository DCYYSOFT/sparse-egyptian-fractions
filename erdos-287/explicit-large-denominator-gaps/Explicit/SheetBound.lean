import Explicit.AttachedLimit
import Explicit.EnergyClose
namespace Explicit.Design
open Real Geometry Mark LargeGaps Finset
noncomputable section
variable {k H p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable {ι : Type*} [Fintype ι] (R : ι → RampData)
def radius := delta + ∑ i, (R i).edge/(R i).stretch

theorem sheet_bound (x : Fin (H-2) ⊕ ι → ℝ) (u : ∀ i, 0 ≤ x i) :
    |D.sheet l e R x| ≤ 1 := by
  rw [sheet,abs_mul,abs_prod]
  apply mul_le_one₀ _ (prod_nonneg fun _ _ => abs_nonneg _) _
  · apply D.tail_bound
    intro a
    obtain ⟨i,rfl⟩ := e.surjective a
    cases i <;> simp [u]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  have b := ramp_range D.smooth_order (R i).valid
    (mul_nonneg (R i).pos.le (u (.inr i)))
  rw [RampData.shape,abs_of_nonneg b.1]
  exact b.2

theorem sheet_narrow : narrow (D.sheet l e R) (radius R) := by
  intro x u v
  rw [sheet,mul_ne_zero_iff] at v
  rw [Fintype.sum_sum_type,radius]
  refine add_le_add (D.section_narrow l e _ (fun i => u (.inl i)) v.1) (sum_le_sum ?_)
  intro i _
  apply le_of_not_gt
  intro m
  apply v.2
  refine prod_eq_zero (mem_univ i) ?_
  apply ramp_empty (R i).valid
  rw [mul_comm]
  exact ((div_lt_iff₀ (R i).pos).mp m).le
end
end Explicit.Design
