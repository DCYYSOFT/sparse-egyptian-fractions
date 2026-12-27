import Explicit.ForcedRound
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R : Fin 2 → RampData) (i : Fin 2) {t : ℝ}
theorem moved_bound (v : 0 ≤ t) (x : Fin (H-2) ⊕ Fin 2 → ℝ) (u : ∀ j, 0 ≤ x j) :
    |D.movedSheet l e R i t x| ≤ 1 := by
  rw [D.moved_tensor,tensorSheet,abs_mul,abs_prod]
  apply mul_le_one₀ _ (prod_nonneg fun _ _ => abs_nonneg _) _
  · apply D.tail_bound
    intro a
    obtain ⟨j,rfl⟩ := e.surjective a
    cases j <;> simp [u]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro j _
  have b (z : ℝ) (w : 0 ≤ z) :
      0 ≤ (R j).shape (1000*H) z ∧ (R j).shape (1000*H) z ≤ 1 :=
    ramp_range D.smooth_order (R j).valid (mul_nonneg (R j).pos.le w)
  unfold movedShape
  rw [abs_le]
  have a := b _ (u (.inr j))
  split
  · unfold difference
    constructor <;> linarith [b _ (add_nonneg (u (.inr j)) v)]
  constructor <;> linarith

theorem moved_narrow (v : 0 ≤ t) : narrow (D.movedSheet l e R i t) (radius R) := by
  intro x u a
  by_cases b : D.sheet l e R x = 0
  · rw [movedSheet,b,zero_sub,neg_ne_zero] at a
    refine le_trans (sum_le_sum ?_) (D.sheet_narrow l e R _ (advance_nonneg _ v u) a)
    intro j _
    exact le_add_of_nonneg_right (ite_nonneg v le_rfl)
  exact D.sheet_narrow l e R x u b
end
end Explicit.Design
