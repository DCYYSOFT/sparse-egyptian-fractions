import Explicit.Moments
namespace Explicit
open Finset
noncomputable section
def Diagonal (T : Vertex → Vertex → ℝ) (D e : ℝ) : Prop :=
  (∀ x, T x x ≤ D+e) ∧ (∀ x y, x ≠ y → |T x y| ≤ e)

theorem diagonal_bound {T : Vertex → Vertex → ℝ} {D e : ℝ} (h : Diagonal T D e)
    (j : Freq) : (∑ x, ∑ y, wave j x y * T x y)/676 ≤ D/26+e := by
  have r (x y : Vertex) : wave j x y * T x y ≤ (if y = x then D else 0) + e := by
    by_cases m : y = x
    · subst y; rw [wave_diag,one_mul,ite_eq_left rfl]; exact h.1 x
    rw [ite_eq_right m,zero_add]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (wave_bound j x y) (abs_nonneg _)).trans
      (by rw [one_mul]; exact h.2 x y (Ne.symm m))
  have g := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ => r x y))
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    Vertex,Fintype.card_fin,nsmul_eq_mul] at g
  push_cast at g
  linarith
end
end Explicit
