import Explicit.TensorSheet
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R : Fin 2 → RampData) (i : Fin 2)
def movedShape (t : ℝ) (j : Fin 2) :=
  if j = i then difference t ((R j).shape (1000*H)) else (R j).shape (1000*H)

theorem moved_tensor (t : ℝ) :
    D.movedSheet l e R i t = D.tensorSheet l e (movedShape (H := H) R i t) := by
  funext x
  have a : (fun j => advance (.inr i) t x (.inl j)) = fun j => x (.inl j) := by
    funext j; simp [advance]
  rw [movedSheet,sheet,sheet,a,tensorSheet]
  fin_cases i <;> simp [Fin.prod_univ_two,advance,movedShape,difference] <;> ring

def forcedPull (q n : ℕ) (j : Fin (H-2) ⊕ Fin 2) :=
  if j = .inr i then strip q (D.pulled e n j) else D.pulled e n j

theorem forced_sheet {q n : ℕ} (a : q.Prime) (d : q ∣ D.pulled e n (.inr i)) (N : ℕ) :
    LargeGaps.sieveSum (D.forcedPull e i q n)
      (D.movedSheet l e R i (coord N q)) (log N)⁻¹ =
      LargeGaps.sieveSum (D.pulled e n) (D.sheet l e R) (log N)⁻¹ := by
  rw [D.moved_tensor,D.tensor_sheet_split l e N n _ _ (fun j => by simp [forcedPull]),
    D.sheet_split]
  congr 1
  apply prod_congr rfl
  intro j _
  by_cases b : j = i
  · subst j
    simp only [forcedPull,ite_true,movedShape,rampAt]
    exact (strip_difference (strip_positive _ _) a d N _).symm
  simp [forcedPull,movedShape,b,pulled,rampAt]
end
end Explicit.Design
