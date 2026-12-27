import Explicit.SheetSplit
import Explicit.StripDifference
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
def tensorSheet (v : Fin 2 → ℝ → ℝ) (x : Fin (H-2) ⊕ Fin 2 → ℝ) :=
  D.sectionAt l e (fun j => x (.inl j)) * ∏ j, v j (x (.inr j))

theorem tensor_sheet_split (N n : ℕ) (v : Fin 2 → ℝ → ℝ) (F : Fin (H-2) ⊕ Fin 2 → ℕ)
    (h : ∀ j, F (.inl j) = D.pulled e n (.inl j)) :
    LargeGaps.sieveSum F (D.tensorSheet l e v) (log N)⁻¹ =
      D.removed l e N n * ∏ j, sieveValue N (F (.inr j)) (v j) := by
  let E := Equiv.refl (Fin (H-2) ⊕ Fin 2)
  have r : LargeGaps.off E F = LargeGaps.off e (D.reduced n) := funext h
  let g := fun d : Fin (H-2) → ℕ => realCoeff (D.sectionAt l e) (log N)⁻¹ d
  let t := fun d : Fin 2 → ℕ => ∏ j, (ArithmeticFunction.moebius (d j):ℝ)*v j (log (d j)/log N)
  have a : ∑ d ∈ squareTuples (onSet E F), t d =
      ∏ j, sieveValue N (onSet E F j) (v j) := by
    simp_rw [← square_sieve]
    exact (prod_univ_sum (fun j => (onSet E F j).divisors.filter Squarefree)
      (fun j d => (ArithmeticFunction.moebius d:ℝ)*v j (log d/log N))).symm
  rw [removed,← r]
  change _ = (∑ d ∈ squareTuples (LargeGaps.off E F), g d) * ∏ j, sieveValue N (onSet E F j) (v j)
  rw [← a,← square_split,LargeGaps.sieveSum]
  apply sum_congr rfl
  intro d _
  unfold g t realCoeff tensorSheet
  simp_rw [inv_mul_eq_div]
  rw [Fintype.prod_sum_type,prod_mul_distrib,mul_mul_mul_comm]
  rfl
end
end Explicit.Design
