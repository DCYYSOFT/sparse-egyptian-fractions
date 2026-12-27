import Explicit.ControlEnergy
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
def controlMap (j : Fin (H-2) ⊕ Fin 1) : Label k :=
  e (Sum.map id (fun _ => 1) j)
theorem control_inj : Function.Injective (controlMap e) := by
  rintro (x|x) (y|y) h <;> simp [controlMap] at h ⊢
  · exact h
  · exact Subsingleton.elim _ _
theorem control_missing (j) : controlMap e j ≠ e (.inr 0) := by
  cases j <;> simp [controlMap]
variable (R : Fin 1 → RampData)
set_option maxHeartbeats 600000 in
theorem control_split (N n : ℕ) :
    LargeGaps.sieveSum (D.pulled (controlMap e) n) (D.sheet l e R) (log N)⁻¹ =
      D.removed l e N n * D.rampAt N (R 0) (e (.inr 1)) n := by
  let E := Equiv.refl (Fin (H-2) ⊕ Fin 1)
  let F := D.pulled (controlMap e) n
  let v := fun j => (R j).shape (1000*H)
  let g := fun d : Fin (H-2) → ℕ => realCoeff (D.sectionAt l e) (log N)⁻¹ d
  let t := fun d : Fin 1 → ℕ => ∏ j, (ArithmeticFunction.moebius (d j):ℝ)*v j (log (d j)/log N)
  have a : ∑ d ∈ squareTuples (onSet E F), t d =
      ∏ j, sieveValue N (onSet E F j) (v j) := by
    simp_rw [← square_sieve]
    exact (prod_univ_sum (fun j => (onSet E F j).divisors.filter Squarefree)
      (fun j d => (ArithmeticFunction.moebius d:ℝ)*v j (log d/log N))).symm
  have z : (∏ j, sieveValue N (onSet E F j) (v j)) = D.rampAt N (R 0) (e (.inr 1)) n := by
    rw [Fin.prod_univ_one]; rfl
  rw [← z]
  change _ = (∑ d ∈ squareTuples (LargeGaps.off E F), g d) * ∏ j, sieveValue N (onSet E F j) (v j)
  rw [← a,← square_split,LargeGaps.sieveSum]
  apply sum_congr rfl
  intro d _
  unfold g t realCoeff sheet
  simp_rw [inv_mul_eq_div]
  rw [Fintype.prod_sum_type,prod_mul_distrib,mul_mul_mul_comm]
  rfl
end
end Explicit.Design
