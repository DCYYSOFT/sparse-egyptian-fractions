import Explicit.ControlFiber
namespace Explicit.Design
open Geometry LargeGaps Real Mark Finset Distribution
noncomputable section
variable {k H p M B : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (w : ShortChoice)
theorem control_cost (m : onset H ≤ M) (c : Clear (scale M) p)
    (G : ∀ q, D.Assign B q → ℝ) (E : ℕ → ℝ) (nn : ∀ n, 0 ≤ E n)
    (u : ∀ q ∈ w.markSet (scale M), ∀ f : D.Assign B q,
      D.controlJoint f*q ∈ controlLevels (scale M) → |G q f| ≤ E (D.controlJoint f*q)) :
    |∑ q ∈ w.markSet (scale M), ∑ f : D.Assign B q, D.controlCoeff l e w (scale M) f * G q f| ≤
      ∑ n ∈ controlLevels (scale M), copies H n * E n := by
  classical
  let N := scale M
  have h : 1 < N := by unfold N;have := (onset_room D.large m).1;omega
  let X := fun q (f : D.Assign B q) => D.controlCoeff l e w N f * G q f
  have one (q) (a : q ∈ w.markSet N) :
      |∑ f, X q f| ≤ ∑ n ∈ controlLevels N, controlCopies H n q * E n := by
    have eq (f : D.Assign B q) : X q f =
        ∑ n ∈ controlLevels N, if D.controlJoint f*q = n then X q f else 0 := by
      by_cases z : D.controlJoint f*q ∈ controlLevels N
      · simp [z]
      have t := not_not.mp (mt (D.control_level l e w h a f) z)
      simp [X,t]
    rw [sum_congr rfl (fun f _ => eq f),sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro n g
    rw [← sum_filter]
    have y := D.control_fiber B n (D.mark_valid w m c (e (.inr 0)) a).1
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right y (nn n)))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro f t
    have b : D.controlJoint f*q = n := (mem_filter.mp t).2
    unfold X
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (D.control_coeff_bound l e w h f)).trans
      ((u q a f (b.symm ▸ g)).trans_eq (congrArg E b))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans ?_)
  rw [sum_comm]
  refine sum_le_sum fun n _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (copies_sum D.large _ _) (nn _)
end
end Explicit.Design
