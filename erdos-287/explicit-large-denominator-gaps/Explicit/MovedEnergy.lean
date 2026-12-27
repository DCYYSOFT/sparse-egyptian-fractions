import Explicit.ShiftGradient
import Explicit.TinyEnergy
namespace Explicit.Design
open Real Finset LargeGaps Mark MeasureTheory
noncomputable section
variable {k H p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R : Fin 2 → RampData) (i : Fin 2) {t : ℝ} (u : 0 ≤ t)

def movedTransform := shiftTransform (D.attached l e R) (.inr i) u
def movedSheet (t : ℝ) (x : Fin (H-2) ⊕ Fin 2 → ℝ) :=
  D.sheet l e R x - D.sheet l e R (advance (.inr i) t x)

theorem moved_inverse (x : Fin (H-2) ⊕ Fin 2 → ℝ) (v : ∀ j, 0 ≤ x j) :
    (D.movedTransform l e R i u).inverse x = (D.movedSheet l e R i t x:ℂ) := by
  rw [movedTransform,shift_inverse _ _ _ v,D.attached_inverse l e R _ v,
    D.attached_inverse l e R _ (advance_nonneg _ u v),movedSheet,Complex.ofReal_sub]

theorem moved_main :
    (∫ x, (D.movedTransform l e R i u).mixed x ^ 2 ∂orthant (Fin (H-2) ⊕ Fin 2)) =
      ((D.sectionCore l 2 * ∏ k, movedMass R (1000*H) i t k:ℝ):ℂ) := by
  let T := D.sliced l e
  let P := rampPacket R D.large l
  let f := fun x => T.mixed x ^ 2
  let g := fun x => (P.mixed x - P.mixed (advance i t x))^2
  have a : (∫ x, f (fun j => x (.inl j)) * g (fun j => x (.inr j))
      ∂orthant (Fin (H-2) ⊕ Fin 2)) =
      ((D.sectionCore l 2 * ∏ k, movedMass R (1000*H) i t k:ℝ):ℂ) := by
    rw [split_complex f g]
    unfold f g T P
    rw [D.sliced_energy,moved_energy R D.large l i u,Complex.ofReal_mul]
  refine Eq.trans ?_ a
  apply integral_congr_ae
  filter_upwards [orthant_nn (Fin (H-2) ⊕ Fin 2)] with x v
  have b : (fun j => advance (.inr i) t x (.inl j)) = (fun j => x (.inl j)) := by
    funext j; simp [advance]
  have c : (fun j => advance (.inr i) t x (.inr j)) = advance i t (fun j => x (.inr j)) := by
    funext j; simp [advance]
  rw [movedTransform,shift_mixed _ _ _ v,attached,merge_mixed,merge_mixed,b,c,
    ← mul_sub,mul_pow]
end
end Explicit.Design
