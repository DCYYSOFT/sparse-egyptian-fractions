import Explicit.EraseError
import Explicit.EraseBudget
namespace Explicit.Design
open Real LargeGaps MeasureTheory Mark
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R : Fin 2 → RampData) (i : Fin 2) (q : Above (H^2))
def movedMain (N : ℕ) (v : 0 ≤ coord N q.val) :=
  (D.erasedIntegral (D.movedTransform l e R i v).square q (selector false) (log N)⁻¹).re

theorem moved_estimate (m : onset H ≤ M) (hq : ¬q.val ∣ D.forbidden)
    (v : 0 ≤ coord (scale M) q.val) :
    let L := log (scale M)
    let C := D.multiplierAt H L⁻¹
    10^100*L^(1/8:ℝ)*|D.movedMain l e R i q (scale M) v -
      C*(D.sectionCore l 2 * ∏ j, movedMass R (1000*H) i (coord (scale M) q.val) j)| ≤
      C*D.sectionCore l 2 := by
  intro L C
  have h := D.large
  have a : Fintype.card (Fin (H-2) ⊕ Fin 2) = H := by simp;omega
  obtain ⟨j,b⟩ := D.attached_cost l e R (by simp)
  have g := D.erase_error _ m a q hq (.inr i) v j
  dsimp only at g
  rw [← movedTransform] at g
  rw [a,D.moved_main l e R i v,← Complex.ofReal_mul] at g
  have t : 0 < L := D.log_pos_scale m
  have c : 0 ≤ C := (by positivity : 0 ≤ L⁻¹^(2*H)).trans (D.multiplier_floor
    (log_ten h m) le_rfl)
  have u := pow_le_pow_left₀ (integral_nonneg (weight_pos _ _)) b 2
  refine (mul_le_mul_of_nonneg_left (real_error g) (by positivity :
    0 ≤ 10^100*L^(1/8:ℝ))).trans ?_
  have y := (erase_budget h m).trans (D.section_floor l (by decide : 2 ≤ 2))
  have w := mul_le_mul_of_nonneg_left u (by positivity :
    0 ≤ (16+48*H)*C*L^(-(3/8):ℝ))
  refine (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 10^100*L^(1/8:ℝ))).trans ?_
  exact le_trans (le_of_eq (by unfold L; ring)) (mul_le_mul_of_nonneg_left y c)
end
end Explicit.Design
