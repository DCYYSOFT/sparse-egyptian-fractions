import Explicit.MarkError
namespace Explicit.Design
open Real LargeGaps MeasureTheory Mark
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R S : Fin 1 → RampData) (q : Above (H^2))
def markMain (N : ℕ) :=
  (D.erasedIntegral (D.pairSpectrum l e R S) q (selector true) (log N)⁻¹).re

theorem mark_estimate (m : onset H ≤ M) (a : ¬q.val ∣ D.forbidden)
    (u : 1+log (scale M) ≤ (q.val:ℝ)) :
    let C := D.multiplierAt (H-1) (log (scale M))⁻¹
    10^100*|D.markMain l e R S q (scale M) -
      C*(D.sectionCore l 2 * pairEnergy (1000*H) (R 0) (S 0))| ≤ C*D.sectionCore l 2 := by
  intro C
  have h := D.large
  have d : Fintype.card (Fin (H-2) ⊕ Fin 1) = H-1 := by simp;omega
  obtain ⟨i,b⟩ := D.attached_cost l e R (by simp)
  obtain ⟨j,f⟩ := D.attached_cost l e S (by simp)
  have g := D.mark_error _ _ m (by rw [d];omega) q a u i j
  dsimp only at g
  rw [d,D.attached_energy l e R S,Fin.prod_univ_one,← Complex.ofReal_mul] at g
  have c : 0 ≤ C := (by have := D.log_pos_scale m; positivity :
    0 ≤ (log (scale M))⁻¹^(2*H)).trans (D.multiplier_floor (log_ten h m) (Nat.sub_le _ _))
  have x := mul_le_mul b f (integral_nonneg (weight_pos _ _))
    (by unfold momentCap;positivity)
  have v := D.log_pos_scale m
  refine (mul_le_mul_of_nonneg_left (real_error g) (by positivity : (0:ℝ) ≤ 10^100)).trans ?_
  have y := (erase_budget h m).trans (D.section_floor l (by decide : 2 ≤ 2))
  rw [← sq] at x
  have w := mul_le_mul_of_nonneg_left x (by positivity :
    0 ≤ (16+48*H)*C*(log (scale M))^(-(3/8):ℝ))
  have t : 1 ≤ (log (scale M))^(1/8:ℝ) :=
    one_le_rpow (by linarith [log_ten h m]) (by norm_num)
  refine (mul_le_mul (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 10^100) t)
    w (by exact le_trans (norm_nonneg _) g) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left y c)
end
end Explicit.Design
