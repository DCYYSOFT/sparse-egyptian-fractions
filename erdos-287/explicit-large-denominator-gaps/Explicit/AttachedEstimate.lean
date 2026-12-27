import Explicit.AttachedEnergy
import Explicit.CrossError
import Explicit.SliceRoom
namespace Explicit.Design
open Real LargeGaps MeasureTheory Mark
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable {ι : Type*} [Fintype ι] (R S : ι → RampData)
def pairSpectrum := crossSpectrum (D.attached l e R) (D.attached l e S)
def pairMain (prime : Bool) (N : ℕ) :=
  (D.mainIntegral (D.pairSpectrum l e R S) (selector prime) (log N)⁻¹).re

theorem attached_estimate (m : onset H ≤ M) (prime : Bool)
    (d : Fintype.card ι + prime.toNat = 2) :
    let C := D.multiplierAt (H-prime.toNat) (log (scale M))⁻¹
    10^200*|D.pairMain l e R S prime (scale M) -
      C*(D.sectionCore l 2 * ∏ i, pairEnergy (1000*H) (R i) (S i))| ≤ C*D.sectionCore l 2 := by
  intro C
  have h := D.large
  have a : Fintype.card (Fin (H-2) ⊕ ι) = H-prime.toNat := by simp;omega
  obtain ⟨i,b⟩ := D.attached_cost l e R (by omega)
  obtain ⟨j,f⟩ := D.attached_cost l e S (by omega)
  have g := D.cross_error _ _ m prime (by rw [a];omega) i j
  dsimp only at g
  rw [a,D.attached_energy l e R S,← Complex.ofReal_mul] at g
  have c : 0 ≤ C := (by have := D.log_pos_scale m; positivity :
    0 ≤ (log (scale M))⁻¹^(2*H)).trans (D.multiplier_floor (log_ten h m) (Nat.sub_le _ _))
  have u := mul_le_mul b f (integral_nonneg (weight_pos _ _))
    (by unfold momentCap;positivity)
  have v := D.log_pos_scale m
  refine (mul_le_mul_of_nonneg_left (real_error g) (by positivity : (0:ℝ) ≤ 10^200)).trans ?_
  have y := (pair_budget h m).trans (D.section_floor l (by decide : 2 ≤ 2))
  rw [← sq] at u
  have w := mul_le_mul_of_nonneg_left u (by positivity :
    0 ≤ 2*C*(log (scale M))^(-(3/8):ℝ))
  exact (mul_le_mul_of_nonneg_left w (by positivity : (0:ℝ) ≤ 10^200)).trans
    (by linarith only [mul_le_mul_of_nonneg_left y c])
end
end Explicit.Design
