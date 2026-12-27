import Explicit.ActualSpectrum
import Explicit.PinRough
namespace Explicit.Design
open Geometry Finset LargeGaps MeasureTheory Filter Real
open scoped Topology
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 1)

def primeMain (N : ℕ) :=
  (D.mainIntegral (D.sliced l e).square 1 (log N)⁻¹).re

theorem prime_limit (m : onset H ≤ M) :
    Tendsto (fun B => signedMean true (D.poolAt B) (D.sectionAt l e) (log (scale M))⁻¹)
      atTop (𝓝 (D.primeMain l e (scale M))) :=
  D.mean_integral (D.sliced l e) (by simp) (D.sliced_inverse l e) true
    (inv_pos.mpr (D.log_pos_scale m))

theorem prime_estimate (m : onset H ≤ M) :
    let C := D.multiplierAt (H-1) (log (scale M))⁻¹
    10^20 * |D.primeMain l e (scale M) - C*D.sectionCore l 1| ≤ C*D.sectionCore l 1 := by
  intro C
  let T := D.sliced l e
  let X := ∫ z, loneWeight T H z ∂bulkMeasure k
  have h := D.large
  have d : Fintype.card (Fin (H-1)) + Bool.true.toNat = H := by simp;omega
  obtain ⟨i,b⟩ := D.sliced_cost l e
  have g := D.square_error T m true d i
  dsimp only at g
  unfold T at g
  rw [Fintype.card_fin,D.sliced_energy l e,← Complex.ofReal_mul] at g
  have a : |D.primeMain l e (scale M)-C*D.sectionCore l 1| ≤
      2*C*(log (scale M))^(-(3/8):ℝ)*X^2 := real_error g
  have v := D.log_pos_scale m
  have u : 0 ≤ X := integral_nonneg (weight_pos _ _)
  have c : 0 ≤ C := (by positivity : 0 ≤ (log (scale M))⁻¹^(2*H)).trans
    (D.multiplier_floor (log_ten h m) (Nat.sub_le H 1))
  have y := (slice_loss h m).trans (D.section_floor l (by decide : 1 ≤ 2))
  have z : 10^20*(2*(log (scale M))^(-(3/8):ℝ)*X^2) ≤ D.sectionCore l 1 := by
    apply le_trans _ y
    have : X ≤ momentCap H := b
    gcongr
  linarith only [a,mul_le_mul_of_nonneg_left z c]
end
end Explicit.Design
