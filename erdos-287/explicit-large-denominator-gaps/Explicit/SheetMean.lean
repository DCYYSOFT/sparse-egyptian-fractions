import Explicit.SheetRound
namespace Explicit.Design
open Geometry Real Finset LargeGaps Mark
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R S : Fin 2 → RampData)

theorem ordinary_scale (m : onset H ≤ M) :
    D.width*scale M/D.modulus * (D.multiplierAt H (log (scale M))⁻¹ * D.sectionCore l 2) =
      (D.energy m l).K := by
  rw [D.K_eq]
  simp only [Z,multiplierAt,div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

theorem sheet_mean (m : onset H ≤ M) (r : radius R + radius S ≤ 0.98) :
    |D.sheetSum l e R S (scale M)/(D.energy m l).K -
      ∏ i, pairEnergy (1000*H) (R i) (S i)| ≤ 2/10^100 := by
  let X := D.width*scale M/D.modulus
  let V := ∏ i, pairEnergy (1000*H) (R i) (S i)
  have u : 0 ≤ X := div_nonneg (mul_nonneg ((exp_pos _).trans D.endpoints.1).le
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have a := mul_le_mul_of_nonneg_left (D.attached_estimate l e R S m false (by simp)) u
  simp only [show Bool.false.toNat = 0 from rfl,Nat.sub_zero] at a
  rw [mul_left_comm X,← mul_assoc (D.multiplierAt _ _) _ _,← abs_of_nonneg u,
    ← abs_mul,mul_sub,abs_of_nonneg u,← mul_assoc X (D.multiplierAt _ _ * D.sectionCore l 2) _] at a
  unfold X at a
  rw [D.ordinary_scale l m] at a
  have k : 0 < (D.energy m l).K := (D.actual l m).S.kp
  rw [div_sub' k.ne',abs_div,abs_of_pos k,div_le_div_iff₀ k (by norm_num)]
  have b := D.sheet_round l e R S m r
  have w := abs_sub_le (D.sheetSum l e R S (scale M)) (X*D.pairMain l e R S false (scale M))
    ((D.energy m l).K*V)
  unfold X V at *
  linarith only [a,b,w,k]
end
end Explicit.Design
