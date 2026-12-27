import Explicit.ConductorRoom
import Explicit.HeadWeight
namespace Explicit.Distribution
open Real LargeGaps Finset
noncomputable section
variable {H M : ℕ}

theorem head_room (h : 10000 ≤ H) (m : onset H ≤ M) :
    (100*(H:ℝ)+2)*Z (scale M) ≤ Y (scale M)/20 := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have a : 20*(100*(H:ℝ)+2) ≤ (H:ℝ)^100 :=
    (show 20*(100*(H:ℝ)+2) ≤ (H:ℝ)^2 by nlinarith).trans
      (pow_le_pow_right₀ (by linarith) (by decide))
  have w : 0 ≤ Z (scale M) := by unfold Z;exact rpow_nonneg (log_natCast_nonneg _) _
  linarith only [(mul_le_mul_of_nonneg_right a w).trans (Z_room h m).2]

theorem head_small (h : 10000 ≤ H) (m : onset H ≤ M)
    (I : Finset PrimitiveChar) (u : ∀ x ∈ I, (x.q:ℝ) ≤ exp (Z (scale M)))
    (F : PrimitiveChar → ℝ)
    (v : ∀ x ∈ I, F x ≤ scale M * exp (-Y (scale M)/4)) :
    ∑ x ∈ I, conductorWeight H x.q * F x ≤ scale M * exp (-Y (scale M)/5) := by
  let R := ⌊exp (Z (scale M))⌋₊
  have w : (R:ℝ) ≤ exp (Z (scale M)) := Nat.floor_le (exp_pos _).le
  have e : 1+log R ≤ exp (Z (scale M)) := by
    by_cases t : R = 0
    · simp only [t,Nat.cast_zero,log_zero,add_zero]
      exact one_le_exp_iff.mpr (rpow_nonneg (log_natCast_nonneg _) _)
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<R by positivity)]
  have f : ∀ x ∈ I, x.q ≤ R := fun x a => (Nat.le_floor (u x a))
  refine (head_bound (H := H) I f F (by positivity) v).trans ?_
  have a := mul_le_mul w (pow_le_pow_left₀ (by linarith [log_natCast_nonneg R]) e (100*H+1))
    (pow_nonneg (by linarith [log_natCast_nonneg R]) _) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (scale M:ℝ)*exp (-Y (scale M)/4))).trans ?_
  rw [mul_left_comm,← exp_nat_mul,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  push_cast
  linarith [head_room h m]
end
end Explicit.Distribution
