import Explicit.MainScale
import Explicit.Plateau
namespace Explicit.Design
open Real Sieve
noncomputable section
variable {k H p M : ℕ} (D : Design k H p)

theorem modulus_lt : (D.modulus:ℝ) < exp ((H:ℝ)^5) := by
  have h := D.large
  have b := K_ten h
  exact (Nat.cast_le.mpr (D.S.modulus_bound D.size (by omega) (by omega))).trans_lt
    (Sieve.exp_bound h)

theorem Z_floor (m : onset H ≤ M) :
    exp (-(H:ℝ)^5-(H:ℝ)^5-2) ≤ D.Z (scale M) * (log (scale M))^H / scale M := by
  have h := D.large
  have a : 0 < scale M := by have := (onset_room h m).1;omega
  have t := D.log_pos_scale m
  have q : 0 < D.modulus := Geometry.Q_pos _ _
  have z : D.Z (scale M) * (log (scale M))^H / scale M =
      D.width * Local.constant H D.forbidden * D.boost^H / D.modulus := by
    unfold Z
    field_simp
  rw [z,le_div_iff₀ (by positivity)]
  have g := (Local.constant_bounds (show 2 ≤ H by omega) D.small_primes).1
  have e := mul_le_mul D.endpoints.1.le g (exp_pos _).le
    ((exp_pos _).le.trans D.endpoints.1.le)
  refine (mul_le_mul_of_nonneg_left D.modulus_lt.le (exp_pos _).le).trans ?_
  rw [← exp_add,show -(H:ℝ)^5-(H:ℝ)^5-2+H^5 = -(H:ℝ)^5 + -2 by ring,exp_add]
  exact e.trans (le_mul_of_one_le_right ((mul_pos (exp_pos _) (exp_pos _)).le.trans e)
    (one_le_pow₀ D.boost_one))
end
end Explicit.Design
