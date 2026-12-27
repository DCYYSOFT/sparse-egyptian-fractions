import Explicit.EulerProd
import Explicit.ImageUpper
namespace Explicit.Design
open Geometry Real Finset
noncomputable section
variable {k H p M : ℕ} (D : Design k H p)
def forbidden := p * D.modulus
def boost := ∏ q ∈ D.forbidden.primeFactors, (1-1/(q:ℝ))⁻¹
def Z (N : ℕ) := D.width * N * Local.constant H D.forbidden * D.boost^H /
  (D.modulus * (log N)^H)

theorem small_primes (q : ℕ) (u : q.Prime) (m : q ≤ H^2) : q ∣ D.forbidden :=
  dvd_mul_of_dvd_right (Q_small u m) _

theorem forbidden_pos : 0 < D.forbidden := by
  have t : 0 < p := by
    by_cases h : p = 1
    · omega
    exact (D.excluded h).1.pos
  exact Nat.mul_pos t (Q_pos _ _)

theorem boost_one : 1 ≤ D.boost := by
  apply Finset.one_le_prod₀
  intro q m
  have t : (1:ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors m).one_lt
  have a : 0 < 1-1/(q:ℝ) := sub_pos.mpr
    ((div_lt_iff₀ (by linarith : (0:ℝ)<q)).mpr (by linarith))
  rw [← one_div]
  exact (le_div_iff₀ a).mpr (by linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) (Nat.cast_nonneg q)])

include D in
theorem log_pos_scale (m : onset H ≤ M) : 0 < log (scale M) :=
  log_pos (by exact_mod_cast (show 1 < scale M by have := (onset_room D.large m).1;omega))

theorem Z_pos (m : onset H ≤ M) : 0 < D.Z (scale M) := by
  have h := D.large
  have a : 0 < D.width := (exp_pos _).trans D.endpoints.1
  have t : 0 < Local.constant H D.forbidden :=
    (exp_pos _).trans_le (Local.constant_bounds (by omega) D.small_primes).1
  have g : 0 < D.boost := lt_of_lt_of_le zero_lt_one D.boost_one
  have v : 0 < D.modulus := Q_pos _ _
  have u := D.log_pos_scale m
  have n := (onset_room h m).1
  have b : 0 < scale M := by omega
  unfold Z
  positivity
end
end Explicit.Design
