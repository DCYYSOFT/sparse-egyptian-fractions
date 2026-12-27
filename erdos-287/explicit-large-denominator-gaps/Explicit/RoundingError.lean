import Explicit.PairEstimate
import Explicit.LogRoom
namespace Explicit.Design
open Geometry Finset Real LargeGaps
noncomputable section
variable {k H p M B : ℕ} (D : Design k H p)

include D in
theorem rounding_small (m : onset H ≤ M) {R : ℝ}
    (a : exp (-((H:ℝ)^10)) ≤ R * (log (scale M))^H / scale M) :
    10^20 * (2 * (((scale M:ℝ)^delta)^4 * ((2:ℝ)^H)^2)) ≤ R := by
  have u : 0 < (scale M:ℝ) := lt_trans (exp_pos _) (onset_lower m)
  have v := D.log_pos_scale m
  have c := (div_le_iff₀ (by positivity : 0 < log (scale M)^H)).mpr
    ((le_div_iff₀ u).mp a)
  apply le_trans _ c
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp only [log_div (by positivity : exp (-((H:ℝ)^10)) * scale M ≠ 0)
    (by positivity : log (scale M)^H ≠ 0)]
  repeat rw [log_mul (by positivity) (by positivity)]
  simp only [log_pow,log_rpow u,log_exp]
  push_cast
  have t := log_losses (show (10000:ℝ) ≤ H by exact_mod_cast D.large) (log_room D.large m)
  have b : log 10 ≤ 4 := by
    have e := log_le_log (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) ≤ 2^4)
    rw [log_pow] at e
    push_cast at e
    linarith [log_two_lt_d9]
  unfold delta
  linarith [log_two_lt_d9]

theorem mass_rounding (m : onset H ≤ M) (l : 1940400 ≤ log H)
    (h : D.ceiling (scale M) ≤ B) :
    10^20 * |(D.weights l (scale M)).mass - D.width*scale M/D.modulus *
      signedMean false (D.poolAt B) (D.tailIntegral l) (log (scale M))⁻¹| ≤ (D.energy m l).I := by
  have n : 1 < scale M := lt_of_lt_of_le (by decide) (onset_room D.large m).1
  have t := (D.mass_error l _ h).trans (mul_le_mul_of_nonneg_left (D.pair_sum l n B) (by norm_num))
  exact (mul_le_mul_of_nonneg_left t (by positivity)).trans
    (D.rounding_small m (D.relative_all m l _ (by simp)))
end
end Explicit.Design
