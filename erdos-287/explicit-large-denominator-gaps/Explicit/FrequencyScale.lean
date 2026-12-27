import Explicit.LogRoom
namespace Explicit
open Real
variable {H M : ℕ}

theorem frequency_room (h : 10000 ≤ H) (m : onset H ≤ M) :
    (H:ℝ)^16 ≤ log (scale M) := by
  have b : (10000:ℝ) ≤ H := by exact_mod_cast h
  have a : (H:ℝ)^17 ≤ height H :=
    pow_le_pow_right₀ (by linarith) (by nlinarith : 17 ≤ 10000*H^2)
  have t := log_le_log (exp_pos _) (onset_lower m).le
  rw [log_exp] at t
  have u : (1:ℝ) ≤ (H:ℝ)^16 := one_le_pow₀ (by linarith)
  linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ (H:ℝ)^16 by positivity)]

theorem frequency_error {L x : ℝ} (b : 10000 ≤ x) (a : x^16 ≤ L) :
    10000*x^6*(L⁻¹*(2*L^(1/8:ℝ))) ≤ L^(-(3/8):ℝ) ∧ L^(-(3/8):ℝ) ≤ 1 := by
  have g : 1 ≤ x := by linarith
  have c := (one_le_pow₀ g).trans a
  have l : 0 < L := by linarith
  have t : 20000*x^6 ≤ L^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    have p : 20000 ≤ x^2 := by nlinarith
    have z := pow_le_pow_left₀ (by norm_num) p 2
    linarith [mul_le_mul_of_nonneg_right z (show 0 ≤ x^12 by positivity)]
  refine ⟨?_,Real.rpow_le_one_of_one_le_of_nonpos c (by norm_num)⟩
  rw [show 10000*x^6*(L⁻¹*(2*L^(1/8:ℝ))) = 20000*x^6*(L⁻¹*L^(1/8:ℝ)) by ring]
  apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ L⁻¹*L^(1/8:ℝ))).trans
  rw [← Real.rpow_neg_one,← Real.rpow_add l,← Real.rpow_add l]
  norm_num
end Explicit
