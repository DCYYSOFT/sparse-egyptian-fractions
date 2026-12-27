import Explicit.Weight
namespace Explicit.Design
open Real Geometry
noncomputable section
variable {k H p M : ℕ} (D : Design k H p)
include D in
theorem window_log (m : onset H ≤ M) : 2*(H:ℝ)^6 < log (scale M) := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast D.large
  have h := D.large
  have a : (H:ℝ)^7 ≤ height H :=
    pow_le_pow_right₀ (by linarith) (by nlinarith : 7 ≤ 10000*H^2)
  have b : (1:ℝ) ≤ (H:ℝ)^6 := one_le_pow₀ (by linarith)
  have v : 2*(H:ℝ)^6 ≤ height H - 2 := by
    nlinarith [mul_le_mul_of_nonneg_left r (le_trans (by norm_num) b)]
  exact v.trans_lt ((lt_log_iff_exp_lt
    (by linarith [onset_lower m,exp_pos (height H - 2)])).mpr (onset_lower m))

theorem coord_large {n : ℕ} (m : onset H ≤ M) (h : n ∈ D.window (scale M)) (a : Label k) :
    1/2 < coord (scale M) (D.F n a) := by
  have g := D.log_pos_scale m
  have p : (0:ℝ) < scale M := by linarith [onset_lower m,exp_pos (height H - 2)]
  have t := log_lt_log (mul_pos p (exp_pos _)) (D.image_lower h a)
  rw [log_mul p.ne' (exp_pos _).ne',log_exp] at t
  rw [coord,lt_div_iff₀ g]
  linarith [D.window_log m]

set_option maxRecDepth 8192
theorem rough_aux {N F : ℕ} (f : F.Prime) (t : 1/2 < coord N F) : rough N F := by
  intro q u
  rw [f.primeFactors,Finset.mem_singleton] at u
  subst q
  exact lt_trans (by norm_num : (1:ℝ)/10^70 < 1/2) t

theorem prime_rough {n : ℕ} (m : onset H ≤ M) (h : n ∈ D.window (scale M))
    {a : Label k} (f : (D.F n a).Prime) : rough (scale M) (D.F n a) := by
  exact rough_aux f (D.coord_large m h a)
end
end Explicit.Design
