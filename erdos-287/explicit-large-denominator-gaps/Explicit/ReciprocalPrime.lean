import Explicit.ReciprocalError
namespace Explicit.Products
open Real Design Distribution Finset
noncomputable section
variable {H M : ℕ} {a b : ℝ}

def primeMass (a b : ℝ) := ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊ with n.Prime, (1:ℝ)/n

theorem reciprocal_prime (h : 10000 ≤ H) (m : onset H ≤ M) (s : Strip (scale M) a b) :
    |primeMass a b - log (log b / log a)| ≤ exp (-Y (scale M)/4) := by
  have e : primeMass a b =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, reciprocal n * thetaWeight n := by
    rw [primeMass,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases g : n.Prime
    · have t := log_pos (show (1:ℝ) < n by exact_mod_cast g.one_lt)
      rw [ite_eq_left g,thetaWeight,ite_eq_left g,reciprocal,mul_inv,mul_assoc,inv_mul_cancel₀ t.ne',mul_one,one_div]
    · simp [thetaWeight,g]
  rw [e]
  refine (reciprocal_error h m s).trans ?_
  have w : Z (scale M) ≤ Y (scale M) := (shift_box h m).2.1
  have g := Z_lower h m
  have v := log_small h m
  have u := mul_le_mul_of_nonneg_right (tiny_const h m) (exp_pos (Z (scale M)/10000)).le
  have a' : 2+4*log (scale M) ≤ exp (Y (scale M)/12) := by
    rw [← exp_add] at u
    exact (by linarith [Design.log_ten h m] :
      2+4*log (scale M) ≤ 100*exp (Z (scale M)/10000)).trans
      (u.trans (exp_le_exp.mpr (by linarith)))
  exact (mul_le_mul_of_nonneg_right a' (exp_pos _).le).trans_eq (by rw [← exp_add];congr 1;ring)

theorem scale_mass (h : 10000 ≤ H) (m : onset H ≤ M) (l : 1/10^70 ≤ a) (s : a ≤ b) (u : b ≤ 2) :
    |primeMass ((scale M:ℝ)^a) ((scale M:ℝ)^b) - log (b/a)| ≤ exp (-Y (scale M)/4) := by
  have p := scale_pos h m
  have t : 0 < log (scale M) := by linarith [Design.log_ten h m]
  have v : Strip (scale M) ((scale M:ℝ)^a) ((scale M:ℝ)^b) := by
    refine ⟨by positivity,?_,rpow_le_rpow_of_exponent_le ((log_nonneg_iff p).mp t.le) s,?_⟩
    · rw [log_rpow p]
      linarith [mul_le_mul_of_nonneg_right l t.le]
    · rw [log_rpow p]
      exact mul_le_mul_of_nonneg_right u t.le
  have y := reciprocal_prime h m v
  rwa [log_rpow p,log_rpow p,mul_div_mul_right _ _ t.ne'] at y
end
end Explicit.Products
