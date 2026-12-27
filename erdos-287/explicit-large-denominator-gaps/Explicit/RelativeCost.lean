import Explicit.PrimeCost
namespace Explicit.Distribution
open Real
noncomputable section
variable {H M : ℕ}

theorem saving_ten (h : 10000 ≤ H) (m : onset H ≤ M) :
    10000*(H:ℝ)^10 ≤ Z (scale M) := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (H:ℝ)^10)).trans ?_
  rw [mul_comm,← pow_succ]
  exact (pow_le_pow_right₀ (by linarith) (by decide : 11 ≤ 100)).trans (Z_room h m).1

theorem relative_cost (h : 10000 ≤ H) (m : onset H ≤ M) {W : ℝ}
    (v : exp (-((H:ℝ)^10)) ≤ W * (log (scale M))^H / scale M) :
    10^18*((1+log (scale M))^(8*H) * (2*(scale M*exp (-Z (scale M)/10)))) ≤ W := by
  have e := Design.log_ten h m
  have z := saving_ten h m
  have n := scale_pos h m
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have g := pow_le_pow_left₀ (by norm_num) r 10
  have c : 2*10^18 ≤ exp (Z (scale M)/10000) := by
    linarith only [z,g,add_one_le_exp (Z (scale M)/10000)]
  have j := log_absorb h m le_rfl (j := 8*H+H) (by
    push_cast
    exact (by nlinarith : 8*(H:ℝ)+H ≤ (H:ℝ)^2).trans (pow_le_pow_right₀ (by linarith) (by decide)))
  have p : 0 < log (scale M) := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos p H)
  refine le_trans ?_ ((le_div_iff₀ n).mp v)
  have b := mul_le_mul c j (pow_nonneg (by linarith) _) (exp_pos _).le
  rw [pow_add] at b
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le
    (le_add_of_nonneg_left zero_le_one) H)
    (pow_nonneg (by linarith : 0 ≤ 1+log (scale M)) (8*H))
  have f := (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2*10^18)).trans b
  have k := mul_le_mul_of_nonneg_right f (exp_pos (-Z (scale M)/10)).le
  rw [← exp_add,← exp_add] at k
  have w := k.trans (exp_le_exp.mpr (by linarith only [z,g] :
    Z (scale M)/10000 + Z (scale M)/10000 + -Z (scale M)/10 ≤ -((H:ℝ)^10)))
  linarith only [mul_le_mul_of_nonneg_right w n.le]
end
end Explicit.Distribution
