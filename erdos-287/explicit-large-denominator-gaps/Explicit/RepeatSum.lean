import Explicit.RepeatCost
namespace Explicit.Design
open Real Geometry Products Finset
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
open Distribution in
theorem repeat_sum (m : onset H ≤ M) (a : Label k) (G : ℕ → ℝ)
    (h : ∀ n ∈ D.repeats (scale M) a, |G n| ≤ exp (Distribution.Z (scale M))) :
    |∑ n ∈ D.repeats (scale M) a, (D.sieveSum l (scale M) n)^2*G n| ≤
      scale M*exp (-Distribution.Z (scale M)) := by
  classical
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (D.repeat_cost m a))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun n i => ?_
  rw [abs_mul,abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (D.sieve_point l m
    (mem_filter.mp (mem_filter.mp i).1).1) 2) (h n i) (abs_nonneg _) (sq_nonneg _)

open Distribution in
theorem repeat_relative (h : 10000 ≤ H) (m : onset H ≤ M) {W : ℝ}
    (v : exp (-((H:ℝ)^10)) ≤ W * (log (scale M))^H / scale M) :
    10^50*(scale M*exp (-Distribution.Z (scale M))) ≤ W := by
  have e := relative_cost (H := H) (by assumption) m v
  let B := Distribution.Z (scale M)
  have a : 10^150 ≤ B/10000 := room (by assumption) m
  have j : 10^50 ≤ exp (B/2) := by linarith only [a,add_one_le_exp (B/2)]
  have t := mul_le_mul_of_nonneg_right j (exp_pos (-B)).le
  rw [← exp_add] at t
  have q := t.trans (exp_le_exp.mpr (by linarith : B/2 + -B ≤ -B/10))
  have r := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) (scale M))
  rw [mul_left_comm] at r
  refine r.trans (le_trans ?_ e)
  have z : 1 ≤ (1+log (scale M))^(8*H) := one_le_pow₀ (by linarith [log_natCast_nonneg (scale M)])
  have y : 0 ≤ (scale M:ℝ)*exp (-B/10) := by positivity
  unfold B at *
  linarith only [y,mul_le_mul_of_nonneg_right z y]
end
end Explicit.Design
