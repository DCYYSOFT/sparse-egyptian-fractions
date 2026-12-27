import Explicit.LongSize
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound
noncomputable section
variable {H M A B R : ℕ} {l u : ℝ} {I : Finset PrimitiveChar}

theorem long_num (h : 10000 ≤ H) (m : onset H ≤ M) (s : LongRange (scale M) A B R)
    {a b : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b)
    (i : a ≤ √A * exp (Z (scale M)/100)) (j : b ≤ √B * exp (Z (scale M)/100)) :
    200*(1+log B)*(a*b)*(√((A:ℝ)*B)/R + √A + √B + R) ≤
      scale M * exp (-9*Z (scale M)/10) := by
  have w := Z_lower h m
  have z : 0 ≤ Z (scale M) := by linarith
  have c : 1+log B ≤ exp (Z (scale M)/10000) := by
    linarith [s.log_right z,log_small h m]
  have d := mul_le_mul i j nb (by positivity)
  rw [mul_mul_mul_comm,← sqrt_mul (Nat.cast_nonneg A),← exp_add] at d
  have g := d.trans (mul_le_mul_of_nonneg_right s.root_prod (exp_pos _).le)
  have e := mul_le_mul (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 200))
    g (mul_nonneg na nb) (by positivity)
  refine (mul_le_mul e (s.four z) (by positivity) (by positivity)).trans ?_
  have k : 800 ≤ exp (Z (scale M)/20) := by
    have y := tiny_const h m
    have o := pow_le_pow_left₀ (by norm_num) y 2
    rw [← exp_nat_mul] at o
    exact (show (800:ℝ) ≤ 100^2 by norm_num).trans (o.trans
      (exp_le_exp.mpr (by push_cast;linarith)))
  rw [mul_assoc (200:ℝ),mul_assoc (200:ℝ),mul_left_comm _ (4:ℝ),← mul_assoc (200:ℝ) 4,
    show (200:ℝ)*4=800 by norm_num]
  refine (mul_le_mul_of_nonneg_right k (by positivity)).trans ?_
  conv_rhs => lhs;rw [← exp_log (scale_pos h m)]
  simp only [← exp_add,exp_le_exp]
  linarith
end
end Explicit.Distribution
