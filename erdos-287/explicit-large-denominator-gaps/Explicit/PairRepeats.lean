import Explicit.PairRepeatCost
namespace Explicit.Design
open Real Geometry Products Finset Mark Distribution
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable {a b : Label k}
theorem pair_repeats (m : onset H ≤ M) (h : a ≠ b) (w : ShortChoice) (f : ℕ → ℝ)
    (c : ∀ n ∈ D.grid (scale M), |f n| ≤ exp (10^76)) :
    |∑ n ∈ D.repeats (scale M) a, (D.pairWeights l (scale M) h).w n *
      (f n*w.test D (scale M) b n)| ≤ scale M*exp (-Distribution.Z (scale M)) := by
  classical
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (D.pair_repeat_cost m a))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun n i => ?_
  have g := (mem_filter.mp i).1
  let E := exp (log (scale M)/10^76)
  have r : exp (10^76)*8 ≤ exp (Distribution.Z (scale M)) := by
    refine (mul_le_mul_of_nonneg_left (show (8:ℝ) ≤ exp 8 by linarith [add_one_le_exp 8])
      (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [room D.large m]
  rw [abs_mul,abs_mul,pairWeights,abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
    (D.removed_point l m (mem_filter.mp g).1 (D.twoOrder h)) 2)
    (mul_le_mul (c n g) (D.test_point l m g b w) (abs_nonneg _) (exp_pos _).le)
    (by positivity) (sq_nonneg _)).trans ?_
  exact le_trans (le_of_eq (by ring : E^2*(exp (10^76)*(8*E^2)) = E^4*(exp (10^76)*8)))
    (mul_le_mul_of_nonneg_left r (by positivity))
end
end Explicit.Design
