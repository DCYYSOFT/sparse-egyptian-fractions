import Explicit.EulerSum
namespace Explicit.Local
open Real Finset
noncomputable section
variable {H E : ℕ}
def factor (H E n : ℕ) :=
  if n.Prime ∧ ¬n ∣ E then (1-H*(1/(n:ℝ)))/(1-1/(n:ℝ))^H else 1

theorem factor_eq (h : 2 ≤ H) (e : ∀ q : ℕ, q.Prime → q ≤ H^2 → q ∣ E)
    (n : ℕ) : factor H E n = exp (-term H E n) := by
  unfold factor term
  split
  next a =>
    have b : H^2 < n := lt_of_not_ge (fun u => a.2 (e _ a.1 u))
    have g : (H:ℝ) < n := by exact_mod_cast (show H < n by nlinarith)
    have u : (1:ℝ) < n := by exact_mod_cast a.1.one_lt
    have p : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ)<n)).mpr (by linarith))
    have q : 0 < 1-H*(1/(n:ℝ)) := by
      rw [sub_pos,mul_one_div,div_lt_iff₀ (by linarith : (0:ℝ)<n)]
      linarith
    rw [loss,neg_sub,exp_sub,exp_log q,← log_pow,exp_log (pow_pos p _)]
  next => simp

theorem euler_product (h : 2 ≤ H) (e : ∀ q : ℕ, q.Prime → q ≤ H^2 → q ∣ E) :
    HasProd (factor H E) (constant H E) := by
  have s := (summable_of_sum_range_le (fun n => (term_bound h e n).1) (range_bound h e)).hasSum
  have t := (continuous_exp.tendsto _).comp s.neg
  unfold HasProd constant
  simpa only [Function.comp_def,funext (factor_eq h e),exp_sum] using t
end
end Explicit.Local
