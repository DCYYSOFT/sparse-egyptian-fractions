import Explicit.PsiZeta
import Mathlib.NumberTheory.Chebyshev
namespace Explicit.Perron
open Real Finset Chebyshev ArithmeticFunction
noncomputable section
variable {q : ℕ}
def primeSum (χ : DirichletCharacter ℂ q) (T : ℝ) :=
  ∑ n ∈ Ioc 0 ⌊T⌋₊ with n.Prime, χ (n:ZMod q) * (Real.log n:ℂ)

theorem prime_diff (χ : DirichletCharacter ℂ q) (T : ℝ) :
    ‖(∑ n ∈ Ioc 0 ⌊T⌋₊, twisted χ n) - primeSum χ T‖ ≤ psi T - theta T := by
  have e : primeSum χ T = ∑ n ∈ Ioc 0 ⌊T⌋₊ with n.Prime, twisted χ n := by
    refine sum_congr rfl fun n t => ?_
    rw [twisted,vonMangoldt_apply_prime (mem_filter.mp t).2]
  rw [e,← sum_filter_add_sum_filter_not (Ioc 0 ⌊T⌋₊) Nat.Prime (twisted χ),add_sub_cancel_left]
  rw [psi_sub_theta_eq_sum_not_prime]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [twisted,norm_mul,Complex.norm_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)

theorem prime_diff_small (χ : DirichletCharacter ℂ q) {T B : ℝ} (t : 0 < T)
    (s : Scope B (log T)) :
    ‖(∑ n ∈ Ioc 0 ⌊T⌋₊, twisted χ n) - primeSum χ T‖ ≤ T * exp (-B/2) := by
  have l : 1 ≤ T := (log_nonneg_iff t).mp (by linarith [s.Xbig])
  refine (prime_diff χ T).trans ((le_abs_self _).trans
    ((abs_psi_sub_theta_le_sqrt_mul_log l).trans ?_))
  have a : √T = exp (log T / 2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos t];congr 1;ring
  have w : 2*log T ≤ exp (B/8) := by linarith [s.sizes.1,s.Xbig]
  rw [a,show 2*exp (log T/2)*log T = exp (log T/2)*(2*log T) by ring]
  refine (mul_le_mul_of_nonneg_left w (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_log t] 
  rw [log_exp,← exp_add,exp_le_exp]
  nlinarith [s.low,s.big]
end
end Explicit.Perron
