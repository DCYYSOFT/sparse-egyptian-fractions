import Explicit.LongPair
import LargeGaps.Trilinear
namespace Explicit
open Real Finset Products
noncomputable section
variable {n p : ℕ}
theorem divisor_local (h : p.Prime) (a : ℕ) :
    log ((a:ℝ)+1) ≤ 100 + log ((p:ℝ)^a)/10^20 := by
  have b : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have u : 1/2 ≤ log p := by linarith [log_two_gt_d9,log_le_log (by norm_num) b]
  have t := add_one_le_exp (log ((p:ℝ)^a)/10^20)
  have v : (a:ℝ)+1 ≤ 10^21 * exp (log ((p:ℝ)^a)/10^20) := by
    have y := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) a)
    rw [log_pow] at t ⊢
    linarith
  refine (log_le_log (by positivity) v).trans ?_
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow]
  have g := log_le_log (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) ≤ 2^4)
  rw [log_pow] at g
  norm_num at g ⊢
  linarith [log_two_lt_d9]

theorem divisor_log (h : 0 < n) :
    log (n.divisors.card:ℝ) ≤ n.primeFactors.card*100 + log n/10^20 := by
  let a := n.factorization
  have prod : ∏ p ∈ n.primeFactors, (p:ℝ)^(a p) = n := by
    exact_mod_cast (show ∏ p ∈ n.primeFactors, p^(a p) = n by
      simpa [Finsupp.prod,a] using Nat.prod_factorization_pow_eq_self h.ne')
  have v := sum_le_sum (s := n.primeFactors) fun p i =>
    divisor_local (Nat.prime_of_mem_primeFactors i) (a p)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,← log_prod
    (fun p i => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors i).ne_zero)),
    prod] at v
  rw [Nat.card_divisors h.ne',Nat.cast_prod,log_prod (fun _ _ => by positivity)]
  push_cast
  exact v
end
end Explicit
