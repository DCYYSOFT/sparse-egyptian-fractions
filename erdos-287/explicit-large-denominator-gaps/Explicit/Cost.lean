import Explicit.Truncate
import Explicit.Harmonic
namespace Explicit.Sieve
open Finset Real
noncomputable section
variable {T : Finset ℕ} {w : ℕ → ℝ} {H : ℕ}

theorem survival {x : ℝ} (h : 0 ≤ x) (m : x ≤ 1/2) : exp (-2*x) ≤ 1-x := by
  rw [neg_mul,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  exact (show 1 ≤ (1-x)*(2*x+1) by nlinarith).trans
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))

theorem net_product (h : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1/2) (a : ∑ i ∈ T, w i ≤ 2*H) :
    exp (-4*H) ≤ ∏ i ∈ T, (1-w i) := by
  refine (exp_le_exp.mpr (show -4*(H:ℝ) ≤ -2 * ∑ i ∈ T, w i by linarith)).trans ?_
  rw [mul_sum,exp_sum]
  exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i m => survival (h i m).1 (h i m).2)

theorem five_pow (H : ℕ) : exp (15*H) ≤ 5^(10*H) := by
  have t : exp 3 ≤ 5^2 := by
    rw [show (3:ℝ) = ↑(3:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 3).trans (by norm_num)
  have z := pow_le_pow_left₀ (exp_pos _).le t (5*H)
  rw [← exp_nat_mul,← pow_mul] at z
  convert z using 2 <;> push_cast <;> ring

theorem tail_cost (h : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1/2) (a : ∑ i ∈ T, w i ≤ 2*H) :
    remainder T w (10*H) ≤ exp (-5*H) := by
  have b := (remainder_bounds (fun i m => ⟨(h i m).1, (h i m).2.trans (by norm_num)⟩) (10*H)).2
  have c : (∏ i ∈ T, (1+5*w i)) ≤ exp (10*H) := by
    refine le_trans ?_ (exp_le_exp.mpr (show 5 * ∑ i ∈ T, w i ≤ 10*H by linarith))
    rw [mul_sum,exp_sum]
    exact prod_le_prod₀ (fun i m => by linarith [(h i m).1]) (fun i m => by linarith [add_one_le_exp (5*w i)])
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 5^(10*H))
  refine (b.trans c).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (five_pow H) (exp_pos _).le)
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)
end
end Explicit.Sieve
