import Explicit.Cost
namespace Explicit.Sieve
open Finset Real
noncomputable section
variable {T : Finset ℕ} {w : ℕ → ℝ} {H : ℕ}

theorem bonferroni (h : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1) (H : ℕ) :
    partialProduct T w (10*H) ≤ ∏ i ∈ T, (1-w i) := by
  have t := (remainder_bounds h (10*H)).1
  rw [remainder,pow_mul,show (-1:ℝ)^10 = 1 by norm_num,one_pow,one_mul] at t
  exact sub_nonneg.mp t

theorem sieve_main (hp : 0 < H) (h : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1/2)
    (a : ∑ i ∈ T, w i ≤ 2*H) : exp (-4*H)/2 ≤ partialProduct T w (10*H) := by
  have t := tail_cost h a
  rw [remainder,pow_mul,show (-1:ℝ)^10 = 1 by norm_num,one_pow,one_mul] at t
  have b : 2 ≤ exp H := exp_one_gt_two.le.trans (exp_le_exp.mpr (by exact_mod_cast hp))
  have c := mul_le_mul_of_nonneg_right b (exp_pos (-5*H)).le
  rw [← exp_add,show (H:ℝ)+ -5*H = -4*H by ring] at c
  linarith only [net_product h a,t,c]

theorem error_sum (hp : 0 < H) (c : T.card ≤ 2*H^4) :
    (∑ S ∈ T.powerset, if S.card < 10*H then (H:ℝ)^S.card else 0) ≤
      3 * (2*(H:ℝ)^5)^(10*H) := by
  let d := 2*(H:ℝ)^5
  have hr : (1:ℝ) ≤ H := by exact_mod_cast hp
  have hd : 1 ≤ d := by unfold d; linarith [one_le_pow₀ hr (n := 5)]
  have dp : 0 < d := by linarith
  have r : (T.card:ℝ)*(H/d) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ dp]
    have g : (T.card:ℝ) ≤ 2*(H:ℝ)^4 := by exact_mod_cast c
    unfold d
    linarith [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg H)]
  have u : (∏ _i ∈ T, (1+(H:ℝ)/d)) ≤ 3 := by
    rw [prod_const]
    refine (pow_le_pow_left₀ (by positivity) (show 1+(H:ℝ)/d ≤ exp (H/d) by
      linarith [add_one_le_exp ((H:ℝ)/d)]) T.card).trans ?_
    rw [← exp_nat_mul]
    exact (exp_le_exp.mpr r).trans exp_one_lt_three.le
  rw [prod_one_add] at u
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u (pow_nonneg dp.le (10*H)))
  rw [sum_mul]
  refine sum_le_sum fun S _ => ?_
  rw [prod_const,div_pow]
  split
  next m =>
    exact (le_of_eq (div_mul_cancel₀ _ (pow_ne_zero S.card dp.ne')).symm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd m.le) (by positivity))
  next => positivity
end
end Explicit.Sieve
