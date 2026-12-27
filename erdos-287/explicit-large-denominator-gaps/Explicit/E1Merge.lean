import Explicit.LogAbsorb
namespace Explicit.Distribution
open LargeGaps Real Finset
noncomputable section
variable {H M R : ℕ} {I : Finset PrimitiveChar}

theorem restore (h : 10000 ≤ H) (m : onset H ≤ M) (q : R ≤ scale M)
    (u : ∀ x ∈ I, x.q ≤ R) (F : PrimitiveChar → ℝ) (n : ∀ x ∈ I, 0 ≤ F x)
    (a : ∑ x ∈ I, F x / x.q ≤ scale M * exp (-Z (scale M)/2))
    (b : ∑ x ∈ I, F x ^ 2 ≤ (scale M:ℝ)^2 * exp (Z (scale M)/10)) :
    ∑ x ∈ I, conductorWeight H x.q * F x ≤ scale M * exp (-Z (scale M)/5) := by
  have v := weighted_fourth u H F n
  have e := mul_le_mul (weight_absorb h m q) b (sum_nonneg fun _ _ => sq_nonneg _) (exp_pos _).le
  have w := pow_le_pow_left₀ (sum_nonneg fun x t => div_nonneg (n x t) (Nat.cast_nonneg _)) a 2
  apply le_of_not_gt
  intro g
  have t := pow_lt_pow_left₀ g (by positivity) (by decide : 4 ≠ 0)
  apply t.not_ge
  refine v.trans ((mul_le_mul w e (mul_nonneg (pow_nonneg
    (by linarith [log_natCast_nonneg R]) _) (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)).trans ?_)
  rw [mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul]
  rw [mul_left_comm (exp (Z (scale M)/10000)),mul_mul_mul_comm,← pow_add,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  push_cast
  linarith [Z_lower h m]

theorem merge (h : 10000 ≤ H) (m : onset H ≤ M) (q : R ≤ scale M)
    (u : ∀ x ∈ I, x.q ≤ R) (F : PrimitiveChar → ℝ) (n : ∀ x ∈ I, 0 ≤ F x)
    (a : ∑ x ∈ I with ¬(x.q:ℝ) ≤ exp (Z (scale M)), F x / x.q ≤ scale M * exp (-Z (scale M)/2))
    (b : ∑ x ∈ I, F x ^ 2 ≤ (scale M:ℝ)^2 * exp (Z (scale M)/10))
    (c : ∑ x ∈ I with (x.q:ℝ) ≤ exp (Z (scale M)), conductorWeight H x.q * F x ≤
      scale M * exp (-Y (scale M)/5)) :
    ∑ x ∈ I, conductorWeight H x.q * F x ≤ scale M * exp (-Z (scale M)/10) := by
  have w := restore h m q (fun x t => u x (mem_filter.mp t).1) F
    (fun x t => n x (mem_filter.mp t).1) a
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans b)
  rw [← sum_filter_add_sum_filter_not I (fun x => (x.q:ℝ) ≤ exp (Z (scale M)))]
  refine (add_le_add c w).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have d := (shift_box h m).2.1
  have e : 2 ≤ exp (Z (scale M)/10) := by linarith [Z_lower h m,add_one_le_exp (Z (scale M)/10)]
  refine (add_le_add (exp_le_exp.mpr (by linarith : -Y (scale M)/5 ≤ -Z (scale M)/5)) le_rfl).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans_eq (by rw [← exp_add];congr 1;ring)
end
end Explicit.Distribution
