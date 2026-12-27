import Explicit.SharpBlock
import Mathlib.Analysis.SpecialFunctions.Log.Base
namespace Explicit.SieveBound
open LargeGaps Finset Real
noncomputable section
variable {R A B : ℕ} {I : Finset PrimitiveChar}

theorem natlog_le (B : ℕ) : (Nat.log 2 B:ℝ)+2 ≤ 2*(1+log B) := by
  have e := Real.natLog_le_logb B 2
  rw [Real.logb] at e
  norm_num at e
  have v := log_two_gt_d9
  rw [le_div_iff₀ (by linarith : (0:ℝ) < log 2)] at e
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 B)]

theorem cost_le (R A : ℕ) : cost R A ≤ 5*((R:ℝ)+√A) := by
  unfold cost
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) A),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (Real.sqrt_nonneg A)]

theorem shell (p : 0 < R) (u : ∀ x ∈ I, R ≤ 2*x.q ∧ x.q ≤ R)
    (z y : ℕ → ℂ) (S T : Finset ℕ) {l r : ℕ} (v : l ≤ r)
    (a : ∀ m ∈ S, 0 < m ∧ m ≤ A) (b : ∀ n ∈ T, 0 < n ∧ n ≤ B) :
    ∑ x ∈ I, ‖sharpBlock S T z y l r x‖ / x.q ≤
      200*(1+log B)*(size S z * size T y) *
        (√((A:ℝ)*B)/R + √A + √B + R) := by
  have rp : (0:ℝ) < R := by exact_mod_cast p
  have c := sharp_cost p (fun x t => (u x t).2) z y S T v a b
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left c
    (by positivity : 0 ≤ 2/(R:ℝ))) ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro x t
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← one_div,div_le_div_iff₀ (by exact_mod_cast x.pos : (0:ℝ)<x.q) rp,one_mul]
    exact_mod_cast (u x t).1
  have e := mul_le_mul (cost_le R A) (cost_le R B) (cost_nn _ _) (by positivity)
  have w := mul_le_mul (mul_le_mul_of_nonneg_left (natlog_le B) (by norm_num : (0:ℝ)≤2))
    e (mul_nonneg (cost_nn _ _) (cost_nn _ _)) (by linarith [log_natCast_nonneg B])
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w
    (mul_nonneg (size_nn S z) (size_nn T y))) (by positivity : 0 ≤ 2/(R:ℝ))).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg A)]
  field_simp
  ring
end
end Explicit.SieveBound
