import Explicit.FourierCost
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
namespace Explicit
open Finset Real
open scoped ContDiff
noncomputable section
variable {f g : ℝ → ℝ} {x a b u v : ℝ} {n : ℕ}

theorem product_deriv (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h : ∀ j ≤ n, |iteratedDeriv j f x| ≤ u*a^j)
    (k : ∀ j ≤ n, |iteratedDeriv j g x| ≤ v*b^j) :
    |iteratedDeriv n (fun t => f t * g t) x| ≤ u*v*(a+b)^n := by
  rw [iteratedDeriv_fun_mul (hf.of_le (by simp)) (hg.of_le (by simp)),add_pow,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i m
  have s := h i (Nat.le_of_lt_succ (mem_range.mp m))
  have t := k (n-i) (Nat.sub_le n i)
  rw [mul_assoc,abs_mul,Nat.abs_cast,abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul s t (abs_nonneg _) ((abs_nonneg _).trans s))
    (Nat.cast_nonneg _)).trans ?_
  exact le_of_eq (by ring)

theorem decay_formula (n : ℕ) (p : 0 < a+x) :
    iteratedDeriv n (decay a) x = a*(-1)^n*n.factorial / (a+x)^(n+1) := by
  induction n generalizing x with
  | zero => simp [decay]
  | succ n ih =>
    have e : iteratedDeriv n (decay a) =ᶠ[nhds x]
        fun t => a*(-1)^n*n.factorial / (a+t)^(n+1) := by
      filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually
        (lt_mem_nhds p)] with t ht
      exact ih ht
    rw [iteratedDeriv_succ,e.deriv_eq]
    have d := (hasDerivAt_const x (a*(-1)^n*n.factorial)).div
      (((hasDerivAt_id' x).const_add a).pow (n+1)) (pow_ne_zero _ p.ne')
    erw [d.deriv,Nat.factorial_succ]
    push_cast
    simp only [Pi.pow_apply,Nat.add_sub_cancel,zero_mul,zero_sub,mul_one]
    field_simp
    ring
end
end Explicit
