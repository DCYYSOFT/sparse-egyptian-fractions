import Explicit.Leibniz
namespace Explicit.Smoothing
open Real Filter
open scoped ContDiff
noncomputable section
variable {a x : ℝ} {n j : ℕ}

theorem decay_deriv (p : 0 < a) (h : -(a/2) ≤ x) (u : j ≤ n) :
    |iteratedDeriv j (decay a) x| ≤ 2*(2*n/a)^j := by
  have b : 0 < a+x := by linarith
  have c : (j.factorial:ℝ) ≤ (n:ℝ)^j := by
    exact_mod_cast (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left u j)
  rw [decay_formula _ b,abs_div,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
    Nat.abs_cast,abs_of_pos p,abs_of_pos (pow_pos b _),pow_succ]
  rw [show a*j.factorial / ((a+x)^j*(a+x)) =
    a/(a+x) * (j.factorial / (a+x)^j) by rw [div_mul_div_comm,mul_comm (a+x)]]
  refine mul_le_mul ((div_le_iff₀ b).mpr (by linarith)) ?_ (by positivity) (by norm_num)
  refine (div_le_div_of_nonneg_right c (by positivity : 0 ≤ (a+x)^j)).trans ?_
  rw [← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ b p]
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

def leftStep (a : ℝ) (n : ℕ) (x : ℝ) := step 0 (a/2) n (-x)
def safeDecay (a : ℝ) (n : ℕ) (x : ℝ) := decay a x * leftStep a n x

theorem left_diff (a : ℝ) (n : ℕ) : ContDiff ℝ ∞ (leftStep a n) :=
  (step_diff _ _ _).comp contDiff_id.neg

theorem safe_zero (p : 0 < a) (q : 0 < n) (h : x ≤ -(a/2)) : safeDecay a n x = 0 := by
  rw [safeDecay,leftStep,step_zero (by linarith : 0 < a/2) q (by linarith : a/2 ≤ -x),mul_zero]

theorem safe_diff (p : 0 < a) (q : 0 < n) : ContDiff ℝ ∞ (safeDecay a n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases m : x < -(a/2)
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds m] with y h
    exact safe_zero p q (le_of_lt h)
  · exact (contDiffAt_const.div (contDiffAt_const.add contDiffAt_id)
      (by linarith : a+x ≠ 0)).mul (left_diff a n).contDiffAt

theorem safe_bound (p : 0 < a) (q : 0 < n) (u : j ≤ n) (x : ℝ) :
    |iteratedDeriv j (safeDecay a n) x| ≤ 2*(10*n/a)^j := by
  by_cases m : x < -(a/2)
  · have e : safeDecay a n =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds m] with y h
      exact safe_zero p q (le_of_lt h)
    rw [e.iteratedDeriv_eq j]
    simp only [iteratedDeriv_const]
    split <;> simp <;> positivity
  · have h : ContDiffAt ℝ ∞ (decay a) x := contDiffAt_const.div
      (contDiffAt_const.add contDiffAt_id) (by linarith : a+x ≠ 0)
    have b (i : ℕ) (v : i ≤ j) : |iteratedDeriv i (leftStep a n) x| ≤ 1*(8*n/a)^i := by
      unfold leftStep
      rw [iteratedDeriv_comp_neg,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
        show 8*(n:ℝ)/a = 4*n/(a/2-0) by ring]
      exact mul_le_mul_of_nonneg_left (step_deriv (by linarith) q (v.trans u) _) zero_le_one
    have z := product_deriv h (left_diff a n).contDiffAt
      (fun i v => decay_deriv p (le_of_not_gt m) (v.trans u)) b
    rw [mul_one,show 2*(n:ℝ)/a+8*n/a = 10*n/a by ring] at z
    exact z
end
end Explicit.Smoothing
