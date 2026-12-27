import Explicit.Linear
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*} (P : Probability Ω)
theorem scaled_form (c : ℝ) (M : Entry → Entry → ℝ) (z : Entry → ℝ) :
    form (fun i j => c * M i j) z = c * form M z := by
  simp only [form,mul_sum,mul_left_comm c]

theorem local_variance {k B : ℝ} (hk : 0 < k) (hB : 132.235 ≤ B)
    (U : Entry → Ω → ℝ)
    (h : ∀ a b, |k*B*P.cov (U a) (U b) - entry a b| ≤ 0.0000002)
    (j : Freq) :
    k * P.cov (combine (residualWeights j) U) (combine (residualWeights j) U)
      ≤ (quadCeil j + 0.000005) / 132.235 := by
  have a := diagonal_error h j
  rw [scaled_form (k*B) (fun a b => P.cov (U a) (U b)),← P.cov_form] at a
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<132.235)]
  have p : 0 ≤ P.cov (combine (residualWeights j) U) (combine (residualWeights j) U) := by
    generalize combine (residualWeights j) U = X
    rw [← P.centered_left,← P.centered_right,← P.const 0]
    apply P.mono
    intro n _
    exact mul_self_nonneg _
  exact (mul_le_mul_of_nonneg_left hB (mul_nonneg hk.le p)).trans (by linarith)

def primeValue (a : Entry) : ℝ := if a.val < 5 then 1 else 0
theorem prime_control (j : Freq) :
    ∑ a, controlWeights j a * primeValue a = mixCeil j := by
  have h (a : Entry) : controlWeights j a * primeValue a =
      (if a = 1 then controlWeights j 1 else 0) +
      (if a = 3 then controlWeights j 3 else 0) +
      (if a = 4 then controlWeights j 4 else 0) := by
    by_cases p : a.val < 5
    · have t : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := (by decide +kernel : ∀ x : Entry, x.val < 5 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) a p
      rcases t with rfl|rfl|rfl|rfl|rfl <;> norm_num [primeValue]
      all_goals unfold controlWeights lifted row; split <;> norm_num [ctrl0,ctrl3]
    simp [primeValue,p,show a ≠ 1 by intro t; subst a; exact p (by decide),show a ≠ 3 by intro t; subst a; exact p (by decide),show a ≠ 4 by intro t; subst a; exact p (by decide)]
  simp only [h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,control_sum]
end
end Explicit
