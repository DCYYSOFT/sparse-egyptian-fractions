import Explicit.Local
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*} (P : Probability Ω)
theorem norm_control (j : Freq) : ∑ i, |controlWeights j i| ≤ 3.3 := by
  unfold controlWeights
  rw [l1_lifted]
  have a : (l1Int (row (isDC j)):ℝ) ≤ 33000000 := by exact_mod_cast (row_bounds _).1
  linarith

theorem mixed_approx {f : Entry → ℝ}
    (h : ∀ i, |f i - primeValue i| ≤ 0.0000001) (j : Freq) :
    ∑ i, controlWeights j i * f i ≤ mixCeil j + 0.00000033 := by
  rw [← sub_le_iff_le_add',← prime_control j,← sum_sub_distrib]
  have t (i : Entry) (_ : i ∈ univ) :
      controlWeights j i * f i - controlWeights j i * primeValue i ≤ |controlWeights j i| * 0.0000001 := by
    rw [← mul_sub]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))
  refine (sum_le_sum t).trans ?_
  rw [← sum_mul]
  linarith [norm_control j]

theorem local_mix {k B : ℝ} (hB : 132.23535 ≤ B) (X : Ω → ℝ) (U : Entry → Ω → ℝ)
    (h : ∀ a, |k*B*P.cov X (U a) - primeValue a| ≤ 0.0000001)
    (j : Freq) :
    k * P.cov X (combine (controlWeights j) U) ≤ mixCeil j / 132.235 := by
  have t := mixed_approx h j
  simp only [mul_left_comm (controlWeights j _) (k*B),← mul_sum,← P.cov_linear] at t
  rw [← mul_le_mul_iff_left₀ (show 0 < B by linarith)]
  unfold mixCeil at *
  split_ifs at * <;> linarith
end
end Explicit
