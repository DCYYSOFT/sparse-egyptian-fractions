import LargeGaps.Frequency
namespace LargeGaps
open Finset
open scoped SchwartzMap

theorem truncate (S : Finset ℤ) (f : ℤ → ℂ) {K : ℝ} (nk : 0 ≤ K)
    (h : ∀ l ∉ S, ‖f l‖ ≤ K*(1/(l:ℝ)^2)) :
    ‖(∑' l, f l) - ∑ l ∈ S, f l‖ ≤ K*∑' l : ℤ, 1/(l:ℝ)^2 := by
  let g (l : ℤ) := if l ∈ S then f l else 0
  have zero : ∀ l ∉ S, g l = 0 := fun _ hl => ite_eq_right hl
  have sg : Summable g := summable_of_ne_finset_zero zero
  have u : Summable (fun l : ℤ => K*(1/(l:ℝ)^2)) :=
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))).mul_left K
  have e (l : ℤ) : ‖f l - g l‖ ≤ K*(1/(l:ℝ)^2) := by
    by_cases hl : l ∈ S
    · simp only [g,ite_eq_left hl,sub_self,norm_zero]; positivity
    rw [zero _ hl,sub_zero]
    exact h _ hl
  have sh := Summable.of_nonneg_of_le (fun i => norm_nonneg _) e u
  have small : ∑' l, g l = ∑ l ∈ S, f l := by
    rw [tsum_eq_sum zero]
    exact sum_congr rfl fun i hi => ite_eq_left hi
  rw [show (∑' l, f l) = ∑' l, (f l - g l + g l) by simp]
  rw [sh.of_norm.tsum_add sg,small,add_sub_cancel_right]
  apply (norm_tsum_le_tsum_norm sh).trans
  rw [← tsum_mul_left]
  exact sh.tsum_le_tsum e u
end LargeGaps
