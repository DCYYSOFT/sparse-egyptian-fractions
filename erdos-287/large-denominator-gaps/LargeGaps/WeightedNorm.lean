import LargeGaps.TotalError
namespace LargeGaps
open Finset

theorem weighted_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) (z : ι → ℂ)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, x i ≠ 0 → (∑ j, |x j|)*‖z i‖ ≤ B) :
    ‖∑ i, (x i:ℂ)*z i‖ ≤ B := by
  classical
  by_cases zero : ∀ i, x i = 0
  · simpa [zero] using hb
  push Not at zero
  obtain ⟨i,hi⟩ := zero
  have hp := sum_pos' (s := univ) (f := fun j => |x j|) (fun _ _ => abs_nonneg _)
    ⟨i,mem_univ i,abs_pos.mpr hi⟩
  apply (norm_sum_le _ _).trans
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum,sum_mul (s := univ)]
  apply sum_le_sum
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm]
  by_cases t : x j = 0
  · simp [t]
  exact mul_le_mul_of_nonneg_left (h j t) (abs_nonneg _)
end LargeGaps
