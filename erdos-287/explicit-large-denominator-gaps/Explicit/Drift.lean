import Explicit.Indicator
namespace Explicit
open Finset
noncomputable section
def modes : Finset Freq := univ.erase 0

theorem marker_drift {S : Finset Vertex} (a : independent S) (n : S.card ≠ 7) :
    0.15 * ∑ j ∈ modes, ‖hat (marker S) j‖^2 ≤ 0.37 := by
  have b := graph_bound a
  have e := hat_energy (marker S)
  rw [← add_sum_erase _ _ (mem_univ 0),marker_sq,marker_zero,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] at e
  change (1-deficit S)^2 + (∑ j ∈ modes, ‖hat (marker S) j‖^2) = _ at e
  have u : 0.15*(G*(1-deficit S)-(1-deficit S)^2) ≤ 0.37 := by
    unfold G deficit
    generalize S.card = k at n b ⊢
    interval_cases k <;> norm_num at *
  linarith

theorem drift_paid {S : Finset Vertex} (a : independent S) (c t : Freq → ℝ)
    (h : ∀ j ∈ modes, ‖hat (marker startSet) j‖ ≤ c j)
    (ht : ∀ j ∈ modes, 0 ≤ t j ∧ t j ≤ 0.15) :
    ∑ j ∈ modes, t j * ‖hat (marker S) j‖^2 ≤
    (∑ j ∈ modes, t j * (c j)^2) + if S.card = 7 then 0 else 0.37 := by
  split_ifs with n
  · rw [add_zero]
    apply sum_le_sum
    intro j m
    rw [full_size a n]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h j m) _) (ht j m).1
  · apply le_add_of_nonneg_of_le (sum_nonneg (fun j m => mul_nonneg (ht j m).1 (sq_nonneg _)))
    apply le_trans _ (marker_drift a n)
    rw [mul_sum]
    exact sum_le_sum (fun j m => mul_le_mul_of_nonneg_right (ht j m).2 (sq_nonneg _))
end
end Explicit
