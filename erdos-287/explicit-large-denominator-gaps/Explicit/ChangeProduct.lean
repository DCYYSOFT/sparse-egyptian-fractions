import Explicit.LocalChange
namespace Explicit.Local
open LargeGaps Finset
noncomputable section
variable {ι : Type*} (s : Finset ι) (f g : ι → ℂ)

theorem linear_ratio {w : ℝ} (p : 0 ≤ w) (a : ∑ i ∈ s, ‖f i‖ ≤ 1/4)
    (b : ∀ i ∈ s, ‖g i - f i‖ ≤ ‖f i‖ * w) :
    ‖(1+∑ i ∈ s, g i)/(∏ i ∈ s, (1+f i))-1‖ ≤
      2 * (∑ i ∈ s, ‖f i‖) * (w+∑ i ∈ s, ‖f i‖) := by
  obtain ⟨h,m⟩ := product_linear s f (by linarith)
  let P := ∏ i ∈ s, (1+f i)
  have l : 1/2 ≤ ‖P‖ := by
    have e := norm_sub_norm_le (1:ℂ) P
    rw [norm_one,norm_sub_rev] at e
    unfold P at *
    linarith
  have u : 0 < ‖P‖ := by linarith
  have v := (norm_sum_le _ _).trans (sum_le_sum b)
  rw [← sum_mul,sum_sub_distrib] at v
  rw [div_sub_one (norm_pos_iff.mp u),norm_div,div_le_iff₀ u,
    show 1+∑ i ∈ s, g i-P = (∑ i ∈ s, g i - ∑ i ∈ s, f i) -
      (P-1-∑ i ∈ s, f i) by ring]
  refine (norm_sub_le _ _).trans ?_
  have c : 0 ≤ ∑ i ∈ s, ‖f i‖ := sum_nonneg fun _ _ => norm_nonneg _
  have e := mul_le_mul_of_nonneg_left l
    (show 0 ≤ 2 * (∑ i ∈ s, ‖f i‖) * (w+∑ i ∈ s, ‖f i‖) by positivity)
  unfold P at *
  linarith
end
end Explicit.Local
