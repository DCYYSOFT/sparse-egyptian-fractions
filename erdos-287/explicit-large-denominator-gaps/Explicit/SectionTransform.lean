import Explicit.Section
namespace Explicit
open Geometry Finset LargeGaps MeasureTheory Filter Design
noncomputable section
variable {k H d : ℕ} {β : Type*} [MeasurableSpace β] {μ : Measure β}
variable (T : Transform (Label k) μ) (e : Order k H d)

theorem subprod (z : β) :
    (∏ i, ‖T.x z (e (.inl i))‖^2) ≤ ∏ j, ‖T.x z j‖^2 := by
  rw [← e.prod_comp (fun j => ‖T.x z j‖^2),Fintype.prod_sum_type]
  exact le_mul_of_one_le_right (prod_nonneg fun _ _ => sq_nonneg _)
    (one_le_prod₀ fun i _ => one_le_pow₀ ((T.hx z _).symm.le.trans (Complex.re_le_norm _)))

def sectionTransform : Transform (Fin (H-d)) μ where
  x z i := T.x z (e (.inl i))
  g := T.g
  xm i := T.xm _
  hx z i := T.hx _ _
  finite := T.finite
  moment := by
    apply T.moment.mono' (T.finite.aestronglyMeasurable.norm.mul
      (Finset.measurable_prod _ (fun i _ => (T.xm (e (.inl i))).norm.pow_const 2)).aestronglyMeasurable)
    filter_upwards with z
    change ‖‖T.g z‖*(∏ i, ‖T.x z (e (.inl i))‖^2)‖ ≤ ‖T.g z‖*(∏ i, ‖T.x z i‖^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ => sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (subprod T e z) (norm_nonneg _)

theorem section_inverse (r : Fin (H-d) → ℝ) :
    (sectionTransform T e).inverse r = T.inverse (join e r 0) := by
  apply integral_congr_ae
  filter_upwards with z
  simp only [sectionTransform]
  rw [← e.prod_comp (fun i => Complex.exp (-T.x z i * join e r 0 i)),Fintype.prod_sum_type]
  simp

theorem section_weight (z : β) :
    loneWeight (sectionTransform T e) H z ≤ loneWeight T H z := by
  have s : spike H ((sectionTransform T e).x z) ≤ spike H (T.x z) := by
    rw [spike,spike,← e.sum_comp (fun j => ‖T.x z j‖^(128*H)),Fintype.sum_sum_type]
    exact add_le_add le_rfl (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_left s (norm_nonneg _)) (subprod T e z)
    (prod_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (norm_nonneg _) (zero_le_one.trans (spike_ge _ _)))

theorem section_cost (h : Integrable (loneWeight T H) μ) :
    Integrable (loneWeight (sectionTransform T e) H) μ ∧
    (∫ z, loneWeight (sectionTransform T e) H z ∂μ) ≤ ∫ z, loneWeight T H z ∂μ := by
  have a := h.mono' (weight_meas (sectionTransform T e) H) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (weight_pos _ _ _)]
    exact section_weight T e z)
  exact ⟨a,integral_mono a h (section_weight T e)⟩
end
end Explicit
