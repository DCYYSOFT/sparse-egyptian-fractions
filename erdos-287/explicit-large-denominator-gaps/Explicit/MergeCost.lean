import Explicit.MergeTransform
import Explicit.RotateCost
namespace Explicit
open LargeGaps MeasureTheory Finset Filter Design
noncomputable section
variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
variable (T : Transform ι μ) (U : Transform κ ν) (H : ℕ)

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem merge_weight (z : α × β) :
    loneWeight (mergeTransform T U) H z ≤ loneWeight T H z.1 * loneWeight U H z.2 := by
  have e : spike H ((mergeTransform T U).x z) ≤ spike H (T.x z.1) * spike H (U.x z.2) := by
    have a := mul_nonneg (sub_nonneg.mpr (spike_ge H (T.x z.1)))
      (sub_nonneg.mpr (spike_ge H (U.x z.2)))
    simp only [spike,mergeTransform,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at *
    linarith
  unfold loneWeight
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (norm_nonneg _))
    (prod_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_
  simp only [mergeTransform,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,norm_mul]
  ring

theorem merge_cost (i : Integrable (loneWeight T H) μ) (j : Integrable (loneWeight U H) ν) :
    Integrable (loneWeight (mergeTransform T U) H) (μ.prod ν) ∧
    (∫ z, loneWeight (mergeTransform T U) H z ∂μ.prod ν) ≤
      (∫ z, loneWeight T H z ∂μ)*(∫ z, loneWeight U H z ∂ν) := by
  have a := i.mul_prod j
  have b := a.mono' (weight_meas (mergeTransform T U) H) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (weight_pos _ _ _)]
    exact merge_weight T U H z)
  exact ⟨b,(integral_mono b a (merge_weight T U H)).trans_eq (integral_prod_mul _ _)⟩
end
end Explicit
