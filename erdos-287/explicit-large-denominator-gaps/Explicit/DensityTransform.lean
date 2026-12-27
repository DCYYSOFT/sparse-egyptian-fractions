import Explicit.TailFubini
namespace Explicit.Design
open Geometry MeasureTheory Finset LargeGaps Filter Real
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}

theorem divide_cost (T : Transform ι μ) (H : ℕ) (i : Integrable (loneWeight T H) μ) :
    Integrable (loneWeight (divided T) H) μ ∧
    (∫ z, loneWeight (divided T) H z ∂μ) ≤ ∫ z, loneWeight T H z ∂μ := by
  have b (z : β) : loneWeight (divided T) H z ≤ loneWeight T H z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_weight T z)
      (zero_le_one.trans (spike_ge _ _))) (prod_nonneg fun _ _ => sq_nonneg _)
  have e : Integrable (loneWeight (divided T) H) μ := by
    apply i.mono'
    · have u : Measurable (fun z => spike H (T.x z)) :=
        measurable_const.add (Finset.measurable_sum _ fun j _ => (T.xm j).norm.pow_const _)
      exact ((div_meas T).norm.mul u.aestronglyMeasurable).mul
        (Finset.measurable_prod _ (fun j _ => (T.xm j).norm.pow_const 2)).aestronglyMeasurable
    · filter_upwards with z
      have h : 0 ≤ loneWeight (divided T) H z :=
        mul_nonneg (mul_nonneg (norm_nonneg _) (zero_le_one.trans (spike_ge _ _)))
          (prod_nonneg fun _ _ => sq_nonneg _)
      rw [Real.norm_eq_abs,abs_of_nonneg h]
      exact b z
  exact ⟨e,integral_mono e i b⟩

variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable [SigmaFinite μ]
theorem from_density (m : onset H ≤ M) (T : Transform (Label k) μ)
    (hf : ∀ r, (∀ i, 0 ≤ r i) → T.inverse r = (D.density l r:ℂ))
    (hi : Integrable (loneWeight T H) μ)
    (hb : (∫ z, loneWeight T H z ∂μ) ≤ momentCap H) : D.mass_bound m l := by
  obtain ⟨i,b⟩ := divide_cost T H hi
  refine D.mass_transform l m (divided T) ?_ ?_ i (b.trans hb)
  · intro r h
    rw [tail_inverse,tailIntegral,← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact hf x fun j => (h j).trans (hx j)
  · rw [← D.orthant_core l,← integral_complex_ofReal]
    apply integral_congr_ae
    have a : ∀ᵐ x ∂orthant (Label k), ∀ i, 0 ≤ x i := by
      rw [orthant,← Measure.restrict_pi_pi]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with x hx
      exact fun i => (show 0 < x i from hx i (Set.mem_univ i)).le
    filter_upwards [a] with x h
    rw [divided_square,hf x h,Complex.ofReal_pow]
end
end Explicit.Design
