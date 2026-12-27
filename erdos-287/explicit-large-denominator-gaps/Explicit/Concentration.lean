import Explicit.ProductLaw
namespace Explicit
open MeasureTheory ProbabilityTheory
noncomputable section
theorem retained {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X W : Ω → ℝ} (m : MemLp X 2 μ)
    (a : (∫ x, X x ∂μ) ≤ 0.9991*delta) (v : variance X μ ≤ 1/10^84)
    (w : Integrable W μ) (b : ∀ᵐ x ∂μ, 0 ≤ W x ∧ W x ≤ 1 ∧ (X x ≤ 0.9998*delta → W x = 1)) :
    Concentrated (∫ x, W x ∂μ) := by
  let y := ∫ x, X x ∂μ
  have r : Integrable (fun x => (X x-y)^2) μ := (m.sub (memLp_const y)).integrable_sq
  have one : (∫ _ : Ω, (1:ℝ) ∂μ) = 1 := by simp
  constructor
  · have h : ∀ᵐ x ∂μ, 1-W x ≤ 10^12*(X x-y)^2 := by
      filter_upwards [b] with x t
      by_cases g : X x ≤ 0.9998*delta
      · rw [t.2.2 g,sub_self]; positivity
      change y ≤ _ at a
      unfold delta at g a
      have e : (0.000001:ℝ) ≤ X x-y := by linarith
      linarith [pow_le_pow_left₀ (by norm_num) e 2,t.1]
    have u := integral_mono_ae ((integrable_const (1:ℝ)).sub w) (r.const_mul _) h
    rw [variance_eq_integral m.aestronglyMeasurable.aemeasurable] at v
    change (∫ x, 1-W x ∂μ) ≤ ∫ x, 10^12*(X x-y)^2 ∂μ at u
    rw [integral_sub (integrable_const _) w,one,integral_const_mul] at u
    change (∫ x, (X x-y)^2 ∂μ) ≤ _ at v
    linarith
  · exact (integral_mono_ae w (integrable_const 1) (b.mono fun _ t => t.2.1)).trans_eq one

namespace Slice
variable {H : ℕ} (s : Slice (unitLength H) (cutoff H)) {ι : Type*} [Fintype ι]
theorem retain_total (p : 0 < H) (l : 1940400 ≤ Real.log H) (c : Fintype.card ι ≤ H)
    {W : (ι → ℝ) → ℝ} (w : Integrable W (s.joint ι))
    (b : ∀ᵐ x ∂s.joint ι, 0 ≤ W x ∧ W x ≤ 1 ∧ (total x ≤ 0.9998*delta → W x = 1)) :
    Concentrated (∫ x, W x ∂s.joint ι) := by
  apply retained s.total_mem _ _ w b
  · rw [s.sum_mean]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) s.mean_nn).trans (s.total_mean p l)
  · rw [s.sum_variance]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (variance_nonneg _ _)).trans
      (s.total_variance p l)
end Slice
end
end Explicit
