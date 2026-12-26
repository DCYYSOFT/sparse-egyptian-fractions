import LargeGaps.Spectrum
namespace LargeGaps.Spectrum
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (A : Spectrum ι μ)

def mainTerm (w : ℕ) (e t : ℝ) :=
  ∫ z, A.g z * normalized w univ e (A.x z) (A.y z) t ∂μ

def energyTerm :=
  ∫ z, A.g z * ∏ i, (A.x z i*A.y z i/(A.x z i+A.y z i)) ∂μ

theorem integrated_raw (w : ℕ) {e t : ℝ} (he : |e| ≤ 1) (ht : 0 < t) :
    Tendsto (fun S : Finset (Above w) => ∫ z, A.g z * A.partialProduct e t S z ∂μ)
      atTop (𝓝 ((t:ℂ)^(univ : Finset ι).card * A.mainTerm w e t)) := by
  obtain ⟨C,_,h⟩ := raw_bound w (univ : Finset ι) ht
  rw [mainTerm,← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖A.g z‖ * C)
  · exact Eventually.of_forall fun S =>
      A.finite.aestronglyMeasurable.mul (A.measurable_partial e t S).aestronglyMeasurable
  · apply Eventually.of_forall
    intro S
    apply Eventually.of_forall
    intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (h e he _ _ (fun i _ => A.hx z i) (fun i _ => A.hy z i) S) (norm_nonneg _)
  · exact A.finite.norm.mul_const C
  · apply Eventually.of_forall
    intro z
    rw [mul_left_comm]
    exact (A.converges w he ht z).const_mul _

theorem integrated_limit (w : ℕ) {e : ℝ} (he : |e| ≤ 1)
    (hm : Multipliable (density (w := w) (univ : Finset ι).card e)) :
    Tendsto (A.mainTerm w e) (𝓝[>] (0:ℝ))
      (𝓝 ((ratio w (univ : Finset ι).card e:ℂ)*A.energyTerm)) := by
  obtain ⟨C,_,h⟩ := normalized_majorant w (univ : Finset ι)
  rw [energyTerm,← integral_const_mul]
  unfold mainTerm
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => C*(‖A.g z‖ * ∏ i, (‖A.x z i‖^2*‖A.y z i‖^2)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact A.finite.aestronglyMeasurable.mul
      (A.measurable_normalized w he ht).aestronglyMeasurable
  · filter_upwards [h] with t a
    apply Eventually.of_forall
    intro z
    rw [norm_mul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (a e he _ _ (fun i _ => A.hx z i)
      (fun i _ => A.hy z i)) (norm_nonneg _)
  · exact A.moment.const_mul C
  · apply Eventually.of_forall
    intro z
    rw [mul_left_comm]
    exact (normalized_limit w univ he hm _ _
      (fun i _ => zero_lt_one.trans_le (A.hx z i))
      (fun i _ => zero_lt_one.trans_le (A.hy z i))).const_mul _
end
end LargeGaps.Spectrum
