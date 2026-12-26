import LargeGaps.ForcedMean
namespace LargeGaps.Spectrum
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (A : Spectrum ι μ) {w : ℕ}

def absEuler (w : ℕ) (t : ℝ) :=
  ∫ z, ‖A.g z * normalized w univ 1 (A.x z) (A.y z) t‖ ∂μ

theorem abs_converges (w : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun S : Finset (Above w) => ∫ z, ‖A.g z * A.partialProduct 1 t S z‖ ∂μ)
      atTop (𝓝 (t^Fintype.card ι * A.absEuler w t)) := by
  obtain ⟨C,_,h⟩ := raw_bound w (univ : Finset ι) ht
  have he : |(1:ℝ)| ≤ 1 := by simp
  rw [absEuler,← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖A.g z‖ * C)
  · exact Eventually.of_forall fun S =>
      (A.finite.aestronglyMeasurable.mul (A.measurable_partial 1 t S).aestronglyMeasurable).norm
  · apply Eventually.of_forall
    intro S
    apply Eventually.of_forall
    intro z
    rw [norm_norm,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (h 1 he _ _ (fun i _ => A.hx z i) (fun i _ => A.hy z i) S) (norm_nonneg _)
  · exact A.finite.norm.mul_const C
  · apply Eventually.of_forall
    intro z
    simpa only [mul_left_comm (A.g z),norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht,card_univ] using ((A.converges w he ht z).const_mul (A.g z)).norm

theorem abs_bounded (w : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), A.absEuler w t ≤ K := by
  obtain ⟨C,_,h⟩ := normalized_majorant w (univ : Finset ι)
  let U := fun z => C*(‖A.g z‖ * ∏ i, (‖A.x z i‖^2*‖A.y z i‖^2))
  refine ⟨1+|∫ z, U z ∂μ|,by positivity,?_⟩
  filter_upwards [h] with t b
  apply le_trans _ (show (∫ z, U z ∂μ) ≤ 1+|∫ z, U z ∂μ| by linarith [le_abs_self (∫ z, U z ∂μ)])
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (A.moment.const_mul C)
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (b 1 (by simp) _ _ (fun i _ => A.hx z i)
    (fun i _ => A.hy z i)) (norm_nonneg _)
end
end LargeGaps.Spectrum
