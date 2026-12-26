import LargeGaps.LaplaceBound
namespace LargeGaps.Spectrum
open MeasureTheory Finset Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}

theorem measurable_laplace {x : β → ι → ℂ} (h : ∀ i, Measurable (fun z => x z i)) :
    Measurable (fun p : β × (ι → ℝ) => laplace (x p.1) p.2) := by
  unfold laplace
  apply Finset.measurable_prod
  intro i _
  have a : Measurable (fun p : β × (ι → ℝ) => -x p.1 i) := ((h i).comp measurable_fst).neg
  exact a.mul (Complex.continuous_exp.measurable.comp (a.mul
    (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp measurable_snd))))

variable (A : Spectrum ι μ)
def jointKernel (z : β) (r : ι → ℝ) := A.g z * (laplace (A.x z) r * laplace (A.y z) r)

theorem kernel_integrable [SigmaFinite μ] (hx : ∀ z i, (A.x z i).re = 1)
    (hy : ∀ z i, (A.y z i).re = 1) :
    Integrable (Function.uncurry A.jointKernel) (μ.prod (orthant ι)) := by
  apply (A.moment.mul_prod (damping_integrable ι)).mono'
  · exact A.finite.aestronglyMeasurable.comp_fst.mul
      ((measurable_laplace A.xm).mul (measurable_laplace A.ym)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro p
    simp only [Function.uncurry,jointKernel]
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (laplace_bound (hx p.1) (hy p.1) p.2) (norm_nonneg _)

theorem energy_integral [SigmaFinite μ] (hx : ∀ z i, (A.x z i).re = 1)
    (hy : ∀ z i, (A.y z i).re = 1) :
    A.energyTerm = ∫ r, ∫ z, A.jointKernel z r ∂μ ∂orthant ι := by
  rw [← integral_integral_swap (A.kernel_integrable hx hy)]
  unfold energyTerm jointKernel
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [integral_const_mul,laplace_product (A.hx z) (A.hy z)]
end
end LargeGaps.Spectrum
