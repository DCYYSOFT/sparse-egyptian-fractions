import Explicit.IntegratedError
import LargeGaps.SquareFormula
namespace Explicit
open LargeGaps Finset MeasureTheory Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (T U : Transform ι μ) [SigmaFinite μ]

def crossSpectrum : Spectrum ι (μ.prod μ) where
  x z := T.x z.1
  y z := U.x z.2
  g z := T.g z.1 * U.g z.2
  xm i := (T.xm i).comp measurable_fst
  ym i := (U.xm i).comp measurable_snd
  hx z i := (T.hx z.1 i).ge
  hy z i := (U.hx z.2 i).ge
  finite := T.finite.mul_prod U.finite
  moment := by
    apply (T.moment.mul_prod U.moment).congr
    apply Filter.Eventually.of_forall
    intro z
    simp only [norm_mul,prod_mul_distrib]
    ring
theorem cross_energy :
    (crossSpectrum T U).energyTerm = ∫ r, T.mixed r * U.mixed r ∂orthant ι := by
  rw [Spectrum.energy_integral _ (fun z i => T.hx z.1 i) (fun z i => U.hx z.2 i)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  dsimp only [Spectrum.jointKernel,crossSpectrum,Transform.mixed]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  dsimp only
  exact mul_mul_mul_comm _ _ _ _

theorem cross_coeff (t : ℝ) (r s : ι → ℕ) :
    (crossSpectrum T U).inversePair t r s = T.coefficient t r * U.coefficient t s := by
  rw [Transform.coefficient_eq,Transform.coefficient_eq,← integral_prod_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  dsimp only [Spectrum.integrand,crossSpectrum]
  exact mul_mul_mul_comm _ _ _ _
end
end Explicit
