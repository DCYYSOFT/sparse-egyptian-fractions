import LargeGaps.Line
import LargeGaps.SquareFormula
namespace LargeGaps
open MeasureTheory FourierTransform Finset
open scoped SchwartzMap
noncomputable section
variable {ι : Type*} [Fintype ι]

abbrev TestLine := 𝓢(ℝ,ℂ)

def weightedValue (f : TestLine) (r : ℝ) := Complex.exp (-(r:ℂ))*f r
def weightedDeriv (f : TestLine) (r : ℝ) := Complex.exp (-(r:ℂ))*(deriv (f : ℝ → ℂ) r - f r)

def tensor (f : ι → TestLine) : Transform ι (volume : Measure (ι → ℝ)) where
  x z i := vertical (z i)
  g z := ∏ i, 𝓕⁻ (f i) (z i)
  xm i := by unfold vertical; fun_prop
  hx z i := vertical_re _
  finite := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
    (f := fun i v => 𝓕⁻ (f i) v) (fun i => SchwartzMap.integrable (𝓕⁻ (f i)))
  moment := by
    simp_rw [norm_prod,← prod_mul_distrib]
    exact Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
      (f := fun i v => ‖𝓕⁻ (f i) v‖ * ‖vertical v‖^2)
      (fun i => vertical_moment (𝓕⁻ (f i)))

theorem tensor_value (f : ι → TestLine) (r : ι → ℝ) :
    (tensor f).inverse r = ∏ i, weightedValue (f i) (r i) := by
  unfold Transform.inverse
  dsimp only [tensor]
  simp_rw [← prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ)
    (fun i v => 𝓕⁻ (f i) v * Complex.exp (-vertical v * r i))]
  simp_rw [line_inverse,fourier_fourierInv_eq]
  rfl

theorem tensor_mixed (f : ι → TestLine) (r : ι → ℝ) :
    (tensor f).mixed r = ∏ i, weightedDeriv (f i) (r i) := by
  unfold Transform.mixed laplace
  dsimp only [tensor]
  simp_rw [← prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ)
    (fun i v => 𝓕⁻ (f i) v * (-vertical v * Complex.exp (-vertical v * r i)))]
  simp_rw [line_derivative,← SchwartzMap.fourier_coe,fourier_fourierInv_eq]
  rfl
end
end LargeGaps
