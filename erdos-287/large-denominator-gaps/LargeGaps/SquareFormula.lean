import LargeGaps.EnergyIntegral
import LargeGaps.Transform
namespace LargeGaps.Transform
open MeasureTheory Finset Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (T : Transform ι μ)

def inverse (r : ι → ℝ) := ∫ z, T.g z * ∏ i, Complex.exp (-T.x z i * r i) ∂μ
def mixed (r : ι → ℝ) := ∫ z, T.g z * laplace (T.x z) r ∂μ
def coefficient (t : ℝ) (r : ι → ℕ) :=
  (∏ i, (ArithmeticFunction.moebius (r i):ℂ)) * T.inverse (fun i => t*Real.log (r i))

theorem coefficient_eq (t : ℝ) (r : ι → ℕ) :
    T.coefficient t r = ∫ z, T.g z * signal r (T.x z) t ∂μ := by
  rw [coefficient,inverse,← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [mul_left_comm]
  congr 1
  rw [signal,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [packet,Complex.ofReal_mul]
  congr 2
  ring

variable [SigmaFinite μ]

theorem square_energy :
    T.square.energyTerm = ∫ r, T.mixed r ^ 2 ∂orthant ι := by
  rw [Spectrum.energy_integral _ (fun z i => T.hx z.1 i) (fun z i => T.hx z.2 i)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  dsimp only [Spectrum.jointKernel,square,mixed]
  rw [sq,← integral_prod_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  dsimp only
  exact mul_mul_mul_comm _ _ _ _

theorem square_pair (t : ℝ) (r s : ι → ℕ) :
    T.square.inversePair t r s = T.coefficient t r * T.coefficient t s := by
  rw [coefficient_eq,coefficient_eq,← integral_prod_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  dsimp only [Spectrum.integrand,square]
  exact mul_mul_mul_comm _ _ _ _
end
end LargeGaps.Transform
