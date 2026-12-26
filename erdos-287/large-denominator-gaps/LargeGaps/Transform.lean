import LargeGaps.Integrated
import Mathlib.MeasureTheory.Integral.Prod
namespace LargeGaps
open MeasureTheory Finset
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}

structure Transform (ι : Type*) [Fintype ι] {β : Type*} [MeasurableSpace β] (μ : Measure β) where
  x : β → ι → ℂ
  g : β → ℂ
  xm : ∀ i, Measurable (fun z => x z i)
  hx : ∀ z i, (x z i).re = 1
  finite : Integrable g μ
  moment : Integrable (fun z => ‖g z‖ * ∏ i, ‖x z i‖^2) μ

namespace Transform
variable (T : Transform ι μ) [SigmaFinite μ]

def square : Spectrum ι (μ.prod μ) where
  x z := T.x z.1
  y z := T.x z.2
  g z := T.g z.1 * T.g z.2
  xm i := (T.xm i).comp measurable_fst
  ym i := (T.xm i).comp measurable_snd
  hx z i := (T.hx z.1 i).ge
  hy z i := (T.hx z.2 i).ge
  finite := T.finite.mul_prod T.finite
  moment := by
    apply (T.moment.mul_prod T.moment).congr
    apply Filter.Eventually.of_forall
    intro z
    simp only [norm_mul,prod_mul_distrib]
    ring
end Transform
end
end LargeGaps
