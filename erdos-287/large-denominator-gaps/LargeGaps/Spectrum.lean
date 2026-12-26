import LargeGaps.FiniteEuler
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace LargeGaps
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}

structure Spectrum (ι : Type*) [Fintype ι] {β : Type*} [MeasurableSpace β] (μ : Measure β) where
  x : β → ι → ℂ
  y : β → ι → ℂ
  g : β → ℂ
  xm : ∀ i, Measurable (fun z => x z i)
  ym : ∀ i, Measurable (fun z => y z i)
  hx : ∀ z i, 1 ≤ (x z i).re
  hy : ∀ z i, 1 ≤ (y z i).re
  finite : Integrable g μ
  moment : Integrable (fun z => ‖g z‖ * ∏ i, (‖x z i‖^2*‖y z i‖^2)) μ

namespace Spectrum
variable (A : Spectrum ι μ) {w : ℕ}

def partialProduct (e t : ℝ) (S : Finset (Above w)) (z : β) :=
  ∏ p ∈ S, raw univ e (A.x z) (A.y z) t p.val

theorem measurable_partial (e t : ℝ) (S : Finset (Above w)) :
    Measurable (A.partialProduct e t S) := by
  apply Finset.measurable_prod
  intro p _
  have nz : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.1.ne_zero
  have m {f : β → ℂ} (h : Measurable f) : Measurable (fun z => pWave p.val (f z) t) :=
    (continuous_const_cpow' nz).measurable.comp (measurable_const.mul h)
  unfold raw
  apply measurable_const.add
  apply Finset.measurable_sum
  intro i _
  exact (measurable_const.mul (((m (A.xm i)).add (m (A.ym i))).neg.add
    ((m (A.xm i)).mul (m (A.ym i))))).div_const _

theorem converges (w : ℕ) {e t : ℝ} (he : |e| ≤ 1) (ht : 0 < t) (z : β) :
    Tendsto (fun S : Finset (Above w) => A.partialProduct e t S z) atTop
      (𝓝 ((t:ℂ)^(univ : Finset ι).card * normalized w univ e (A.x z) (A.y z) t)) :=
  raw_product w univ he _ _ ht (fun i _ => zero_lt_one.trans_le (A.hx z i))
    (fun i _ => zero_lt_one.trans_le (A.hy z i))

theorem measurable_normalized (w : ℕ) {e t : ℝ} (he : |e| ≤ 1) (ht : 0 < t) :
    Measurable (fun z => normalized w univ e (A.x z) (A.y z) t) := by
  have h := measurable_of_tendsto_metrizable' atTop (A.measurable_partial (w := w) e t)
    (tendsto_pi_nhds.mpr (A.converges w he ht))
  have nz : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simpa only [mul_div_cancel_left₀ _ (pow_ne_zero _ nz)] using
    h.div_const ((t:ℂ)^(univ : Finset ι).card)
end Spectrum
end
end LargeGaps
