import LargeGaps.Integrated
namespace LargeGaps
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}

theorem measurable_signal (r : ι → ℕ) {x : β → ι → ℂ}
    (h : ∀ i, Measurable (fun z => x z i)) (t : ℝ) :
    Measurable (fun z => signal r (x z) t) := by
  unfold signal packet
  apply Finset.measurable_prod
  intro i _
  exact measurable_const.mul (Complex.continuous_exp.measurable.comp
    ((measurable_const.mul (h i)).mul_const _))

variable [DecidableEq ι] {w : ℕ}

theorem signal_side (S : Finset (Above w)) (f : S → Pick ι) (b : Bool)
    {x : ι → ℂ} (h : ∀ i, 1 ≤ (x i).re) {t : ℝ} (ht : 0 < t) :
    ‖signal (side (underlying S) f b) x t‖ ≤ 1 := by
  unfold signal side
  rw [← packet_product (underlying_prime S) (underlying_inj S),norm_prod]
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro p _
  cases mark b (f p) with
  | none => simp [wavePiece]
  | some i =>
    rw [wavePiece,norm_neg]
    exact pWave_bound (underlying_prime S p).pos (zero_le_one.trans (h i)) ht.le

namespace Spectrum
variable (A : Spectrum ι μ)

def integrand (r s : ι → ℕ) (t : ℝ) (z : β) :=
  A.g z * (signal r (A.x z) t * signal s (A.y z) t)

theorem integrable_sides (S : Finset (Above w)) (f : S → Pick ι) {t : ℝ} (ht : 0 < t) :
    Integrable (A.integrand (side (underlying S) f false) (side (underlying S) f true) t) μ := by
  apply A.finite.norm.mono'
  · exact A.finite.aestronglyMeasurable.mul
      ((measurable_signal _ A.xm t).mul (measurable_signal _ A.ym t)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro z
    rw [integrand,norm_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (signal_side S f false (A.hx z) ht)).trans
        (signal_side S f true (A.hy z) ht))
end Spectrum
end
end LargeGaps
