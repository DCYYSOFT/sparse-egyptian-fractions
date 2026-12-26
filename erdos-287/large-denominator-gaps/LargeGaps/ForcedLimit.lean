import LargeGaps.AbsEuler
namespace LargeGaps.Spectrum
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace β] {μ : Measure β}
variable (A : Spectrum ι μ) {w : ℕ}

theorem forced_limit {B : ℕ} {P S : Finset (Above w)} (hs : Covers S B)
    (hp : P ⊆ S) (hw : 12 * Fintype.card ι ≤ w) (g : P → Pick ι) (hg : ∀ p, g p ≠ none)
    {t : ℝ} (ht : 0 < t) (hb : BoundedPair (A.inversePair t) B) :
    ‖forcedMean g S (A.inversePair t)‖ ≤
      4^P.card/(blanket P:ℝ)*(t^Fintype.card ι * A.absEuler w t) := by
  let k := 4^P.card/(blanket P:ℝ)
  have he : |(1:ℝ)| ≤ 1 := by simp
  obtain ⟨C,_,b⟩ := raw_bound w (univ : Finset ι) ht
  apply ge_of_tendsto ((A.abs_converges w ht).const_mul k)
  filter_upwards [eventually_ge_atTop S] with T h
  rw [stable_forced h hs hp g hb,← A.forced_integral g ht,← integral_const_mul]
  have i : Integrable (fun z => A.g z * A.partialProduct 1 t T z) μ := by
    apply (A.finite.norm.mul_const C).mono'
      (A.finite.aestronglyMeasurable.mul (A.measurable_partial 1 t T).aestronglyMeasurable)
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (b 1 he _ _ (fun j _ => A.hx z j)
      (fun j _ => A.hy z j) T) (norm_nonneg _)
  apply norm_integral_le_of_norm_le (i.norm.const_mul k)
  filter_upwards with z
  rw [norm_mul,norm_mul,mul_left_comm k]
  exact mul_le_mul_of_nonneg_left (forced_bound (hp.trans h) hw g hg ht (A.hx z) (A.hy z))
    (norm_nonneg _)
end
end LargeGaps.Spectrum
