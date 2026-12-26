import LargeGaps.Stabilize
namespace LargeGaps.Spectrum
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace β] {μ : Measure β}
variable (A : Spectrum ι μ) {w : ℕ}

theorem exact_mean {B : ℕ} {S : Finset (Above w)} (hs : Covers S B)
    (prime : Bool) {t : ℝ} (ht : 0 < t) (hb : BoundedPair (A.inversePair t) B) :
    finiteMean prime S (A.inversePair t) =
      (t:ℂ)^(univ : Finset ι).card * A.mainTerm w (selector prime) t := by
  apply tendsto_nhds_unique _ (A.finite_convergence w prime ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop S] with T h
  exact stable_mean h hs prime hb

theorem limit_mean (prime : Bool)
    (hm : Multipliable (density (w := w) (univ : Finset ι).card (selector prime)))
    (S : ℝ → Finset (Above w))
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ B, Covers (S t) B ∧ BoundedPair (A.inversePair t) B) :
    Tendsto (fun t : ℝ => finiteMean prime (S t) (A.inversePair t) / (t:ℂ)^(univ : Finset ι).card)
      (𝓝[>] (0:ℝ)) (𝓝 ((ratio w (univ : Finset ι).card (selector prime):ℂ)*A.energyTerm)) := by
  apply (A.integrated_limit w (selector_le prime) hm).congr'
  filter_upwards [hs,self_mem_nhdsWithin] with t h ht
  obtain ⟨B,hS,hB⟩ := h
  have tp : 0 < t := ht
  rw [A.exact_mean hS prime tp hB,mul_div_cancel_left₀ _ (pow_ne_zero _
    (Complex.ofReal_ne_zero.mpr tp.ne'))]
end
end LargeGaps.Spectrum
