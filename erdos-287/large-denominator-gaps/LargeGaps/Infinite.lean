import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
namespace LargeGaps
open Filter Finset
open scoped Topology

theorem dominated_product {α β : Type*} {l : Filter α} {f : α → β → ℂ} {g : β → ℂ}
    {u : β → ℝ} (hu : Summable u) (lim : ∀ i, Tendsto (fun t => f t i) l (𝓝 (g i)))
    (bound : ∀ᶠ t in l, ∀ i, ‖f t i-1‖ ≤ u i) :
    Tendsto (fun t => ∏' i, f t i) l (𝓝 (∏' i, g i)) := by
  simpa only [add_sub_cancel] using
    tendsto_tprod_one_add_of_dominated_convergence (f := fun t i => f t i-1)
      (g := fun i => g i-1) hu (fun i => (lim i).sub_const 1) bound

theorem bounded_product {β : Type*} (f : β → ℂ) {u : β → ℝ}
    (hu : Summable u) (bound : ∀ i, ‖f i-1‖ ≤ u i) :
    Multipliable f ∧ ‖∏' i, f i‖ ≤ Real.exp (∑' i, u i) := by
  have s := hu.of_nonneg_of_le (fun i => norm_nonneg _) bound
  have m : Multipliable f := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable
      (f := fun i => f i-1) s
  refine ⟨m,le_of_tendsto m.hasProd.norm ?_⟩
  filter_upwards with S
  apply le_trans _ (Real.exp_le_exp.mpr (hu.sum_le_tsum S
    (fun i _ => (norm_nonneg _).trans (bound i))))
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  have h := norm_sub_norm_le (f i) 1
  rw [norm_one] at h
  linarith [bound i,Real.add_one_le_exp (u i)]
end LargeGaps
