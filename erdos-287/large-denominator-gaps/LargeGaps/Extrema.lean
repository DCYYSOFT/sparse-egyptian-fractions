import LargeGaps.Passage
namespace LargeGaps
open Filter Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem lower_envelope (f : ι → ℕ → ℝ) (c t : ℝ)
    (low : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, t-η ≤ c*f i N) :
    ∃ z : ℕ → ℝ, (∀ N i, z N ≤ f i N) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, t-η ≤ c*z N := by
  classical
  choose a _ ha using fun N => exists_min_image univ (fun i => f i N) univ_nonempty
  refine ⟨fun N => f (a N) N,fun N i => ha N i (mem_univ i),?_⟩
  intro η he
  filter_upwards [eventually_all.mpr (fun i => low i η he)] with N h
  exact h (a N)

theorem upper_envelope (f : ι → ℕ → ℝ) (c t : ℝ)
    (high : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, c*f i N ≤ t+η) :
    ∃ z : ℕ → ℝ, (∀ N i, f i N ≤ z N) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, c*z N ≤ t+η := by
  classical
  choose a _ ha using fun N => exists_max_image univ (fun i => f i N) univ_nonempty
  refine ⟨fun N => f (a N) N,fun N i => ha N i (mem_univ i),?_⟩
  intro η he
  filter_upwards [eventually_all.mpr (fun i => high i η he)] with N h
  exact h (a N)
end
end LargeGaps
