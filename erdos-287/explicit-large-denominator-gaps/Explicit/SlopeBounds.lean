import Explicit.RampDerivative
namespace Explicit.Mark
open Real Smoothing intervalIntegral
noncomputable section
variable {j : ℕ} {s x : ℝ}

theorem slope_end (p : 0 < j) (e : s ≤ x) : slopeMass j s x = 0 := by
  trans ∫ _ in x..s, (0:ℝ)
  · apply integral_congr
    rw [Set.uIcc_of_ge e]
    intro t i
    simp [kernel,mix_right p i.1]
  simp

theorem mix_partial (p : 0 < j) (s x : ℝ) :
    (∫ t in x..s, mix j s t) ≤ 1 := by
  have b : Continuous (mix j s) := (bump_diff _ _ _).continuous
  have a := integral_add_adjacent_intervals (b.intervalIntegrable (s-eps) x)
    (b.intervalIntegrable x s) (μ := MeasureTheory.volume)
  rw [mix_mass p] at a
  have z : 0 ≤ ∫ t in s-eps..x, mix j s t := by
    rcases le_total (s-eps) x with y|y
    · exact integral_nonneg y (fun t _ => mix_pos p s t)
    trans ∫ _ in s-eps..x, (0:ℝ)
    · simp
    apply le_of_eq
    apply integral_congr
    rw [Set.uIcc_of_ge y]
    exact fun t i => (mix_left p i.2).symm
  linarith

theorem kernel_range (p : 0 < j) (h : eps < s) (t : ℝ) :
    0 ≤ kernel j s t ∧ kernel j s t ≤ mix j s t/(s-eps) := by
  by_cases r : t ≤ s-eps
  · simp [kernel,mix_left p r]
  exact ⟨div_nonneg (mix_pos p s t) (by linarith),
    div_le_div_of_nonneg_left (mix_pos p s t) (by linarith) (le_of_not_ge r)⟩

theorem slope_range (p : 0 < j) (h : eps < s) (x : ℝ) :
    0 ≤ slopeMass j s x ∧ slopeMass j s x ≤ 1/(s-eps) := by
  have t : 0 < s-eps := by linarith
  rcases le_total x s with r|r
  · have b : Continuous (mix j s) := (bump_diff _ _ _).continuous
    refine ⟨integral_nonneg r (fun y _ => (kernel_range p h y).1),?_⟩
    refine (integral_mono_on r ((kernel_diff p h).continuous.intervalIntegrable _ _)
      ((b.div_const (s-eps)).intervalIntegrable _ _) (fun y _ => (kernel_range p h y).2)).trans ?_
    rw [integral_div]
    exact div_le_div_of_nonneg_right (mix_partial p s x) t.le
  rw [slope_end p r]
  exact ⟨le_rfl,by positivity⟩
end
end Explicit.Mark
