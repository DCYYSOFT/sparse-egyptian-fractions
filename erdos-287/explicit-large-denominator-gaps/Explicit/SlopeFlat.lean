import Explicit.SlopeBounds
namespace Explicit.Mark
open Real Smoothing intervalIntegral
noncomputable section
variable {j : ℕ} {s x : ℝ}
theorem slope_flat (p : 0 < j) (h : eps < s) (t : x ≤ s-eps) :
    1/s ≤ slopeMass j s x := by
  have b : Continuous (mix j s) := (bump_diff _ _ _).continuous
  have c := (kernel_diff p h).continuous
  have a := integral_add_adjacent_intervals (c.intervalIntegrable x (s-eps))
    (c.intervalIntegrable (s-eps) s) (μ := MeasureTheory.volume)
  rw [slopeMass,← a,← mix_mass p s,← integral_div]
  refine le_add_of_nonneg_of_le (integral_nonneg t (fun y _ => (kernel_range p h y).1)) ?_
  refine integral_mono_on (by linarith [eps_pos] : s-eps ≤ s)
    ((b.div_const s).intervalIntegrable _ _) (c.intervalIntegrable _ _) ?_
  intro y i
  exact div_le_div_of_nonneg_left (mix_pos p _ _) (by linarith [i.1]) i.2
end
end Explicit.Mark
