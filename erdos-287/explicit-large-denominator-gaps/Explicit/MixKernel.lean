import Explicit.RampBound
import Explicit.ConcreteLines
namespace Explicit.Mark
open Real Smoothing intervalIntegral
open scoped ContDiff
noncomputable section
variable {j : ℕ} {s x : ℝ}

theorem mix_left (p : 0 < j) (h : x ≤ s-eps) : mix j s x = 0 := by
  have g : s-eps+eps/2 < s-eps+2*(eps/2) := by linarith [eps_pos]
  rw [mix,bump,step_flat g p (by linarith : x ≤ s-eps+eps/2),
    step_flat g p (by linarith : x+eps/2 ≤ s-eps+eps/2),sub_self,zero_div]

theorem mix_right (p : 0 < j) (h : s ≤ x) : mix j s x = 0 := by
  have g : s-eps+eps/2 < s-eps+2*(eps/2) := by linarith [eps_pos]
  rw [mix,bump,step_zero g p (by linarith : s-eps+2*(eps/2) ≤ x),
    step_zero g p (by linarith : s-eps+2*(eps/2) ≤ x+eps/2),sub_self,zero_div]

def kernel (j : ℕ) (s t : ℝ) := mix j s t/t
def slopeMass (j : ℕ) (s x : ℝ) := ∫ t in x..s, kernel j s t

theorem kernel_diff (p : 0 < j) (h : eps < s) : ContDiff ℝ ∞ (kernel j s) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases u : t < s-eps
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds u] with y r
    rw [kernel,mix_left p (le_of_lt r),zero_div]
  exact (bump_diff _ _ _).contDiffAt.div contDiffAt_id (show t ≠ 0 by linarith)

theorem slope_deriv (p : 0 < j) (h : eps < s) (x : ℝ) :
    HasDerivAt (slopeMass j s) (-kernel j s x) x := by
  have g := (kernel_diff p h).continuous
  exact integral_hasDerivAt_left (g.intervalIntegrable _ _)
    (g.stronglyMeasurableAtFilter _ _) g.continuousAt

theorem slope_smooth (p : 0 < j) (h : eps < s) : ContDiff ℝ ∞ (slopeMass j s) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (slope_deriv p h x).differentiableAt,?_⟩
  rw [show deriv (slopeMass j s) = -kernel j s from funext fun x => (slope_deriv p h x).deriv]
  exact (kernel_diff p h).neg
end
end Explicit.Mark
