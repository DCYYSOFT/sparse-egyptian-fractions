import Explicit.RampDerivative
namespace Explicit.Mark
open Real Smoothing
open scoped ContDiff
noncomputable section
variable {j n : ℕ} {s : ℝ}

theorem mix_cost (p : 0 < j) (v : n ≤ j) (s x : ℝ) :
    |iteratedDeriv n (mix j s) x| ≤ 4*10^24*(8*10^24*j)^n := by
  let a := s-eps+eps/2
  let b := s-eps+2*(eps/2)
  let f := step a b j
  have g : a < b := by unfold a b;linarith [eps_pos]
  have h : ContDiff ℝ ∞ f := step_diff _ _ _
  have r : ContDiff ℝ ∞ (fun t => f (t+eps/2)) := by fun_prop
  change |iteratedDeriv n (fun t => (f - fun u => f (u+eps/2)) t/(eps/2)) x| ≤ _
  rw [iteratedDeriv_div_const,iteratedDeriv_sub (h.of_le (by simp)).contDiffAt
    (r.of_le (by simp)).contDiffAt,iteratedDeriv_comp_add_const,abs_div,abs_of_pos (half_pos eps_pos)]
  have e : 4*(j:ℝ)/(b-a) = 8*10^24*j := by unfold a b eps; ring
  have t := (abs_sub _ _).trans (add_le_add (step_deriv g p v x) (step_deriv g p v (x+eps/2)))
  rw [e] at t
  exact (div_le_div_of_nonneg_right t (half_pos eps_pos).le).trans_eq (by unfold eps;ring)

theorem kernel_eq (p : 0 < j) (h : eps < s) :
    kernel j s = fun t => (mix j s t * safeDecay (s-eps) j (t-(s-eps)))/(s-eps) := by
  funext t
  by_cases r : t ≤ s-eps
  · simp [kernel,mix_left p r]
  have a : 0 < s-eps := by linarith
  rw [kernel,safeDecay,leftStep,step_flat (half_pos a) p (by linarith : -(t-(s-eps)) ≤ 0),
    mul_one,decay,add_sub_cancel]
  field_simp
end
end Explicit.Mark
