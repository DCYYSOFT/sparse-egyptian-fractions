import Explicit.Average
namespace Explicit.Smoothing
open Real intervalIntegral
open scoped ContDiff
noncomputable section
variable {f : ℝ → ℝ} {d : ℝ}

theorem avg_formula (h : ContDiff ℝ ∞ f) (d x : ℝ) (n : ℕ) :
    iteratedDeriv (n+1) (average d f) x =
      (iteratedDeriv n f (x+d)-iteratedDeriv n f x)/d := by
  let g := fun u => f (u+d)
  have t : ContDiff ℝ ∞ g := by unfold g;fun_prop
  rw [iteratedDeriv_succ',show deriv (average d f) = fun z => (g-f) z/d from
    funext fun z => (avg_deriv h.continuous d z).deriv,iteratedDeriv_div_const,
    iteratedDeriv_sub (t.of_le (by exact_mod_cast le_top : (n : WithTop ℕ∞) ≤ ∞)).contDiffAt
      (h.of_le (by exact_mod_cast le_top)).contDiffAt]
  unfold g
  rw [iteratedDeriv_comp_add_const]

theorem avg_range (g : Continuous f) (p : 0 < d) {x a b : ℝ}
    (t : ∀ y ∈ Set.Icc x (x+d), a ≤ f y ∧ f y ≤ b) :
    a ≤ average d f x ∧ average d f x ≤ b := by
  have m : x ≤ x+d := by linarith
  have l := integral_mono_on m (intervalIntegrable_const (c := a)) (g.intervalIntegrable _ _)
    (fun y z => (t y z).1) (μ := MeasureTheory.volume)
  have u := integral_mono_on m (g.intervalIntegrable _ _) (intervalIntegrable_const (c := b))
    (fun y z => (t y z).2) (μ := MeasureTheory.volume)
  rw [integral_const,smul_eq_mul] at l u
  rw [average,le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith

def smooth (d : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => average d (smooth d f n)

theorem smooth_diff (h : ContDiff ℝ ∞ f) (d : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (smooth d f n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact avg_diff ih d

theorem smooth_range (h : ContDiff ℝ ∞ f) (p : 0 < d) (n : ℕ) {x a b : ℝ}
    (t : ∀ y ∈ Set.Icc x (x+n*d), a ≤ f y ∧ f y ≤ b) :
    a ≤ smooth d f n x ∧ smooth d f n x ≤ b := by
  induction n generalizing x with
  | zero => exact t x (by simp)
  | succ n ih =>
    apply avg_range (smooth_diff h d n).continuous p
    intro y m
    apply ih
    intro z u
    push_cast at t
    exact t z ⟨m.1.trans u.1,by linarith [m.2,u.2]⟩
end
end Explicit.Smoothing
