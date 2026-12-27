import Explicit.Plateau
namespace Explicit.Smoothing
open intervalIntegral
open scoped ContDiff
noncomputable section
variable {n : ℕ} {d : ℝ}
def bump (a d : ℝ) (n : ℕ) (x : ℝ) :=
  (step (a+d) (a+2*d) n x - step (a+d) (a+2*d) n (x+d))/d

theorem bump_diff (a d : ℝ) (n : ℕ) : ContDiff ℝ ∞ (bump a d n) := by
  have h := step_diff (a+d) (a+2*d) n
  unfold bump
  fun_prop

theorem bump_range (p : 0 < n) (t : 0 < d) (a x : ℝ) :
    0 ≤ bump a d n x ∧ bump a d n x ≤ 1/d := by
  have g : a+d < a+2*d := by linarith
  have r := step_bounds g p x
  have s := step_bounds g p (x+d)
  unfold bump
  refine ⟨div_nonneg ?_ t.le, div_le_div_of_nonneg_right (by linarith) t.le⟩
  by_cases h : x ≤ a+d
  · rw [step_flat g p h]; linarith
  · rw [step_zero g p (show a+2*d ≤ x+d by linarith)];linarith

theorem bump_integral (p : 0 < n) (t : 0 < d) (a : ℝ) :
    (∫ x in a..a+2*d, bump a d n x) = 1 := by
  let f := step (a+d) (a+2*d) n
  have g : a+d < a+2*d := by linarith
  have h : Continuous f := (step_diff _ _ _).continuous
  have l : (∫ x in a..a+d, f x) = d := by
    have e : (∫ x in a..a+d, f x) = ∫ _ in a..a+d, (1:ℝ) := by
      apply integral_congr
      rw [Set.uIcc_of_le (by linarith)]
      exact fun x m => step_flat g p m.2
    rw [e,integral_const,smul_eq_mul];ring
  have u : (∫ x in a+2*d..a+2*d+d, f x) = 0 := by
    have e : (∫ x in a+2*d..a+2*d+d, f x) = ∫ _ in a+2*d..a+2*d+d, (0:ℝ) := by
      apply integral_congr
      rw [Set.uIcc_of_le (by linarith)]
      exact fun x m => step_zero g p m.1
    simp [e]
  change (∫ x in a..a+2*d, (f x - f (x+d))/d) = 1
  have q : Continuous (fun x => f (x+d)) := by fun_prop
  rw [integral_div,integral_sub (h.intervalIntegrable _ _) (q.intervalIntegrable _ _),
    integral_comp_add_right f d,
    ← integral_add_adjacent_intervals (h.intervalIntegrable a (a+d)) (h.intervalIntegrable _ _),
    ← integral_add_adjacent_intervals (h.intervalIntegrable (a+d) (a+2*d)) (h.intervalIntegrable _ (a+2*d+d)),
    l,u]
  field_simp
  ring
end
end Explicit.Smoothing
