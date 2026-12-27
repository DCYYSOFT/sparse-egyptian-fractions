import Explicit.SpectralPower
import Explicit.CompactLine
namespace Explicit.Smoothing
open Set Filter Real
open scoped ContDiff
noncomputable section
def band (a b t : ℝ) : ℝ → ℝ := step b (b+t) 12 - step (a-t) a 12
variable {a b t : ℝ}

theorem band_diff (a b t : ℝ) : ContDiff ℝ ∞ (band a b t) :=
  (step_diff _ _ _).sub (step_diff _ _ _)

theorem band_one (p : 0 < t) {x : ℝ} (m : x ∈ Icc a b) : band a b t x = 1 := by
  rw [band,Pi.sub_apply,step_flat (by linarith : b < b+t) (by decide) m.2,
    step_zero (by linarith : a-t < a) (by decide) m.1,sub_zero]

theorem band_range (p : 0 < t) (ab : a ≤ b) (x : ℝ) :
    0 ≤ band a b t x ∧ band a b t x ≤ 1 := by
  have l : a-t < a := by linarith
  have r : b < b+t := by linarith
  have u := step_bounds l (by decide : 0 < 12) x
  have v := step_bounds r (by decide : 0 < 12) x
  rw [band,Pi.sub_apply]
  by_cases e : x ≤ b
  · rw [step_flat r (by decide) e]; constructor <;> linarith
  · rw [step_zero l (by decide) (by linarith : a ≤ x),sub_zero]; exact v

theorem band_supp (p : 0 < t) (ab : a ≤ b) {x : ℝ} (m : band a b t x ≠ 0) :
    a-t < x ∧ x < b+t := by
  have l : a-t < a := by linarith
  have r : b < b+t := by linarith
  rw [band,Pi.sub_apply] at m
  constructor
  · by_contra! u
    rw [step_flat l (by decide) u,step_flat r (by decide) (by linarith : x ≤ b),sub_self] at m
    exact m rfl
  · by_contra! u
    rw [step_zero r (by decide) u,step_zero l (by decide) (by linarith : a ≤ x),sub_self] at m
    exact m rfl

theorem band_deriv (p : 0 < t) (a b : ℝ) {i : ℕ} (hi : i ≤ 12) (x : ℝ) :
    |iteratedDeriv i (band a b t) x| ≤ 2*(48/t)^i := by
  have d (u v : ℝ) : ContDiffAt ℝ (i:WithTop ℕ∞) (step u v 12) x :=
    ((step_diff u v 12).of_le (by simp)).contDiffAt
  rw [band,iteratedDeriv_sub (d _ _) (d _ _)]
  apply (abs_sub _ _).trans
  have l := step_deriv (by linarith : a-t < a) (by decide) hi x
  have r := step_deriv (by linarith : b < b+t) (by decide) hi x
  rw [sub_sub_cancel] at l
  rw [add_sub_cancel_left] at r
  norm_num at l r
  linarith
end
end Explicit.Smoothing
