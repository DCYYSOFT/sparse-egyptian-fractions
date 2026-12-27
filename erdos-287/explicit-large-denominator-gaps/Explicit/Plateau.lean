import Explicit.Step
namespace Explicit.Smoothing
open Real
open scoped ContDiff
noncomputable section
variable {a b x : ℝ} {n : ℕ}

theorem step_flat (h : a < b) (p : 0 < n) (m : x ≤ a) : step a b n x = 1 := by
  have e : (n:ℝ)*pitch a b n = (b-a)/2 := by unfold pitch;field_simp
  have t (y : ℝ) (r : y ∈ Set.Icc x (x+n*pitch a b n)) :
      1 ≤ seed a b y ∧ seed a b y ≤ 1 := by
    have l : 1 ≤ 2*(b-y)/(b-a) := (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith [r.2])
    simp only [seed,smoothTransition.one_of_one_le l,le_refl,and_self]
  exact le_antisymm (smooth_range (seed_diff a b) (pitch_pos h p) n t).2
    (smooth_range (seed_diff a b) (pitch_pos h p) n t).1

theorem step_zero (h : a < b) (p : 0 < n) (m : b ≤ x) : step a b n x = 0 := by
  have t (y : ℝ) (r : y ∈ Set.Icc x (x+n*pitch a b n)) :
      0 ≤ seed a b y ∧ seed a b y ≤ 0 := by
    have l : 2*(b-y)/(b-a) ≤ 0 := (div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith [r.1])
    simp only [seed,smoothTransition.zero_of_nonpos l,le_refl,and_self]
  exact le_antisymm (smooth_range (seed_diff a b) (pitch_pos h p) n t).2
    (smooth_range (seed_diff a b) (pitch_pos h p) n t).1

def totalCut (p : 0 < n) : SoftCut where
  f := step (0.9999*delta) delta n
  meas := (step_diff _ _ _).continuous.measurable
  bounds := step_bounds (by linarith [delta_pos]) p
  flat _ := step_flat (by linarith [delta_pos]) p
  vanish _ := step_zero (by linarith [delta_pos]) p

def single {l r : ℝ} (u : 0 < l) (v : 0 < r) (p : 0 < n) : Slice l r where
  lp := u
  rp := v
  g x := decay l x * step (l*(r/2)) (l*r) n x
  continuous := by
    have t := decay_continuous u v.le
    rw [Set.uIcc_of_le (by positivity)] at t
    exact t.mul (step_diff _ _ _).continuous.continuousOn
  bounds x m := by
    have a : 0 ≤ decay l x := div_nonneg u.le (add_nonneg u.le m.1)
    have t := step_bounds (show l*(r/2) < l*r by nlinarith) p x
    exact ⟨mul_nonneg a t.1,mul_le_of_le_one_right a t.2⟩
  inner x m := by
    rw [step_flat (by nlinarith : l*(r/2) < l*r) p m.2,mul_one]
end
end Explicit.Smoothing
