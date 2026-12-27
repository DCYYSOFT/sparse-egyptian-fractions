import Explicit.DensityScale
namespace Explicit.Lattice.Rays
open Mark Real Finset MeasureTheory
noncomputable section
variable {m j i : ℕ} {s : ℝ}

def curvature (j m : ℕ) (s : ℝ) (i : ℕ) := slope j m s i-slope j m s (i+1)

theorem bend_nonneg (p : 0 < j) (q : 0 < m) (h : eps < s) (i : ℕ) :
    0 ≤ curvature j m s i :=
  sub_nonneg.mpr (slope_mono p q h (Nat.le_succ i))

theorem bend_low (q : 0 < m) (h : eps < s) (j : ℕ) (e : (i+2:ℝ) ≤ (s-eps)*m) :
    curvature j m s i = 0 := by
  have y : (0:ℝ) < m := by positivity
  unfold curvature slope profile ramp
  rw [sub_eq_zero]
  apply congrArg ((m:ℝ)*·)
  rw [← intervalIntegral.integral_sub (ramp_int j h _) (ramp_int j h _),
    ← intervalIntegral.integral_sub (ramp_int j h _) (ramp_int j h _)]
  apply intervalIntegral.integral_congr
  intro t u
  rw [Set.uIcc_of_le (by linarith [eps_pos] : s-eps ≤ s)] at u
  have a : 0 < t := by linarith [u.1]
  have b := mul_le_mul_of_nonneg_right u.1 y.le
  have v (k : ℕ) (r : (k:ℝ) ≤ i+2) : 0 ≤ 1-k/m/t :=
    sub_nonneg.mpr ((div_le_one a).mpr ((div_le_iff₀ y).mpr (r.trans (e.trans b))))
  dsimp only
  rw [max_eq_left (v i (by linarith)),max_eq_left (v (i+1) (by push_cast;linarith)),
    max_eq_left (v (i+1+1) (by push_cast;linarith))]
  push_cast
  ring

theorem bend_mass (q : 0 < m) (h : eps < s) (u : s ≤ 1) (j : ℕ) :
    ∑ i ∈ range m, curvature j m s i = slope j m s 0 := by
  unfold curvature
  have e : s*m ≤ (m:ℝ) := by simpa using mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) m)
  rw [sum_range_sub',slope_zero q h e,sub_zero]
end
end Explicit.Lattice.Rays
