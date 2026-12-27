import Explicit.BendSum
namespace Explicit.Lattice.Rays
open Finset Mark Real MeasureTheory
noncomputable section
variable {j m : ℕ} {s : ℝ}

theorem slope_start (p : 0 < j) (q : 0 < m) (h : eps < s) (u : 1 ≤ s*m) :
    1/s ≤ slope j m s 0 := by
  have a : (0:ℝ) < m := by positivity
  have b := eps_pos.trans h
  have t : profile j m s 1 ≤ 1-1/m/s := by
    have v : Continuous (mix j s) := (Smoothing.bump_diff _ _ _).continuous
    have w : 0 ≤ 1-1/m/s :=
      sub_nonneg.mpr ((div_le_one b).mpr ((div_le_iff₀ a).mpr u))
    unfold profile ramp
    refine (intervalIntegral.integral_mono_on (by linarith [eps_pos] : s-eps ≤ s)
      (ramp_int j h _) ((show Continuous (fun t => mix j s t*(1-1/m/s)) by
        fun_prop).intervalIntegrable _ _) ?_).trans_eq ?_
    · intro x i
      rw [Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (max_le (sub_le_sub_left
        (div_le_div_of_nonneg_left (by positivity) (by linarith [i.1] : 0 < x) i.2) _) w)
        (mix_pos p _ _)
    · rw [intervalIntegral.integral_mul_const,mix_mass p,one_mul]
  have v : profile j m s 0 = 1 := by simp [profile,ramp_zero p]
  rw [slope,v]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left t 1) a.le)
  exact le_of_eq (by field_simp;ring)

theorem bend_bounds (p : 0 < j) (q : 0 < m) (h : 1/101 ≤ s-eps) (u : 1 ≤ eps*m) :
    Close 101 (10^5*eps) (slope j m s 0) (1/s) := by
  have v : eps < s := by linarith
  have w := slope_start p q v (u.trans (mul_le_mul_of_nonneg_right v.le (by positivity)))
  have t := slope_bound p q v 0
  obtain ⟨a,b,c⟩ := inverse_shift h
  have z := eps_pos.trans v
  exact ⟨by rw [abs_of_nonneg t.1];exact t.2.trans b,
    by rw [abs_of_pos (by positivity)];exact a.trans b,
    by rw [abs_of_nonneg (sub_nonneg.mpr w)];linarith⟩
end
end Explicit.Lattice.Rays
