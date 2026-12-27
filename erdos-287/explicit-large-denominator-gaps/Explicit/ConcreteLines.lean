import Explicit.TiltRate
namespace Explicit.Design
open Smoothing LargeGaps Real
noncomputable section
variable {k H p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
include D in
theorem smooth_order : 0 < 1000*H := Nat.mul_pos (by decide) D.dim_pos

def totalTest : Controlled H where
  f := totalLine (1000*H)
  compact := compact_unit (total_support D.smooth_order)
  smooth := total_smooth _
  support := total_support D.smooth_order
  bounds _ h x _ := total_bound D.large h x

include D l in
theorem single_support : ∀ x, 1 < |x| →
    tilted (unitLength H) (cutoff H) (1000*H) x = 0 :=
  tilted_support (unit_pos D.dim_pos l) (by linarith [cutoff_low l]) D.smooth_order
    ((small_coordinate D.dim_pos l).trans (by norm_num))

def singleTest : Controlled H where
  f := tilted (unitLength H) (cutoff H) (1000*H)
  compact := compact_unit (D.single_support l)
  smooth := tilted_diff (unit_pos D.dim_pos l) D.smooth_order _
  support := D.single_support l
  bounds j t x m := by
    have u := unit_pos D.dim_pos l
    have v : 1 ≤ cutoff H := by linarith [cutoff_low l]
    have a := tilt_rate D.large u v (((D.slice l).d_floor D.large l).trans (D.slice l).d_upper)
    refine (tilted_bound u v D.smooth_order t m).trans ?_
    have b : 0 < unitLength H*cutoff H-unitLength H*(cutoff H/2) := by nlinarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a _) (by norm_num)

theorem total_value {x : ℝ} (h : 0 ≤ x) :
    embed D.totalTest.toSmoothLine x = (D.cut.f x:ℂ) := by
  change Complex.ofReal (totalLine (1000*H) x) = _
  rw [totalLine,step_flat zero_lt_one D.smooth_order (by linarith : -x ≤ 0),one_mul]
  rfl

theorem single_value {x : ℝ} (h : 0 ≤ x) :
    weightedValue (embed (D.singleTest l).toSmoothLine) x = ((D.slice l).g x:ℂ) := by
  change Complex.exp (-(x:ℂ))*Complex.ofReal (tilted (unitLength H) (cutoff H) (1000*H) x) = _
  rw [tilted,safeDecay,leftStep,step_flat (half_pos (unit_pos D.dim_pos l))
    D.smooth_order (by linarith : -x ≤ 0),mul_one,Complex.ofReal_mul,Complex.ofReal_exp,
    ← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]
  rfl
end
end Explicit.Design
