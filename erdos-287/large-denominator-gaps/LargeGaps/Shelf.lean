import LargeGaps.RealLine
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
namespace LargeGaps
open Filter Real
open scoped Topology ContDiff
noncomputable section

def shelfFn (a r : ℝ) :=
  smoothTransition (3-2*(a⁻¹*r))*smoothTransition (3+2*(a⁻¹*r))

theorem shelf_core {a r : ℝ} (ha : 0 < a) (hr : |r| ≤ a) : shelfFn a r = 1 := by
  have lo : -1 ≤ a⁻¹*r := (le_inv_mul_iff₀ ha).mpr (by linarith [(abs_le.mp hr).1])
  have hi : a⁻¹*r ≤ 1 := (inv_mul_le_iff₀ ha).mpr (by linarith [(abs_le.mp hr).2])
  rw [shelfFn,smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith),one_mul]

theorem shelf_vanish {a r : ℝ} (ha : 0 < a) (hr : 3*a/2 ≤ |r|) : shelfFn a r = 0 := by
  unfold shelfFn
  rcases le_abs.mp hr with h|h
  · have hi : 3/2 ≤ a⁻¹*r := (le_inv_mul_iff₀ ha).mpr (by linarith)
    rw [smoothTransition.zero_of_nonpos (by linarith),zero_mul]
  · have lo : a⁻¹*r ≤ -3/2 := (inv_mul_le_iff₀ ha).mpr (by linarith)
    rw [smoothTransition.zero_of_nonpos (x := 3+2*(a⁻¹*r)) (by linarith),mul_zero]

def shelf {a : ℝ} (ha : 0 < a) : SmoothLine where
  f := shelfFn a
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(3*a/2)) (b := 3*a/2))
    intro r hr
    apply abs_le.mp
    exact le_of_not_ge (fun h => hr (shelf_vanish ha h))
  smooth := by
    unfold shelfFn
    exact (smoothTransition.contDiff.comp (by fun_prop :
      ContDiff ℝ ∞ (fun r => 3-2*(a⁻¹*r)))).mul
      (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun r => 3+2*(a⁻¹*r))))

theorem shelf_deriv_region {a r : ℝ} (ha : 0 < a)
    (h : deriv (shelf ha).f r ≠ 0) : a ≤ |r| ∧ |r| ≤ 3*a/2 := by
  constructor
  · by_contra! lt
    have e : (shelf ha).f =ᶠ[𝓝 r] (fun _ => 1) := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds lt)] with x hx
      exact shelf_core ha (le_of_lt hx)
    exact h (e.deriv_eq.trans (deriv_const _ _))
  · by_contra! lt
    have e : (shelf ha).f =ᶠ[𝓝 r] (fun _ => 0) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds lt)] with x hx
      exact shelf_vanish ha (le_of_lt hx)
    exact h (e.deriv_eq.trans (deriv_const _ _))
end
end LargeGaps
