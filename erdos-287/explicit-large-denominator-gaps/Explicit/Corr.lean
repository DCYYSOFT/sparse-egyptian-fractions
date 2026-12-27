import Explicit.Indicator
namespace Explicit
open Finset
open scoped ComplexConjugate
noncomputable section
theorem corr_le (z w : ℂ) : corr z w ≤ ‖z‖*‖w‖ := by
  simpa only [corr,norm_mul,RCLike.norm_conj] using Complex.re_le_norm (z * conj w)

theorem corr_split (z a w : ℂ) :
    corr z w ≤ ‖z-a‖^2 + ‖w‖^2/4 + corr a w := by
  have t := corr_le (z-a) w
  rw [corr,sub_mul,Complex.sub_re] at t
  unfold corr
  nlinarith [sq_nonneg (‖z-a‖-‖w‖/2)]

theorem corr_tangent (z w : ℂ) {c s : ℝ} (cs : 0 < c) (sp : 0 < s) :
    corr z w ≤ (s/(2*c))*‖z‖^2 + (c/(2*s))*‖w‖^2 := by
  apply (corr_le z w).trans
  field_simp
  nlinarith [sq_nonneg (s*‖z‖-c*‖w‖)]

theorem marker_zero_cost {S : Finset Vertex} (a : independent S) (w : ℂ) :
    corr (hat (marker S) 0) w ≤ w.re + G * deficit S -
      (if S.card = 7 then 0 else 0.37) + 0.075 * ‖w‖^2 := by
  have n := graph_bound a
  have u : (deficit S)^2 ≤ 0.3*(G*deficit S - (if S.card = 7 then 0 else 0.37)) := by
    unfold deficit G
    generalize S.card = k at n ⊢
    interval_cases k <;> norm_num
  rw [marker_zero,corr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.conj_re]
  have t : w.re ^ 2 ≤ ‖w‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    nlinarith [sq_nonneg w.im]
  nlinarith [sq_nonneg (deficit S + 0.15*w.re)]
end
end Explicit
