import Explicit.MellinBound
namespace Explicit.Distribution
open Real MeasureTheory Filter
noncomputable section
def half := {s : ℂ | 1/8 < s.re}
theorem half_open : IsOpen half := isOpen_lt continuous_const Complex.continuous_re

theorem half_connected : IsPreconnected half := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb e
  change 1/8 < (a • x + b • y).re
  simp only [Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul]
  change 1/8 < x.re at hx
  change 1/8 < y.re at hy
  rcases ha.eq_or_lt with t|t
  · subst a; simp at e;simpa [e] using hy
  nlinarith [mul_lt_mul_of_pos_left hx t,mul_le_mul_of_nonneg_left hy.le hb]

theorem transform_diff {A : ℝ → ℂ} {C : ℝ} (a : Measurable A)
    (b : ∀ t : ℝ, 1 < t → ‖A t‖ ≤ C) {s : ℂ} (h : s ∈ half) :
    DifferentiableAt ℂ (transform A) s := by
  have i := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-17/16:ℝ) < -1)
    (by norm_num : (0:ℝ)<1)).const_mul (16*C)
  have m : Measurable (kernelD A s) := by unfold kernelD;fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kernel A) (F' := kernelD A)
    (half_open.mem_nhds h) (Eventually.of_forall fun x => (kernel_meas a x).aestronglyMeasurable)
    (kernel_int a b h) m.aestronglyMeasurable ?_ i ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t u
    exact fun _ w => kernelD_le w u (b t u)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t u
    intro x _
    have p : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans u).ne'
    exact (((hasDerivAt_id' x).add_const 1).neg.const_cpow (Or.inl p)).const_mul (A t)

theorem continue_half {f g : ℂ → ℂ} (a : ∀ s ∈ half, DifferentiableAt ℂ f s)
    (b : ∀ s ∈ half, DifferentiableAt ℂ g s) (c : ∀ s : ℂ, 1 < s.re → f s = g s) :
    Set.EqOn f g half := by
  have t {u : ℂ → ℂ} (m : ∀ s ∈ half, DifferentiableAt ℂ u s) : AnalyticOnNhd ℂ u half :=
    DifferentiableOn.analyticOnNhd (fun s h => (m s h).differentiableWithinAt) half_open
  apply (t a).eqOn_of_preconnected_of_eventuallyEq (t b) half_connected
    (show (2:ℂ) ∈ half by change (1:ℝ)/8 < (2:ℂ).re;norm_num)
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2:ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with s h
  exact c s h
end
end Explicit.Distribution
