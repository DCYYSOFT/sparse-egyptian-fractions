import LargeGaps.MarkLine
namespace LargeGaps.SmoothLine
open Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section
variable (v : SmoothLine)

theorem diff_size :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 < x → ∀ t : ℝ, |(v.diff x).f t| ≤ K*x := by
  obtain ⟨K,k⟩ := v.compact.deriv.exists_bound_of_continuous (v.smooth.continuous_deriv (by simp))
  refine ⟨K,(norm_nonneg _).trans (k 0),?_⟩
  intro x hx t
  obtain ⟨s,_,h⟩ := exists_deriv_eq_slope v.f (lt_add_of_pos_right t hx)
    v.smooth.continuous.continuousOn (v.smooth.differentiable (by simp)).differentiableOn
  have e := k s
  rw [h,add_sub_cancel_left,Real.norm_eq_abs,abs_div,abs_of_pos hx,div_le_iff₀ hx,abs_sub_comm] at e
  exact e

def slopeLine : SmoothLine where
  f := deriv v.f
  compact := v.compact.deriv
  smooth := (contDiff_infty_iff_deriv.mp v.smooth).2

theorem diff_deriv (x t : ℝ) : deriv (v.diff x).f t = (v.slopeLine.diff x).f t := by
  have d (z : ℝ) := (v.smooth.differentiable (by simp) z).hasDerivAt
  change deriv (fun y => v.f y - v.f (y+x)) t = deriv v.f t - deriv v.f (t+x)
  exact ((d t).sub (HasDerivAt.comp_add_const t x (d (t+x)))).deriv

theorem diff_energy {r : ℝ} (hr : 0 < r) (hv : ∀ t, r ≤ t → v.f t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → lineEnergy (v.diff x) ≤ C*x^2 := by
  obtain ⟨K,hk,k⟩ := v.slopeLine.diff_size
  refine ⟨r*K^2,by positivity,?_⟩
  intro x hx
  have z : ∀ y ∈ Ioi (0:ℝ) \ Ioc 0 r, deriv (v.diff x).f y ^ 2 = 0 := by
    intro y hy
    have u : r < y := lt_of_not_ge (fun a => hy.2 ⟨hy.1,a⟩)
    have e : (v.diff x).f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [lt_mem_nhds u] with t ht
      exact v.cut_diff hx.le hv _ ht.le
    rw [e.deriv_eq,deriv_const']
    simp
  rw [lineEnergy,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self z]
  apply le_trans (b := ∫ _ in Ioc (0:ℝ) r, (K*x)^2)
  · apply setIntegral_mono_on ((energy_integrable _).mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc
    intro t _
    rw [diff_deriv,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (k x hx t) 2
  · rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hr.le,smul_eq_mul]
    exact le_of_eq (by ring)
end
end LargeGaps.SmoothLine
