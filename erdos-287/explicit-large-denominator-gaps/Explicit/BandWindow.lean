import Explicit.MovingAverage
namespace Explicit.Smoothing
open Set Filter Real LargeGaps
open scoped ContDiff SchwartzMap
noncomputable section
variable {a b t : ℝ}

theorem band_window (p : 0 < t) (ab : a ≤ b) (l : 0 ≤ a-t) (u : b+t ≤ 1)
    {K : ℝ} (kp : 0 < K) (bound : 3^12*(9*(2*(48/t)^12)) ≤ K) :
    ∃ f : 𝓢(ℝ,ℂ), (∀ x, f x = (band a b t x:ℂ)) ∧ Effective.WindowBound f K := by
  have s : Function.support (band a b t) ⊆ Icc 0 1 := by
    intro x hx
    have v := band_supp p ab hx
    exact ⟨l.trans v.1.le,v.2.le.trans u⟩
  have c := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc s).comp_left
    (show Complex.ofReal 0 = 0 by simp)
  let f : 𝓢(ℝ,ℂ) := c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (band_diff a b t))
  refine ⟨f,fun _ => rfl,window_bound kp (by positivity : 0 ≤ 2*(48/t)^12) ?_ bound⟩
  intro i hi
  change Bounded (iteratedDeriv i (fun x => (band a b t x:ℂ))) _
  rw [complex_iterate (band_diff a b t)]
  constructor
  · intro x hx
    by_contra hn
    have e : band a b t =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hn] with y hy
      exact by by_contra h; exact hy (s h)
    apply hx
    change Complex.ofReal (iteratedDeriv i (band a b t) x) = 0
    rw [e.iteratedDeriv_eq i,iteratedDeriv_const]
    simp
  · intro x
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply (band_deriv p a b hi x).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      ((one_le_div p).mpr (by linarith)) hi) (by norm_num)
end
end Explicit.Smoothing
