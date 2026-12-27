import Explicit.BandWindow
namespace Explicit.Smoothing
open MeasureTheory Real Set
open scoped SchwartzMap
variable {a b t : ℝ}
theorem band_area (p : 0 < t) (ab : a ≤ b) (f : 𝓢(ℝ,ℂ))
    (e : ∀ x, f x = (band a b t x:ℂ)) :
    b-a ≤ (∫ x : ℝ, f x).re ∧ (∫ x : ℝ, f x).re ≤ b-a+2*t := by
  have c := (band_diff a b t).continuous
  have s : Function.support (band a b t) ⊆ Icc (a-t) (b+t) := fun x hx =>
    ⟨(band_supp p ab hx).1.le,(band_supp p ab hx).2.le⟩
  have i : Integrable (band a b t) MeasureTheory.volume := c.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc s)
  simp_rw [e,integral_complex_ofReal,Complex.ofReal_re]
  constructor
  · have u := setIntegral_le_integral (s := Icc a b) i
      (Filter.Eventually.of_forall fun x => (band_range p ab x).1)
    apply le_trans _ u
    rw [setIntegral_congr_fun measurableSet_Icc (show EqOn (band a b t) (fun _ => 1) (Icc a b)
      from fun _ m => band_one p m),setIntegral_const,Real.volume_real_Icc,smul_eq_mul,mul_one,
      max_eq_left (by linarith)]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (a-t) (b+t))
      (fun x h => Classical.byContradiction fun y => h (s y))]
    apply (setIntegral_mono_on c.integrableOn_Icc continuous_const.integrableOn_Icc
      measurableSet_Icc (fun x _ => (band_range p ab x).2)).trans
    rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,mul_one,max_eq_left (by linarith)]
    linarith
end Explicit.Smoothing
