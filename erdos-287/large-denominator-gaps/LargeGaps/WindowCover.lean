import LargeGaps.Response
namespace LargeGaps
open Set MeasureTheory
open scoped SchwartzMap ContDiff
noncomputable section

structure WindowCover (a b t : ℝ) where
  ψ : 𝓢(ℝ,ℂ)
  nn : ∀ x, 0 ≤ (ψ x).re
  one : ∀ x ∈ Icc a b, (ψ x).re = 1
  supp : ∀ x, ψ x ≠ 0 → x ∈ Icc (a-t) (b+t)
  area : (∫ x : ℝ, ψ x).re ≤ b-a+2*t

set_option maxHeartbeats 550000 in
def cover_window {a b t : ℝ} (ab : a < b) (ht : 0 < t) : WindowCover a b t := by
  let F := fun x => (1-flat (a-t) a x)*flat b (b+t) x
  have s : ContDiff ℝ ∞ F := (contDiff_const.sub (flat_smooth _ _)).mul (flat_smooth _ _)
  have supp : Function.support F ⊆ Icc (a-t) (b+t) := by
    intro x hx
    change F x ≠ 0 at hx
    constructor
    · by_contra! h
      exact hx (by simp [F,flat_left (by linarith : a-t<a) h.le])
    · by_contra! h
      exact hx (by simp [F,flat_right (by linarith : b<b+t) h.le])
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc supp
  have c : HasCompactSupport (fun x => (F x : ℂ)) := hc.comp_left (show Complex.ofReal 0 = 0 by simp)
  let ψ : 𝓢(ℝ,ℂ) := c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp s)
  refine ⟨ψ,?_,?_,?_,?_⟩
  · intro x
    change 0 ≤ F x
    unfold F
    exact mul_nonneg (sub_nonneg.mpr (flat_range _ _ x).2) (flat_range _ _ x).1
  · intro x hx
    change F x = 1
    simp [F,flat_right (by linarith : a-t<a) hx.1,flat_left (by linarith : b<b+t) hx.2]
  · intro x hx
    exact supp (show F x ≠ 0 from fun h => hx (by change (F x:ℂ) = 0; simp [h]))
  · have re : (∫ x : ℝ, ψ x).re = ∫ x, F x := by
      change (∫ x, (F x:ℂ)).re = _
      rw [integral_complex_ofReal,Complex.ofReal_re]
    rw [re,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (a-t) (b+t))
      (fun x h => Classical.byContradiction fun y => h (supp y))]
    have le : ∀ x ∈ Icc (a-t) (b+t), F x ≤ (1:ℝ) := fun x _ =>
      (mul_le_of_le_one_left (flat_range _ _ x).1 (sub_le_self _ (flat_range _ _ x).1)).trans
        (flat_range _ _ x).2
    apply (setIntegral_mono_on (s.continuous.integrableOn_Icc)
      (continuous_const.integrableOn_Icc) measurableSet_Icc le).trans
    rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,mul_one,max_eq_left (by linarith)]
    linarith
end
end LargeGaps
