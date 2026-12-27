import Explicit.DivideTransform
namespace Explicit
open MeasureTheory Finset LargeGaps Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (T : Transform ι μ)

def packetAt (z : β) (r : ι → ℝ) := T.g z * ∏ i, Complex.exp (-T.x z i * r i)

theorem packet_integrable (y : ι → ℝ) :
    Integrable (Function.uncurry (packetAt T))
      (μ.prod (MeasureTheory.volume.restrict (Set.Ici y))) := by
  have j : Integrable (fun x : ι → ℝ => ∏ i, Real.exp (-x i))
      (MeasureTheory.volume.restrict (Set.Ici y)) := by
    rw [volume_pi,← Set.pi_univ_Ici,Measure.restrict_pi_pi]
    apply Integrable.fintype_prod (f := fun _ x => Real.exp (-x))
    intro i
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_neg_Ioi _)
  apply (T.finite.norm.mul_prod j).mono'
  · apply T.finite.aestronglyMeasurable.comp_fst.mul
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro i _
    have a : Measurable (fun p : β × (ι → ℝ) => T.x p.1 i) := (T.xm i).comp measurable_fst
    exact Complex.continuous_exp.measurable.comp (a.neg.mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp measurable_snd)))
  · filter_upwards with p
    simp only [Function.uncurry,packetAt,norm_mul,norm_prod,Complex.norm_exp,
      Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,T.hx,mul_zero,
      sub_zero,neg_one_mul,le_refl]

variable [SigmaFinite μ]
theorem tail_inverse (y : ι → ℝ) :
    (divided T).inverse y = ∫ r in Set.Ici y, T.inverse r := by
  have h := integral_integral_swap (packet_integrable T y)
  change _ = ∫ r in Set.Ici y, ∫ z, packetAt T z r ∂μ
  rw [← h,Transform.inverse]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [packetAt,divided,integral_const_mul]
  rw [volume_pi,← Set.pi_univ_Ici,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
      (fun i r => Complex.exp (-T.x z i*r))]
  have e (i : ι) : (∫ r in Set.Ici (y i), Complex.exp (-T.x z i*r)) =
      Complex.exp (-T.x z i*y i)/(T.x z i) := by
    rw [integral_Ici_eq_integral_Ioi,integral_exp_mul_complex_Ioi
      (by rw [Complex.neg_re,T.hx];norm_num : (-T.x z i).re < 0),neg_div_neg_eq]
  simp_rw [e]
  rw [prod_div_distrib,div_mul_eq_mul_div,mul_div_assoc]
end
end Explicit
