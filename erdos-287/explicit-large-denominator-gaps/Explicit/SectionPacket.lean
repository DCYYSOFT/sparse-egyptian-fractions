import Explicit.SectionTransform
namespace Explicit
open Geometry Finset LargeGaps MeasureTheory Filter
noncomputable section
variable {k H d : ℕ} {β : Type*} [MeasurableSpace β] {μ : Measure β}
variable (T : Transform (Label k) μ) (e : Order k H d)

def sectionPacket (r : Fin (H-d) → ℝ) (z : β) (s : Fin d → ℝ) :=
  packetAt T z (join e r s)

theorem packet_split (r : Fin (H-d) → ℝ) (z : β) (s : Fin d → ℝ) :
    sectionPacket T e r z s =
      (T.g z * ∏ i, Complex.exp (-T.x z (e (.inl i))*r i)) *
      ∏ j, Complex.exp (-T.x z (e (.inr j))*s j) := by
  rw [sectionPacket,packetAt,← e.prod_comp (fun i => Complex.exp (-T.x z i * join e r s i)),
    Fintype.prod_sum_type,mul_assoc]
  simp

theorem sectionPacket_int (r : Fin (H-d) → ℝ) :
    Integrable (Function.uncurry (sectionPacket T e r)) (μ.prod (orthant (Fin d))) := by
  have t : Integrable (fun s : Fin d → ℝ => ∏ i, Real.exp (-s i)) (orthant (Fin d)) :=
    Integrable.fintype_prod (f := fun _ x => Real.exp (-x))
      (μ := fun _ : Fin d => MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) fun _ =>
      integrableOn_exp_neg_Ioi _
  have b := (T.finite.norm.mul_const (∏ i, Real.exp (-r i))).mul_prod t
  refine b.mono' ?_ ?_
  · change AEStronglyMeasurable (fun z : β × (Fin d → ℝ) => sectionPacket T e r z.1 z.2) _
    simp_rw [packet_split]
    refine (T.finite.aestronglyMeasurable.comp_fst.mul ?_).mul ?_
    · apply Measurable.aestronglyMeasurable
      apply Finset.measurable_prod
      intro i _
      exact Complex.continuous_exp.measurable.comp
        (((T.xm _).comp measurable_fst).neg.mul_const _)
    · apply Measurable.aestronglyMeasurable
      apply Finset.measurable_prod
      intro i _
      exact Complex.continuous_exp.measurable.comp (((T.xm _).comp measurable_fst).neg.mul
        (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp measurable_snd)))
  · filter_upwards with z
    simp only [Function.uncurry,packet_split,norm_mul,norm_prod,Complex.norm_exp,
      Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,T.hx,mul_zero,
      sub_zero,neg_one_mul,le_refl]
end
end Explicit
