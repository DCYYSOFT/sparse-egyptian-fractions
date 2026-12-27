import Explicit.ShiftSpectrum
namespace Explicit
open MeasureTheory Finset LargeGaps Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (T : Transform ι μ) (f : TestLine)

theorem rot_prod (v : ℝ) (z : β) :
    (∏ i, ‖T.x z i+rotation v‖^2) ≤
      inflation v ^ (2*Fintype.card ι) * ∏ i, ‖T.x z i‖^2 := by
  refine (prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (rotation_bound v _ (T.hx z i)) 2)).trans ?_
  simp only [mul_pow,prod_mul_distrib,prod_const,card_univ,pow_mul,le_refl]

def rotate : Transform ι ((MeasureTheory.volume : Measure ℝ).prod μ) where
  x z i := T.x z.2 i + rotation z.1
  g z := f z.1*T.g z.2
  xm i := ((T.xm i).comp measurable_snd).add (by unfold rotation vertical;fun_prop)
  hx z i := by rw [Complex.add_re,rotation_re,T.hx,add_zero]
  finite := f.integrable.mul_prod T.finite
  moment := by
    have u := (inflation_int f (2*Fintype.card ι)).mul_prod T.moment
    apply u.mono'
    · have a (i : ι) : Measurable (fun z : ℝ × β => T.x z.2 i + rotation z.1) :=
        ((T.xm i).comp measurable_snd).add (by unfold rotation vertical;fun_prop)
      exact (f.integrable.mul_prod T.finite).aestronglyMeasurable.norm.mul
        (Finset.measurable_prod _ (fun i _ => (a i).norm.pow_const 2)).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (prod_nonneg fun _ _ => sq_nonneg _)),norm_mul]
      refine (mul_le_mul_of_nonneg_left (rot_prod T z.1 z.2) (by positivity :
        0 ≤ ‖f z.1‖*‖T.g z.2‖)).trans ?_
      exact le_of_eq (by ring)
end
end Explicit
