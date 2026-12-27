import Explicit.CrossError
import Explicit.RotateCost
namespace Explicit
open LargeGaps Finset MeasureTheory Filter Design
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (T : Transform ι μ) (i : ι) {t : ℝ}

def shiftFactor (t : ℝ) (z : β) := 1 - Complex.exp (-T.x z i * t)

theorem shift_meas (t : ℝ) : Measurable (shiftFactor T i t) :=
  measurable_const.sub (Complex.continuous_exp.measurable.comp ((T.xm i).neg.mul_const _))

theorem shift_norm (v : 0 ≤ t) (z : β) : ‖shiftFactor T i t z‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.ofReal_im,T.hx,mul_zero,sub_zero,neg_one_mul]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr v)]

def shiftTransform (v : 0 ≤ t) : Transform ι μ where
  x := T.x
  g z := shiftFactor T i t z * T.g z
  xm := T.xm
  hx := T.hx
  finite := by
    apply (T.finite.norm.const_mul (2:ℝ)).mono'
      ((shift_meas T i t).aestronglyMeasurable.mul T.finite.aestronglyMeasurable)
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (shift_norm T i v z) (norm_nonneg _)
  moment := by
    simp only [norm_mul,mul_assoc]
    refine (T.moment.const_mul (2:ℝ)).mono'
      ((shift_meas T i t).norm.aestronglyMeasurable.mul T.moment.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (shift_norm T i v z) (by positivity)

theorem shift_cost (v : 0 ≤ t) (H : ℕ) (g : Integrable (loneWeight T H) μ) :
    Integrable (loneWeight (shiftTransform T i v) H) μ ∧
    (∫ z, loneWeight (shiftTransform T i v) H z ∂μ) ≤ 2*∫ z, loneWeight T H z ∂μ := by
  have b (z : β) : loneWeight (shiftTransform T i v) H z ≤ 2*loneWeight T H z := by
    have r := mul_le_mul_of_nonneg_right (shift_norm T i v z) (weight_pos T H z)
    simpa only [loneWeight,shiftTransform,norm_mul,mul_assoc] using r
  have a := g.const_mul (2:ℝ)
  have c := a.mono' (weight_meas (shiftTransform T i v) H) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (weight_pos _ _ _)]
    exact b z)
  exact ⟨c,(integral_mono c a b).trans_eq (integral_const_mul _ _)⟩
end
end Explicit
