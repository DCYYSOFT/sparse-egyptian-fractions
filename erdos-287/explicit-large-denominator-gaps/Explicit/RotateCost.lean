import Explicit.RotateValue
namespace Explicit
open MeasureTheory Finset LargeGaps Filter Design
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (T : Transform ι μ) (f : TestLine) {H : ℕ}

theorem rot_spike (H : ℕ) (v : ℝ) (z : β) :
    spike H (fun i => T.x z i+rotation v) ≤
      inflation v ^ (128*H) * spike H (T.x z) := by
  rw [spike,spike,mul_add,mul_one,mul_sum]
  refine add_le_add (one_le_pow₀ (inflation_ge v)) (sum_le_sum ?_)
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (rotation_bound v _ (T.hx z i)) _

theorem rot_majorant (h : Fintype.card ι = H) (z : ℝ × β) :
    loneWeight (rotate T f) H z ≤
      (‖f z.1‖ * inflation z.1^(130*H)) * loneWeight T H z.2 := by
  simp only [loneWeight,rotate,norm_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (rot_spike T H z.1 z.2)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (rot_prod T z.1 z.2)
    (prod_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (pow_nonneg (zero_le_one.trans (inflation_ge _)) _)
        (zero_le_one.trans (spike_ge _ _))))).trans ?_
  rw [h,show 130*H = 128*H+2*H by omega,pow_add]
  exact le_of_eq (by ring)

def lineCost (f : TestLine) (n : ℕ) := ∫ v, ‖f v‖ * inflation v ^ n

theorem weight_meas (H : ℕ) : AEStronglyMeasurable (loneWeight T H) μ := by
  have u : Measurable (fun z => spike H (T.x z)) :=
    measurable_const.add (Finset.measurable_sum _ fun j _ => (T.xm j).norm.pow_const _)
  exact (T.finite.aestronglyMeasurable.norm.mul u.aestronglyMeasurable).mul
    (Finset.measurable_prod _ (fun j _ => (T.xm j).norm.pow_const 2)).aestronglyMeasurable

theorem weight_pos (H : ℕ) (z : β) : 0 ≤ loneWeight T H z :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (zero_le_one.trans (spike_ge _ _)))
    (prod_nonneg fun _ _ => sq_nonneg _)

theorem rot_cost [SigmaFinite μ] (h : Fintype.card ι = H) (i : Integrable (loneWeight T H) μ) :
    Integrable (loneWeight (rotate T f) H) ((MeasureTheory.volume : Measure ℝ).prod μ) ∧
    (∫ z, loneWeight (rotate T f) H z ∂(MeasureTheory.volume : Measure ℝ).prod μ) ≤
      lineCost f (130*H) * ∫ z, loneWeight T H z ∂μ := by
  have j := (inflation_int f (130*H)).mul_prod i
  have a := j.mono' (weight_meas (rotate T f) H) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (weight_pos _ _ _)]
    exact rot_majorant T f h z)
  refine ⟨a,?_⟩
  rw [lineCost,← integral_prod_mul]
  exact integral_mono a j (rot_majorant T f h)
end
end Explicit
