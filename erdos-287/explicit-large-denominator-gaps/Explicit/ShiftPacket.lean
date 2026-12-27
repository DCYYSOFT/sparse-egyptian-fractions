import Explicit.ShiftTransform
namespace Explicit
open LargeGaps Finset MeasureTheory Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (T : Transform ι μ) (b : Bool)
def evalPacket (r : ι → ℝ) (z : β) := T.g z *
  ∏ i, ((if b then -T.x z i else 1)*Complex.exp (-T.x z i * r i))

theorem eval_int {r : ι → ℝ} (h : ∀ i, 0 ≤ r i) :
    Integrable (evalPacket T b r) μ := by
  refine T.moment.mono' (T.finite.aestronglyMeasurable.mul
    (Finset.measurable_prod _ (fun i _ => ?_)).aestronglyMeasurable) ?_
  · have q := T.xm i
    apply Measurable.mul
    · cases b <;> simp [q]
    exact Complex.continuous_exp.measurable.comp (q.neg.mul_const _)
  filter_upwards with z
  simp only [evalPacket,norm_mul,norm_prod]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity) ?_) (norm_nonneg _)
  intro i _
  have u : 1 ≤ ‖T.x z i‖ := (T.hx z i).symm.le.trans (Complex.re_le_norm _)
  have a : ‖if b then -T.x z i else 1‖ ≤ ‖T.x z i‖ := by cases b <;> simp [u]
  have g : ‖Complex.exp (-T.x z i * r i)‖ ≤ 1 := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,T.hx,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,neg_one_mul,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (h i)
  rw [sq]
  exact mul_le_mul a (g.trans u) (norm_nonneg _) (norm_nonneg _)

variable [DecidableEq ι]
def advance (i : ι) (t : ℝ) (r : ι → ℝ) (j : ι) := r j + if j = i then t else 0
omit [Fintype ι] in
theorem advance_nonneg (i : ι) {t : ℝ} (v : 0 ≤ t) {r : ι → ℝ} (h : ∀ i, 0 ≤ r i) :
    ∀ j, 0 ≤ advance i t r j := by
  intro j
  exact add_nonneg (h j) (by split <;> simp [v])

theorem eval_advance (i : ι) (t : ℝ) (r : ι → ℝ) (z : β) :
    evalPacket T b (advance i t r) z = Complex.exp (-T.x z i * t) * evalPacket T b r z := by
  unfold evalPacket advance
  simp_rw [Complex.ofReal_add,mul_add,Complex.exp_add,← mul_assoc]
  rw [prod_mul_distrib,prod_eq_single i (f := fun j =>
    Complex.exp (-T.x z j * (((if j = i then t else 0):ℝ):ℂ)))]
  · simp only [ite_true];ring
  · intro j _ u
    simp [u]
  · simp
end
end Explicit
