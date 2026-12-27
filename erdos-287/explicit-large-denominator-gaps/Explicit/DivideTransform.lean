import Explicit.OrthantCore
namespace Explicit
open MeasureTheory Finset LargeGaps Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable (T : Transform ι μ)

theorem product_ge (z : β) : 1 ≤ ‖∏ i, T.x z i‖ := by
  rw [norm_prod]
  exact one_le_prod₀ fun i _ => (T.hx z i).symm.le.trans (Complex.re_le_norm _)

theorem div_weight (z : β) : ‖T.g z / ∏ i, T.x z i‖ ≤ ‖T.g z‖ := by
  rw [norm_div]
  exact div_le_self (norm_nonneg _) (product_ge T z)

theorem div_meas : AEStronglyMeasurable (fun z => T.g z / ∏ i, T.x z i) μ :=
  (T.finite.aemeasurable.div
    (Finset.measurable_prod univ (fun i _ => T.xm i)).aemeasurable).aestronglyMeasurable

def divided : Transform ι μ where
  x := T.x
  g z := T.g z / ∏ i, T.x z i
  xm := T.xm
  hx := T.hx
  finite := T.finite.norm.mono' (div_meas T) (Eventually.of_forall (div_weight T))
  moment := by
    have m := div_meas T
    refine T.moment.mono' (m.norm.mul (Finset.measurable_prod univ
      (fun i _ => (T.xm i).norm.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _)
      (prod_nonneg fun _ _ => sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (div_weight T z) (prod_nonneg fun _ _ => sq_nonneg _)

theorem divided_mixed (r : ι → ℝ) :
    (divided T).mixed r = (-1:ℂ)^Fintype.card ι * T.inverse r := by
  rw [Transform.mixed,Transform.inverse,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [divided,laplace,prod_mul_distrib,prod_neg,card_univ]
  have e := norm_pos_iff.mp (zero_lt_one.trans_le (product_ge T z))
  field_simp

theorem divided_square (r : ι → ℝ) : (divided T).mixed r ^ 2 = T.inverse r ^ 2 := by
  rw [divided_mixed,mul_pow,← pow_mul,mul_comm (Fintype.card ι) 2,pow_mul]
  norm_num
end
end Explicit
