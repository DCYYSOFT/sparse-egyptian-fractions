import Explicit.MergeCost
namespace Explicit
open LargeGaps MeasureTheory Finset Filter Design
noncomputable section
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable (T : Transform ι μ) (c : ℝ)
def amplify : Transform ι μ where
  x := T.x
  g z := c*T.g z
  xm := T.xm
  hx := T.hx
  finite := T.finite.const_mul _
  moment := by
    simp only [norm_mul,mul_assoc]
    exact T.moment.const_mul _

theorem amp_inverse (x : ι → ℝ) : (amplify T c).inverse x = c*T.inverse x := by
  simp only [Transform.inverse,amplify,mul_assoc,integral_const_mul]
theorem amp_mixed (x : ι → ℝ) : (amplify T c).mixed x = c*T.mixed x := by
  simp only [Transform.mixed,amplify,mul_assoc,integral_const_mul]
theorem amp_weight (H : ℕ) (h : 0 ≤ c) :
    loneWeight (amplify T c) H = fun z => c*loneWeight T H z := by
  funext z
  simp only [loneWeight,amplify,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,mul_assoc]
end
end Explicit
