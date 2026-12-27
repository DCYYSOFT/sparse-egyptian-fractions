import Explicit.ShiftPacket
namespace Explicit
open LargeGaps Finset MeasureTheory Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace β] {μ : Measure β}
variable (T : Transform ι μ) (i : ι) {t : ℝ} (v : 0 ≤ t) {r : ι → ℝ} (h : ∀ i, 0 ≤ r i)

include h in
theorem eval_difference (b : Bool) :
    (∫ z, evalPacket (shiftTransform T i v) b r z ∂μ) =
      (∫ z, evalPacket T b r z ∂μ) - ∫ z, evalPacket T b (advance i t r) z ∂μ := by
  rw [← integral_sub (eval_int T b h) (eval_int T b (advance_nonneg i v h))]
  apply integral_congr_ae
  filter_upwards with z
  rw [eval_advance]
  simp only [evalPacket,shiftTransform,shiftFactor]
  ring

include h in
theorem shift_inverse :
    (shiftTransform T i v).inverse r = T.inverse r - T.inverse (advance i t r) := by
  simpa only [evalPacket,Bool.false_eq_true,ite_false,one_mul,Transform.inverse] using
    eval_difference T i v h false

include h in
theorem shift_mixed :
    (shiftTransform T i v).mixed r = T.mixed r - T.mixed (advance i t r) := by
  simpa only [evalPacket,ite_true,Transform.mixed,laplace] using eval_difference T i v h true
end
end Explicit
