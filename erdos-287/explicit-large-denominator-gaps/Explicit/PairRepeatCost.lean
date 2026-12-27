import Explicit.ShortPoint
namespace Explicit.Design
open Real Geometry Products Finset
noncomputable section
variable {k H p M : ℕ} (D : Design k H p)
open Distribution in
theorem pair_repeat_cost (m : onset H ≤ M) (a : Label k) :
    ((D.repeats (scale M) a).card:ℝ) *
      (exp (log (scale M)/10^76)^4 * exp (Distribution.Z (scale M))) ≤
      scale M*exp (-Distribution.Z (scale M)) := by
  let N := scale M
  let B := Distribution.Z N
  have v := scale_pos D.large m
  have g : (H:ℝ)^6 ≤ B/10000 := power_saving D.large m
  have e : 10*B ≤ log N/10^70 := cutoff_floor D.large m
  have y : 10000 ≤ B := Z_lower D.large m
  refine (mul_le_mul_of_nonneg_right (D.repeat_count m a) (by positivity :
    0 ≤ exp (log N/10^76)^4*exp B)).trans ?_
  rw [rpow_def_of_pos v]
  calc
    _ = N*(2*exp ((H:ℝ)^6 + (log N/10^76 + log N/10^76 + log N/10^76 + log N/10^76) + B - log N*(1/10^70))) := by
      simp only [exp_sub,exp_add,N,B]
      ring
    _ ≤ N*exp (-B) := by
      apply mul_le_mul_of_nonneg_left _ v.le
      refine (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      linarith only [e,g,y]
end
end Explicit.Design
