import Explicit.ControlExpand
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps Distribution
noncomputable section
open scoped Classical
variable {k H p M B : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) {a b : Label k}
variable (h : a ≠ b) (w : ShortChoice)
theorem against_expand (m : onset H ≤ M) (c : Clear (scale M) p)
    (z : D.ceiling (scale M) ≤ B) (G : ℕ → ℝ) :
    let N := scale M
    let e := D.twoOrder h
    (D.pairWeights l N h).raw (fun n => G (D.F n a)*w.test D N b n) =
      ∑ q ∈ w.markSet N, ∑ f : D.Assign B q,
        D.controlCoeff l e w N f * ∑ n ∈ D.controlEvent e f N, G (D.F n a) := by
  intro N e
  rw [← sum_congr rfl (fun q u => D.control_expand l e w m c u z (fun n => G (D.F n a))),
    sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have y : e (.inr 1) = b := (D.right_two h).2
  rw [y,← w.factor_sum (D.log_pos_scale m) (D.positive n b)]
  change D.removed l e N n ^ 2 * (G (D.F n a)*w.test D N b n) = _
  rw [ShortChoice.test]
  ring
end
end Explicit.Design
