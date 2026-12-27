import Explicit.ControlAP
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps Distribution
noncomputable section
variable {k H p M B : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable {a b : Label k} (h : a ≠ b) (w : ShortChoice)
set_option maxHeartbeats 500000 in
theorem control_finite (m : onset H ≤ M) (c : Clear (scale M) p)
    {G : ℕ → ℝ} {X : ℝ} {E : ℕ → ℝ} (nn : ∀ n, 0 ≤ E n)
    (t : D.ControlAP a (scale M) G X E) (z : D.ceiling (scale M) ≤ B) :
    let N := scale M
    let e := D.twoOrder h
    |(D.pairWeights l N h).raw (fun n => G (D.F n a)*w.test D N b n) -
      ∑ q ∈ w.markSet N, X/q.totient * pairedMean true (D.controlPool B q)
        (D.sheet l e w.leftLine) (D.sheet l e w.rightLine) (log N)⁻¹| ≤
      ∑ n ∈ controlLevels N, copies H n * E n := by
  intro N e
  let F := fun q (f : D.Assign B q) =>
    (∑ n ∈ D.controlEvent e f N, G (D.F n a)) - X/q.totient/(D.controlJoint f).totient
  have g : e (.inr 0) = a := (D.right_two h).1
  refine le_trans (le_of_eq ?_) (D.control_cost l e w m c F E nn ?_)
  · rw [D.against_expand l h w m c z G,← sum_sub_distrib]
    apply congrArg abs
    refine sum_congr rfl fun q _ => ?_
    rw [pairedMean,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun f _ => ?_
    simp only [controlCoeff,twin,F,denom,ite_true,controlJoint,e,N,div_eq_mul_inv]
    ring
  · intro q i f y
    have t' : D.ControlAP (e (.inr 0)) N G X E := g.symm ▸ t
    have r := D.control_ap_error e w m c t' i f y
    rw [g] at r
    exact r
end
end Explicit.Design
