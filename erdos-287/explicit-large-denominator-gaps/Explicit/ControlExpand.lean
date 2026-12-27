import Explicit.ControlStrip
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps Distribution
noncomputable section
open scoped Classical
variable {k H p M B q : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (w : ShortChoice)

theorem control_expand (m : onset H ≤ M) (c : Clear (scale M) p)
    (u : q ∈ w.markSet (scale M)) (h : D.ceiling (scale M) ≤ B) (G : ℕ → ℝ) :
    let N := scale M
    let b := e (.inr 1)
    (∑ n ∈ D.grid N, if q ∣ D.F n b then
      D.removed l e N n ^ 2 * (G n * D.shortAt N b w.left n * D.shortAt N b w.right n) else 0) =
      ∑ f : D.Assign B q, D.controlCoeff l e w N f * ∑ n ∈ D.controlEvent e f N, G n := by
  intro N b
  simp only [controlEvent,sum_filter,mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro n i
  by_cases d : q ∣ D.F n b
  · have t : ∀ j, D.F n j ≤ B := fun j =>
      (le_sup (f := D.F n) (mem_univ j)).trans ((le_sup
        (f := fun n => univ.sup (D.F n)) (mem_filter.mp i).1).trans h)
    obtain ⟨a,g⟩ := D.mark_valid w m c b u
    have v := D.log_pos_scale m
    have j := w.mark_data v u
    have z := twin_sieve (D.control_isolated e t a d g)
      (D.sheet l e w.leftLine) (D.sheet l e w.rightLine) N
    rw [D.control_strip l e n w.leftLine v (j.imp And.left (fun y => ⟨y.1,y.2.2.1⟩)),
      D.control_strip l e n w.rightLine v (j.imp And.left (fun y => ⟨y.1,y.2.2.2.1⟩)),
      D.control_split,D.control_split,D.short_ramp _ _ _ _ rfl,D.short_ramp _ _ _ _ rfl] at z
    have r := congrArg (fun x => x * G n) z
    simp only [D.control_hits e n a,sum_mul,ite_mul,zero_mul] at r
    unfold b at *
    simp only [d,and_true,ite_true,controlCoeff,mul_ite,mul_zero]
    refine Eq.trans ?_ r
    change _ = D.removed l e N n * D.shortAt N _ w.left n *
      (D.removed l e N n * D.shortAt N _ w.right n) * G n
    ring
  unfold b at d
  simp [b,d]
end
end Explicit.Design
