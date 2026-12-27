import Explicit.Control
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*} (P : Probability Ω) (E : Envelope)

theorem marked_edge (X Y : Ω → Vertex → ℝ) (C : Freq → Ω → Vertex → ℝ)
    (h : ∀ i ∈ P.space, ∀ x, 0 ≤ X i x ∧ X i x ≤ Y i x)
    (xmean : 0.99999999999999 ≤ P.avg (fun i => volume (X i)))
    (ymean : ∀ x, P.means Y x ≤ 3.684781)
    (var : ∀ j, P.avg (fun i => ‖P.residualHat Y C i j‖^2) ≤ E.s j ^ 2)
    (budget : ∑ j, (P.covariance X (C j) j + E.charge j (E.s j^2)) ≤ 0.02949) :
    ∃ i ∈ P.space, ∃ x y, linked x y ∧ 0 < X i x ∧ 0 < X i y := by
  apply E.edge_criterion P X Y (P.residualHat Y C) h (P.center_zero (fun i x => Y i x - C 0 i x)) var
  rw [P.control_identity]
  rw [sum_add_distrib] at budget
  have t := P.dot_bound X Y (fun i m x => (h i m x).1) ymean
  unfold G
  linarith only [budget,t,xmean]
end
end Explicit
