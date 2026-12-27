import Explicit.SectionEnergy
namespace Explicit.Design
open Geometry Finset LargeGaps MeasureTheory Filter Real
noncomputable section
variable {k H d p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem core_algebra {D A Z t : ℝ} (u : 0 < D) (h : d ≤ H) :
    Z*D^H*t*(A^2/D)^d = Z*(A^(2*d)*(D^(H-d)*t)) := by
  have a : D^H = D^(H-d)*D^d := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [a,div_pow,pow_mul]
  field_simp

theorem J_eq (m : onset H ≤ M) : (D.energy m l).J = D.Z (scale M) * D.sectionCore l 1 := by
  have t := core_algebra (D := (D.slice l).D) (A := (D.slice l).A) (Z := D.Z (scale M))
    (t := (D.slice l).retainedPart D.cut 1) (D.slice l).d_pos (show 1 ≤ H from D.dim_pos)
  rw [pow_one] at t
  exact t

theorem K_eq (m : onset H ≤ M) : (D.energy m l).K = D.Z (scale M) * D.sectionCore l 2 := by
  exact core_algebra (A := (D.slice l).A) (t := (D.slice l).retainedPart D.cut 2)
    (Z := D.Z (scale M)) (D.slice l).d_pos (show 2 ≤ H by have := D.large;omega)

end
end Explicit.Design
