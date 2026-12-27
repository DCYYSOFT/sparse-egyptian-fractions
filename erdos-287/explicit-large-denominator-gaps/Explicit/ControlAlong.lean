import Explicit.ControlUnit
namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
open scoped Classical
variable {k H p B q : ℕ} (D : Design k H p) (e : Order k H 2) (f : D.Assign B q)

def controlEvent (N : ℕ) := (D.grid N).filter fun n =>
  hits (D.pulled (controlMap e) n) (D.controlPool B q) f ∧ q ∣ D.F n (e (.inr 1))

theorem control_along (v : q = 1 ∨ q.Prime) (u : q.Coprime D.forbidden)
    (N : ℕ) (g : ℕ → ℝ) :
    let a := e (.inr 0)
    let Q := D.baseMod a * (D.controlJoint f*q)
    ∃ r, r.Coprime Q ∧ (∑ n ∈ D.controlEvent e f N, g (D.F n a)) =
      along (D.endpoint a N D.start) (D.endpoint a N D.stop) Q r g := by
  intro a Q
  obtain ⟨x,t⟩ := D.control_class e f v u
  have b := (t x).mpr (Nat.ModEq.refl _)
  refine ⟨D.F x a,D.control_unit e f v u b.1 b.2.1 b.2.2,?_⟩
  have w : D.controlEvent e f N =
      (D.window N).filter fun n => n ≡ x [MOD D.modulus * (D.controlJoint f*q)] := by
    ext n
    simp only [controlEvent,grid,mem_filter,and_assoc,t]
  have s := ((Real.exp_pos _).trans D.endpoints.1).trans D.endpoints.2.1
  rw [w,show Q = D.S.slope a*(D.modulus*(D.controlJoint f*q)) from Nat.mul_assoc _ _ _]
  exact affine_sum (mul_nonneg s.le (Nat.cast_nonneg N))
    (mul_nonneg (s.trans D.endpoints.2.2.1).le (Nat.cast_nonneg N)) (D.S.slope_pos a)
    (D.S.value D.r a) _ x g
end
end Explicit.Design
