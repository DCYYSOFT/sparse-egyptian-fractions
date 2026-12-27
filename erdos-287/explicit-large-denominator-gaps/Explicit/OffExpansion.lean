import Explicit.AffineSum
namespace Explicit.Design
open Geometry Finset LargeGaps
open scoped Classical
noncomputable section
variable {k H p d B N : ℕ} (D : Design k H p) (l : 1940400 ≤ Real.log H) (e : Order k H d)
def offEvent (f : D.poolAt B → Pick (Fin (H-d))) (N : ℕ) :=
  (D.grid N).filter fun n => hits (LargeGaps.off e (D.reduced n)) (D.poolAt B) f

theorem off_expanded (h : D.ceiling N ≤ B) (G : ℕ → ℝ)
    (u : ∀ n ∈ D.grid N, G n ≠ 0 → D.sieveSum l N n = D.removed l e N n) :
    (D.weights l N).raw G =
      ∑ f : D.poolAt B → Pick (Fin (H-d)), Lines.pairedCoeff (D.sectionAt l e) (Real.log N)⁻¹ f *
        ∑ n ∈ D.offEvent e f N, G n := by
  simp only [offEvent,sum_filter,mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro n a
  have t : ∀ i, D.F n i ≤ B := fun i =>
    (le_sup (f := D.F n) (mem_univ i)).trans ((le_sup
      (f := fun n => univ.sup (D.F n)) (mem_filter.mp a).1).trans h)
  change (D.sieveSum l N n)^2 * G n = _
  by_cases z : G n = 0
  · simp [z]
  rw [u n a z,removed,sieve_square (D.off_isolated e t),sum_mul]
  simp only [Lines.pairedCoeff,ite_mul,mul_ite,zero_mul,mul_zero]

def endpoint (a : Label k) (N : ℕ) (v : ℝ) :=
  D.S.slope a * (v*N) + D.S.value D.r a
def baseMod (a : Label k) := D.S.slope a * D.modulus

theorem off_along (f : D.poolAt B → Pick (Fin (H-d))) (j : Fin d)
    (N : ℕ) (g : ℕ → ℝ) :
    let a := e (.inr j)
    let q := D.baseMod a * D.joint f
    ∃ r, r.Coprime q ∧ (∑ n ∈ D.offEvent e f N, g (D.F n a)) =
      along (D.endpoint a N D.start) (D.endpoint a N D.stop) q r g := by
  intro a q
  obtain ⟨x,t⟩ := D.off_class e f
  have v := (t x).mpr (Nat.ModEq.refl _)
  refine ⟨D.F x a,D.off_unit e f v.1 v.2 j,?_⟩
  have w : D.offEvent e f N =
      (D.window N).filter fun n => n ≡ x [MOD D.modulus * D.joint f] := by
    ext n
    simp only [offEvent,grid,mem_filter,and_assoc,t]
  have s := ((Real.exp_pos _).trans D.endpoints.1).trans D.endpoints.2.1
  rw [w,show q = D.S.slope a*(D.modulus*D.joint f) from Nat.mul_assoc _ _ _]
  exact affine_sum (mul_nonneg s.le (Nat.cast_nonneg N))
    (mul_nonneg (s.trans D.endpoints.2.2.1).le (Nat.cast_nonneg N)) (D.S.slope_pos a)
    (D.S.value D.r a) _ x g
end
end Explicit.Design
