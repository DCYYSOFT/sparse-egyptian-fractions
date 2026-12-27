import Explicit.ConcreteLines
namespace Explicit.Design
open Geometry Smoothing LargeGaps Real Finset
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem mass_theorem (m : onset H ≤ M) : D.mass_bound m l := by
  let f := embed (D.singleTest l).toSmoothLine
  let g := embed D.totalTest.toSmoothLine
  have h : Fintype.card (Label k) = H := by simp [Label,Vertex,D.size]
  obtain ⟨i,c⟩ := superpose_cost f g h
  refine D.from_density l m (superpose (Label k) f g) ?_ i
    (c.trans (combined_cost D.large (D.singleTest l) D.totalTest))
  intro r a
  rw [superpose_value,density,Complex.ofReal_mul,Complex.ofReal_prod]
  exact congrArg₂ (· * ·) (prod_congr rfl fun j _ => D.single_value l (a j))
    (D.total_value (sum_nonneg fun j _ => a j))

def actual (m : onset H ≤ M) := D.model m l (D.mass_theorem l m)

theorem actual_adjacency (m : onset H ≤ M) (h : (D.actual l m).Bounds) :
    Adjacent (scale M) (multiplier H k) :=
  D.model_adjacency m l (D.mass_theorem l m) h
end
end Explicit.Design

namespace Explicit
theorem reduce_tests
    (input : ∀ M : ℕ, ∀ m : M₀ ≤ M, ∃ p, (p ≠ 1 → p.Prime ∧ dimension^2 < p) ∧
      ∀ D : Design labels dimension p, (D.actual dim_log m).Bounds) : Goal := by
  apply reduce_moments
  intro M m
  obtain ⟨p,t,h⟩ := input M m
  exact ⟨p,t,fun D => ⟨D.mass_theorem dim_log m,h D⟩⟩
end Explicit
