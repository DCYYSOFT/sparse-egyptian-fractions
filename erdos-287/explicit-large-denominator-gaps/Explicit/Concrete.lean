import Explicit.Model
namespace Explicit
open Geometry
noncomputable section
variable {k H p M : ℕ} (D : Design k H p)
namespace Design
def mass_bound (m : onset H ≤ M) (l : 1940400 ≤ Real.log H) :=
  |(D.weights l (scale M)).mass/(D.energy m l).I-1| ≤ 0.000000000000000001

include D in
theorem k_pos : 0 < k := by have := D.large; have := D.size; omega

def model (m : onset H ≤ M) (l : 1940400 ≤ Real.log H) (a : D.mass_bound m l) :
    RawTests D (scale M) where
  W := D.weights l (scale M)
  S := (D.energy m l).scales D.size D.k_pos l _ a
  support _ t := (Finset.mem_filter.mp t).1
  U := Mark.values D (scale M)
  shape := Mark.pointwise D m
  main := Mark.main
  y := Mark.yMain
  y_upper := Mark.y_bound.2

theorem model_adjacency (m : onset H ≤ M) (l : 1940400 ≤ Real.log H) (a : D.mass_bound m l)
    (b : (D.model m l a).Bounds) : Adjacent (scale M) (multiplier H k) :=
  RawTests.adjacent m _ b
end Design

theorem reduce_moments
    (input : ∀ M : ℕ, ∀ m : M₀ ≤ M, ∃ p, (p ≠ 1 → p.Prime ∧ dimension^2 < p) ∧
      ∀ D : Design labels dimension p,
        ∃ a : D.mass_bound m dim_log, (D.model m dim_log a).Bounds) : Goal := by
  apply finish
  intro M m
  obtain ⟨p,t,b⟩ := input M m
  obtain ⟨D⟩ := Design.exists_design dim_ten (by linarith [dim_log]) (k := labels) rfl t
  obtain ⟨a,c⟩ := b D
  exact D.model_adjacency m dim_log a c
end
end Explicit
