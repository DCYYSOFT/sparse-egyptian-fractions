import Explicit.Tests
import Explicit.PrimeSize
import Explicit.RawBounds
namespace Explicit.Mark
open Geometry
noncomputable section
set_option maxRecDepth 8192
theorem base_square (j N F : ℕ) :
    ∃ a b c : ℝ, 0 ≤ c ∧ U j N F 0 = c*a^2 ∧ U j N F 1 = c*a*b ∧ U j N F 2 = c*b^2 := by
  by_cases g : rough N F
  · refine ⟨sieve j N F (271437000/10^9),sieve j N F (225014750/10^9),1,by norm_num,?_⟩
    norm_num [U,g,marks,s,z,first,second,pow_two]
  · exact ⟨0,0,0,le_rfl,by simp [U,g]⟩

variable {k H p M : ℕ} (D : Design k H p)

def values (N : ℕ) (a : Label k) (i : Entry) (n : ℕ) := U (1000*H) N (D.F n a) i

theorem pointwise (m : onset H ≤ M) (a : Label k) (n : ℕ) (g : n ∈ D.grid (scale M)) :
    Shape (indicator D a) (values D (scale M) a) 1 n := by
  have v := (Finset.mem_filter.mp g).1
  by_cases f : (D.F n a).Prime
  · refine Or.inr ⟨by simp [indicator,f],?_⟩
    intro i
    rw [div_one]
    exact at_prime (Nat.mul_pos (by decide) D.dim_pos) f (D.coord_large m v a)
      (D.prime_rough m v f) i
  · exact Or.inl ⟨by simp [indicator,f],base_square _ _ _⟩
end
end Explicit.Mark
