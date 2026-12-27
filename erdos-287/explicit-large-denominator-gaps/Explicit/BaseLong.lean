import Explicit.GuardBound
namespace Explicit.Design
open Geometry Real Finset Mark Products Distribution
noncomputable section
open scoped Classical
set_option maxRecDepth 8192
variable {k H p M n : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
def longAt (N : ℕ) (a : Label k) (n : ℕ) :=
  0.97*D.shortAt N a (271437000/10^9) n + 0.03*D.shortAt N a (225014750/10^9) n
def longSquare (N : ℕ) (a b : Label k) (n : ℕ) :=
  D.longAt N a n ^ 2 * D.longAt N b n ^ 2

theorem base_long (m : onset H ≤ M) (c : Clear (scale M) p) (a : Label k)
    (g : n ∈ D.grid (scale M)) :
    (D.actual l m).Y a n =
      if rough (scale M) (D.F n a) then D.longAt (scale M) a n ^ 2 else 0 := by
  change combine (lifted baseInt) (values D (scale M) a) n = _
  rw [combine_base]
  by_cases r : rough (scale M) (D.F n a)
  · simp only [values,U,ite_eq_left r,D.rough_sieve m c g a r,longAt,shortAt]
    norm_num [marks,Mark.s,Mark.z,Mark.first,Mark.second]
    ring
  · simp [values,U,r]
end
end Explicit.Design
