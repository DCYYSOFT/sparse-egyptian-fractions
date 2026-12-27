import Explicit.Guard
namespace Explicit.Design
open Geometry Real Finset Mark Products
noncomputable section
open scoped Classical
set_option maxRecDepth 8192
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M) {a b : Label k} (h : a ≠ b)
theorem pair_mono {X Y : ℕ → ℝ} (e : ∀ n ∈ D.grid (scale M), X n ≤ Y n) :
    D.pairAvg l m h X ≤ D.pairAvg l m h Y := by
  have kp : 0 < (D.energy m l).K := (D.actual l m).S.kp
  exact div_le_div_of_nonneg_right (sum_le_sum fun n t => mul_le_mul_of_nonneg_left
    (e n t) ((D.pairWeights l (scale M) h).nn n t)) kp.le

def guardSquare (N : ℕ) (a b : Label k) (x : ℝ) (n : ℕ) :=
  D.guardAt N a n ^ 2 * D.shortAt N b x n ^ 2

theorem guard_bound (x : ℝ) :
    D.pairAvg l m h (D.majorSquare (scale M) a b x) ≤
      D.pairAvg l m h (D.guardSquare (scale M) a b x) := by
  apply D.pair_mono
  intro n _
  unfold majorSquare guardSquare
  split
  next r => rw [D.guard_one m a r,one_pow,one_mul]
  positivity

theorem discard_bound (x : ℝ) :
    D.pairAvg l m h (D.discarded (scale M) a b x) ≤
      D.pairAvg l m h (fun n => D.tinyCount (scale M) b n * D.guardSquare (scale M) a b x n) := by
  apply D.pair_mono
  intro n _
  unfold discarded guardSquare
  split
  next r =>
    rw [D.guard_one m a r.1,one_pow,one_mul]
    exact le_mul_of_one_le_left (sq_nonneg _) (D.count_tiny b r.2)
  unfold tinyCount
  positivity
end
end Explicit.Design
