import Explicit.RoughSieve
import Explicit.PairLoss
namespace Explicit.Design
open Geometry Real Finset Mark Distribution
noncomputable section
open scoped Classical
set_option maxRecDepth 8192
variable {k H p M n : ℕ} (D : Design k H p)
def shortAt (N : ℕ) (b : Label k) (x : ℝ) (n : ℕ) :=
  sieve (1000*H) N (D.reduced n b) x
def uncut (N : ℕ) (b : Label k) (j : Entry) (n : ℕ) :=
  marks N (D.F n b) j * D.shortAt N b (s j) n * D.shortAt N b (z j) n
def discarded (N : ℕ) (a b : Label k) (x : ℝ) (n : ℕ) :=
  if rough N (D.F n a) ∧ ¬rough N (D.F n b) then D.shortAt N b x n ^ 2 else 0
def squareAt (N : ℕ) (b : Label k) (x : ℝ) (V : ℕ → ℝ) (n : ℕ) :=
  (V n * D.shortAt N b x n)^2
def supportedAt (N : ℕ) (a : Label k) (V : ℕ → ℝ) :=
  ∀ n ∈ D.grid N, V n ≠ 0 → rough N (D.F n a)

theorem uncut_error (m : onset H ≤ M) (c : Clear (scale M) p)
    (a b : Label k) (j : Entry) (V : ℕ → ℝ) (v : D.supportedAt (scale M) a V)
    (g : n ∈ D.grid (scale M)) :
    |V n * values D (scale M) b j n - V n * D.uncut (scale M) b j n| ≤
      4*(10^21*D.discarded (scale M) a b (s j) n +
        (1/10^21)*D.squareAt (scale M) b (z j) V n) := by
  by_cases r : rough (scale M) (D.F n b)
  · simp only [values,U,ite_eq_left r,D.rough_sieve m c g b r,uncut,shortAt,
      sub_self,abs_zero,discarded,squareAt]
    positivity
  rw [values,U,ite_eq_right r,mul_zero,zero_sub,abs_neg,discarded,squareAt]
  by_cases u : V n = 0
  · rw [u,zero_mul,abs_zero]
    split <;> positivity
  rw [ite_eq_left ⟨v n g u,r⟩,uncut,mul_left_comm,← mul_assoc]
  convert Weights.young8 (D.shortAt (scale M) b (s j) n)
    (V n * D.shortAt (scale M) b (z j) n) _ (D.grid_marks m g b j) using 2
  ring
end
end Explicit.Design
