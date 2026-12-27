import Explicit.PrimeControl
namespace Explicit
open Geometry
noncomputable section
variable {k H p N : ℕ} {D : Design k H p}
structure Tests (D : Design k H p) (N : ℕ) where
  P : Probability ℕ
  support : ∀ n ∈ P.space, n ∈ D.window N
  B : ℝ
  enough : 132.23535 ≤ B
  tiny : B ≤ 0.000000000001 * k
  X : Label k → ℕ → ℝ
  U : Label k → Entry → ℕ → ℝ
  primes : ∀ n ∈ P.space, ∀ a, 0 < X a n → (D.F n a).Prime
  shape : ∀ a n, n ∈ P.space → Shape (X a) (U a) B n
  main : Entry → ℝ
  y : ℝ
  y_upper : y ≤ 3.684780999998
namespace Tests
def Y (T : Tests D N) (a : Label k) := combine (lifted baseInt) (T.U a)
structure Estimates (T : Tests D N) : Prop where
  low : ∀ a, |k * T.P.avg (T.X a) - 1| ≤ 0.00000000000001
  mean : ∀ a i, Accurate T.P k (T.U a i) (T.main i)
  plain : ∀ a, Accurate T.P k (T.Y a) T.y
  diagonal : ∀ a i j, Same T.P k T.B (T.U a i) (T.U a j) (entry i j) 0.00000019
  yy : ∀ a b, a ≠ b → Matched T.P k (T.Y a) (T.Y b) T.y T.y
  uz : ∀ a b, a ≠ b → ∀ i j, control j →
    Matched T.P k (T.U a i) (T.U b j) (T.main i) (T.main j)
  xz : ∀ a b, a ≠ b → ∀ j, control j →
    Matched T.P k (T.X a) (T.U b j) 1 (T.main j)

variable (T : Tests D N) (m : T.Estimates)
theorem B_pos : 0 < T.B := by linarith [T.enough]
include T in
theorem k_pos : 0 < (k:ℝ) := by
  have := D.size
  have := D.large
  exact_mod_cast (show 0 < k by omega)

include m
theorem prime_mean (a : Label k) : Accurate T.P k (T.X a) 1 :=
  ⟨by norm_num,(m.low a).trans (by norm_num)⟩

theorem residual_cross (j : Freq) (a b : Label k) (ne : a ≠ b) :
    |off T.P k (combine (residualWeights j) (T.U a)) (combine (residualWeights j) (T.U b))| ≤
      0.00000001 := by
  apply off_rest T.P ((m.yy a b ne).close (m.plain a) (m.plain b))
  · exact fun i l h => (m.uz a b ne i l h).close (m.mean a i) (m.mean b l)
  · intro i l h
    rw [off_symm]
    exact (m.uz b a ne.symm l i h).close (m.mean b l) (m.mean a i)
end Tests
end
end Explicit
