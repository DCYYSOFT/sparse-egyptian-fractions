import Explicit.NormalizeError
import Explicit.MatrixRange
namespace Explicit
open Geometry
noncomputable section
variable {k H p N : ℕ} {D : Design k H p}
def indicator (D : Design k H p) (a : Label k) (n : ℕ) : ℝ := if (D.F n a).Prime then 1 else 0
structure RawTests (D : Design k H p) (N : ℕ) where
  W : Weights ℕ
  S : Scales W k
  support : ∀ n ∈ W.space, n ∈ D.window N
  U : Label k → Entry → ℕ → ℝ
  shape : ∀ a n, n ∈ W.space → Shape (indicator D a) (U a) 1 n
  main : Entry → ℝ
  y : ℝ
  y_upper : y ≤ 3.684780999998

theorem Shape.div {Ω : Type*} {n : Ω} {X : Ω → ℝ} {U : Entry → Ω → ℝ} {B : ℝ}
    (h : Shape X U 1 n) (p : 0 < B) :
    Shape (fun i => X i/B) (fun j i => U j i/B) B n := by
  rcases h with ⟨x,a,b,s,t,u,v,w⟩|⟨x,g⟩
  · refine Or.inl ⟨by simp [x],a,b,s/B,div_nonneg t p.le,?_,?_,?_⟩ <;>
      simp only [u,v,w] <;> ring
  · exact Or.inr ⟨by simp [x],fun i => by simp [g]⟩

namespace RawTests
variable (T : RawTests D N)
def Y (a : Label k) := combine (lifted baseInt) (T.U a)
def normalize : Tests D N where
  P := T.S.P
  support := T.support
  B := T.S.B
  enough := T.S.size
  tiny := by rw [Scales.B,mul_comm];exact mul_le_mul_of_nonneg_right T.S.small T.S.pos.le
  X a n := indicator D a n / T.S.B
  U a i n := T.U a i n / T.S.B
  primes n _ a g := by
    by_contra t
    simp [indicator,t] at g
  shape a n m := (T.shape a n m).div T.S.bp
  main := T.main
  y := T.y
  y_upper := T.y_upper

theorem normalized_y (a : Label k) : T.normalize.Y a = fun n => T.Y a n / T.S.B :=
  Weights.scaled_linear _ _ _
end RawTests
end
end Explicit
