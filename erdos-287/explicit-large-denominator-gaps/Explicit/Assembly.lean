import Explicit.ImageUpper
import Explicit.LabelEdge
import Explicit.Endgame
namespace Explicit
open Geometry
noncomputable section
variable {k H p M : ℕ}
structure Statistics (D : Design k H p) (N : ℕ) where
  P : Probability ℕ
  support : ∀ n ∈ P.space, n ∈ D.window N
  B : ℝ
  enough : 132.23535 ≤ B
  X : Scores ℕ k
  U : Vertex → Fin k → Entry → ℕ → ℝ
  primes : ∀ n ∈ P.space, ∀ x i, 0 < X n x i → (D.F n (x,i)).Prime
  pos : ∀ n ∈ P.space, ∀ x i, 0 ≤ X n x i ∧ X n x i ≤ test U (lifted baseInt) n x i
  low : ∀ x i, 0.99999999999999 ≤ k * P.avg (fun n => X n x i)
  high : ∀ x i, k * P.avg (combine (lifted baseInt) (U x i)) ≤ 3.684781
  square : ∀ x i a b, |k*B*P.cov (U x i a) (U x i b) - entry a b| ≤ 0.0000002
  prime : ∀ x i a, |k*B*P.cov (fun n => X n x i) (U x i a) - primeValue a| ≤ 0.0000001
  rr : ∀ j, Separated P (test U (residualWeights j)) (test U (residualWeights j))
  xc : ∀ j, Separated P X (test U (controlWeights j))

theorem Statistics.adjacent {D : Design k H p} (h : onset H ≤ M) (s : Statistics D (scale M)) :
    Adjacent (scale M) (multiplier H k) := by
  have a := D.size
  have b := D.large
  have g : 0 < k := by omega
  obtain ⟨n,m,x,y,e,⟨i,u⟩,⟨j,v⟩⟩ :=
    label_edge s.P (by exact_mod_cast g) s.enough s.X s.U s.pos s.low s.high s.square s.prime s.rr s.xc
  exact D.hit_scale h (s.support _ m) (a := (x,i)) (b := (y,j)) e
    (s.primes n m x i u) (s.primes n m y j v)

theorem reduce_statistics
    (input : ∀ M ≥ M₀, ∃ p, ∃ D : Design labels dimension p, Nonempty (Statistics D (scale M))) :
    Goal := by
  apply finish
  intro M h
  obtain ⟨p,D,⟨s⟩⟩ := input M h
  exact Statistics.adjacent h s
end
end Explicit
