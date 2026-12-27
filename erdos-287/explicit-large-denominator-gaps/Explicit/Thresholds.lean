import Explicit.Budget
import Explicit.Diagonal
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*} (P : Probability Ω)
def quadCeil (j : Freq) : ℝ := if j = 0 then 1.010003 else 0.051670
def mixCeil (j : Freq) : ℝ := if j = 0 then 0.3067553 else 0.98316

def pairCov (X Y : Ω → Vertex → ℝ) (x y : Vertex) :=
  P.cov (fun n => X n x) (fun n => Y n y)

theorem rate_room (j : Freq) :
    (quadCeil j + 0.000005) / 132.235 / 26 + 0.00000001 ≤ sigma j ^ 2 := by
  unfold quadCeil sigma
  split <;> norm_num

theorem controlled_edge (X Y : Ω → Vertex → ℝ) (C : Freq → Ω → Vertex → ℝ)
    (h : ∀ i ∈ P.space, ∀ x, 0 ≤ X i x ∧ X i x ≤ Y i x)
    (xmean : 0.99999999999999 ≤ P.avg (fun i => volume (X i)))
    (ymean : ∀ x, P.means Y x ≤ 3.684781)
    (var : ∀ j, let R := fun i x => Y i x - C j i x
                Diagonal (pairCov P R R) ((quadCeil j + 0.000005) / 132.235) 0.00000001)
    (mix : ∀ j, Diagonal (pairCov P X (C j)) (mixCeil j / 132.235) 0.00000001) :
    ∃ i ∈ P.space, ∃ x y, linked x y ∧ 0 < X i x ∧ 0 < X i y := by
  apply marked_edge P rates X Y C h xmean ymean
  · intro j
    unfold Probability.residualHat
    rw [P.variance_sum]
    exact (diagonal_bound (var j) j).trans (rate_room j)
  · apply fees_bound
    intro j
    rw [P.moments_sum]
    refine (diagonal_bound (mix j) j).trans ?_
    unfold mixCeil capMix
    split <;> norm_num
end
end Explicit
