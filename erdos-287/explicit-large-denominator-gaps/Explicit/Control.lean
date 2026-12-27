import Explicit.Centered
import Explicit.EdgeCriterion
namespace Explicit
open Finset
open scoped ComplexConjugate
noncomputable section
variable {Ω : Type*}

theorem corr_sub (z w u : ℂ) : corr z (w-u) = corr z w - corr z u := by
  rw [corr,map_sub,mul_sub,Complex.sub_re]; rfl

namespace Probability
variable (P : Probability Ω)

def residualHat (Y : Ω → Vertex → ℝ) (C : Freq → Ω → Vertex → ℝ) (i : Ω) (j : Freq) :=
  P.centeredHat (fun n x => Y n x - C j n x) i j

def covariance (X Z : Ω → Vertex → ℝ) (j : Freq) :=
  P.avg (fun i => corr (hat (X i) j) (P.centeredHat Z i j))

theorem control_identity (X Y : Ω → Vertex → ℝ) (C : Freq → Ω → Vertex → ℝ) :
    P.avg (fun i => Envelope.residual (X i) (Y i) (P.residualHat Y C i)) =
    P.avg (fun i => dot (X i) (P.means Y)) + ∑ j, P.covariance X (C j) j := by
  have e (i : Ω) : Envelope.residual (X i) (Y i) (P.residualHat Y C i) =
      dot (X i) (P.means Y) + ∑ j, corr (hat (X i) j) (P.centeredHat (C j) i j) := by
    unfold Envelope.residual
    have t (j : Freq) : corr (hat (X i) j) (P.residualHat Y C i j) =
        corr (hat (X i) j) (hat (Y i) j) - corr (hat (X i) j) (hat (P.means Y) j) -
          corr (hat (X i) j) (P.centeredHat (C j) i j) := by
      rw [residualHat,P.centered_difference,corr_sub,centeredHat,corr_sub]
    simp_rw [t]
    rw [sum_sub_distrib,sum_sub_distrib,parseval,parseval]
    ring
  simp_rw [e]
  rw [P.add,P.swap]
  rfl

theorem dot_bound (X Y : Ω → Vertex → ℝ) {D : ℝ}
    (pos : ∀ i ∈ P.space, ∀ x, 0 ≤ X i x) (m : ∀ x, P.means Y x ≤ D) :
    P.avg (fun i => dot (X i) (P.means Y)) ≤ D * P.avg (fun i => volume (X i)) := by
  rw [← P.scale]
  apply P.mono
  intro i h
  rw [dot,volume,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (m x) (pos i h x)).trans_eq (mul_comm _ _)
end Probability
end
end Explicit
