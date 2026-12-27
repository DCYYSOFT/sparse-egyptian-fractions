import Explicit.Mixed
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*} (P : Probability Ω) {k : ℕ}

theorem summed_diagonal (hk : 0 < (k:ℝ)) (X Y : Scores Ω k) (D : ℝ)
    (same : ∀ x i, k * P.cov (fun n => X n x i) (fun n => Y n x i) ≤ D)
    (cross : ∀ x i y j, (x,i) ≠ (y,j) →
      (k:ℝ)^2 * |P.cov (fun n => X n x i) (fun n => Y n y j)| ≤ 0.00000001) :
    Diagonal (pairCov P (group X) (group Y)) D 0.00000001 := by
  have t := group_diagonal P X Y (D/k) (0.00000001/k^2)
    (fun x i => le_add_of_le_of_nonneg ((le_div_iff₀ hk).mpr (by rw [mul_comm];exact same x i))
      (by positivity))
    (fun x i y j m => (le_div_iff₀ (pow_pos hk 2)).mpr (by rw [mul_comm];exact cross x i y j m))
  rwa [mul_div_cancel₀ _ hk.ne',mul_div_cancel₀ _ (pow_pos hk 2).ne'] at t

def test (U : Vertex → Fin k → Entry → Ω → ℝ) (w : Entry → ℝ) : Scores Ω k :=
  fun n x i => combine w (U x i) n

theorem score_difference (U : Vertex → Fin k → Entry → Ω → ℝ) (j : Freq) :
    (fun n x => group (test U (lifted baseInt)) n x - group (test U (controlWeights j)) n x) =
      group (test U (residualWeights j)) := by
  funext n x
  simp only [group,test,combine_residual,sum_sub_distrib]

def Separated (P : Probability Ω) (X Y : Scores Ω k) : Prop :=
  ∀ x i y j, (x,i) ≠ (y,j) →
      (k:ℝ)^2 * |P.cov (fun n => X n x i) (fun n => Y n y j)| ≤ 0.00000001
end
end Explicit
