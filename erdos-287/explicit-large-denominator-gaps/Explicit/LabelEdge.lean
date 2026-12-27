import Explicit.ScoreMeans
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*} (P : Probability Ω) {k : ℕ}

theorem label_edge (hk : 0 < (k:ℝ)) {B : ℝ} (hB : 132.23535 ≤ B)
    (X : Scores Ω k) (U : Vertex → Fin k → Entry → Ω → ℝ)
    (pos : ∀ n ∈ P.space, ∀ x i, 0 ≤ X n x i ∧ X n x i ≤ test U (lifted baseInt) n x i)
    (low : ∀ x i, 0.99999999999999 ≤ k * P.avg (fun n => X n x i))
    (high : ∀ x i, k * P.avg (combine (lifted baseInt) (U x i)) ≤ 3.684781)
    (square : ∀ x i a b, |k*B*P.cov (U x i a) (U x i b) - entry a b| ≤ 0.0000002)
    (prime : ∀ x i a, |k*B*P.cov (fun n => X n x i) (U x i a) - primeValue a| ≤ 0.0000001)
    (rr : ∀ j, Separated P (test U (residualWeights j)) (test U (residualWeights j)))
    (xc : ∀ j, Separated P X (test U (controlWeights j))) :
    ∃ n ∈ P.space, ∃ x y, linked x y ∧ (∃ i, 0 < X n x i) ∧ (∃ i, 0 < X n y i) := by
  have t : ∃ n ∈ P.space, ∃ x y, linked x y ∧ 0 < group X n x ∧ 0 < group X n y := by
    apply controlled_edge P (group X) (group (test U (lifted baseInt)))
      (fun j => group (test U (controlWeights j))) _
      (volume_bound P X _ low hk) (group_bound P _ _ high hk)
    · intro j
      dsimp only
      rw [score_difference]
      exact summed_diagonal P hk _ _ _ (fun x i => local_variance P hk
        (by linarith : 132.235 ≤ B) _ (square x i) j) (rr j)
    · intro j
      exact summed_diagonal P hk _ _ _ (fun x i => local_mix P hB _ _ (prime x i) j) (xc j)
    · intro n m x
      exact ⟨sum_nonneg fun i _ => (pos n m x i).1,sum_le_sum fun i _ => (pos n m x i).2⟩
  obtain ⟨n,m,x,y,e,a,b⟩ := t
  exact ⟨n,m,x,y,e,some_score X n x a,some_score X n y b⟩
end
end Explicit
