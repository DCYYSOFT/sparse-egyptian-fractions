import Explicit.Thresholds
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*} (P : Probability Ω) {k : ℕ}
abbrev Scores (Ω : Type*) (k : ℕ) := Ω → Vertex → Fin k → ℝ
def group (X : Scores Ω k) (n : Ω) (x : Vertex) := ∑ i, X n x i

theorem cov_groups (X Y : Scores Ω k) (x y : Vertex) :
    pairCov P (group X) (group Y) x y =
      ∑ i, ∑ j, P.cov (fun n => X n x i) (fun n => Y n y j) := by
  simp only [pairCov,group,Probability.cov,sum_mul_sum,P.swap,sum_sub_distrib]

theorem group_diagonal (X Y : Scores Ω k) (D e : ℝ)
    (same : ∀ x i, P.cov (fun n => X n x i) (fun n => Y n x i) ≤ D + e)
    (cross : ∀ x i y j, (x,i) ≠ (y,j) →
      |P.cov (fun n => X n x i) (fun n => Y n y j)| ≤ e) :
    Diagonal (pairCov P (group X) (group Y)) (k*D) (k^2*e) := by
  constructor
  · intro x
    rw [cov_groups]
    have a (i j : Fin k) : P.cov (fun n => X n x i) (fun n => Y n x j) ≤
        (if j = i then D else 0) + e := by
      by_cases m : j = i
      · subst j; rw [ite_eq_left rfl]; exact same x i
      rw [ite_eq_right m,zero_add]
      exact (le_abs_self _).trans (cross x i x j (fun t => m (congrArg Prod.snd t.symm)))
    have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => a i j
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at t
    linarith
  · intro x y m
    rw [cov_groups]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have a (i : Fin k) (_ : i ∈ univ) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun j _ =>
        cross x i y j (fun t => m (congrArg Prod.fst t)))
    simpa [sq,mul_assoc] using sum_le_sum a
end
end Explicit
