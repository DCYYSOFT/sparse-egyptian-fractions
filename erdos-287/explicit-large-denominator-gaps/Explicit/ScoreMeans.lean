import Explicit.CombineGroup
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*} (P : Probability Ω) {k : ℕ}

theorem group_bound (X : Scores Ω k) (A : ℝ)
    (h : ∀ x i, k * P.avg (fun n => X n x i) ≤ A) (hk : 0 < (k:ℝ)) (x : Vertex) :
    P.means (group X) x ≤ A := by
  unfold Probability.means group
  rw [P.swap]
  have a := sum_le_sum (s := univ) fun i _ => h x i
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  exact le_of_mul_le_mul_left a hk

theorem volume_bound (X : Scores Ω k) (A : ℝ)
    (h : ∀ x i, A ≤ k * P.avg (fun n => X n x i)) (hk : 0 < (k:ℝ)) :
    A ≤ P.avg (fun n => volume (group X n)) := by
  have t (x : Vertex) : A ≤ P.avg (fun n => group X n x) := by
    unfold group
    rw [P.swap]
    have a := sum_le_sum (s := univ) fun i _ => h x i
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
    exact le_of_mul_le_mul_left a hk
  have a := sum_le_sum (s := univ) fun x _ => t x
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  unfold volume
  simp_rw [div_eq_inv_mul]
  rw [P.scale,P.swap]
  push_cast at a
  linarith

theorem some_score (X : Scores Ω k) (n : Ω) (x : Vertex) (h : 0 < group X n x) :
    ∃ i, 0 < X n x i := by
  by_contra! b
  exact h.not_ge (sum_nonpos fun i _ => b i)
end
end Explicit
