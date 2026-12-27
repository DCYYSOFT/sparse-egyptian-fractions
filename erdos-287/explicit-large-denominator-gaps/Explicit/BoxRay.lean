import Explicit.BaseValue
namespace Explicit.Lattice.Rays
open Finset
noncomputable section
def lineSum (B : ℤ) (f : ℤ → ℝ) (A : ℤ) :=
  ∑ k ∈ range (B+1).toNat, f (A+B-2*k)
def box (P : Op) := along (a+c)*(along (c-a)*(along (a+b)*(along (b-a)*P)))
def axial (P : Op) (f : ℤ → ℝ) : Prop :=
  ∀ A B C D : ℤ, value P (A,B,C,D) = if B = 0 ∧ C = 0 ∧ D = 0 then f A else 0
variable {P : Op} {f : ℤ → ℝ}

theorem coord_ab (A B C D : ℤ) (k : ℕ) :
    (A,B,C,D)-k • (a+b) = (A-k,B-k,C,D) := by simp [a,b]

theorem coord_ca (A B C D : ℤ) (k : ℕ) :
    (A,B,C,D)-k • (c-a) = (A+k,B,C-k,D) := by simp [a,c]

theorem coord_ac (A B C D : ℤ) (k : ℕ) :
    (A,B,C,D)-k • (a+c) = (A-k,B,C-k,D) := by simp [a,c]

theorem axial.b_sub (h : axial P f) (A B C D : ℤ) :
    value (along (b-a)*P) (A,B,C,D) = if 0 ≤ B ∧ C = 0 ∧ D = 0 then f (A+B) else 0 := by
  rw [value_unique (by decide) _ B (by
    intro k t
    simp [a,b,h _ _ _ _,show B-k ≠ 0 by omega])]
  by_cases t : 0 ≤ B
  · simp [t,a,b,h _ _ _ _,Int.toNat_of_nonneg t]
  · simp [t]

theorem axial.both_b (h : axial P f) (A B C D : ℤ) :
    value (along (a+b)*(along (b-a)*P)) (A,B,C,D) =
      if C = 0 ∧ D = 0 then lineSum B f A else 0 := by
  rw [value_sum (by decide) _ (B+1).toNat _ (by
    intro k t
    simp only [coord_ab,h.b_sub];simp [show ¬(k:ℤ) ≤ B by omega])]
  by_cases u : C = 0 ∧ D = 0
  · rw [ite_eq_left u,lineSum]
    refine sum_congr rfl fun k t => ?_
    rw [mem_range] at t
    simp only [coord_ab,h.b_sub];simp [u.1,u.2,show (k:ℤ) ≤ B by omega,
      show A-k+(B-k) = A+B-2*k by ring]
  · simp only [coord_ab,h.b_sub];simp [u]

theorem axial.c_sub (h : axial P f) (A B C D : ℤ) :
    value (along (c-a)*(along (a+b)*(along (b-a)*P))) (A,B,C,D) =
      if 0 ≤ C ∧ D = 0 then lineSum B f (A+C) else 0 := by
  rw [value_unique (by decide) _ C (by
    intro k t
    simp only [coord_ca,h.both_b];simp [show C-k ≠ 0 by omega])]
  by_cases t : 0 ≤ C
  · simp only [coord_ca,h.both_b];simp [t,Int.toNat_of_nonneg t]
  · simp [t]

theorem axial.eval_box (h : axial P f) (A B C D : ℤ) :
    value (box P) (A,B,C,D) = if D = 0 then lineSum C (lineSum B f) A else 0 := by
  rw [box,value_sum (by decide) _ (C+1).toNat _ (by
    intro k t
    simp only [coord_ac,h.c_sub];simp [show ¬(k:ℤ) ≤ C by omega])]
  by_cases u : D = 0
  · rw [ite_eq_left u,lineSum]
    refine sum_congr rfl fun k t => ?_
    rw [mem_range] at t
    simp only [coord_ac,h.c_sub];simp [u,show (k:ℤ) ≤ C by omega,
      show A-k+(C-k) = A+C-2*k by ring]
  · simp only [coord_ac,h.c_sub];simp [u]
end
end Explicit.Lattice.Rays
