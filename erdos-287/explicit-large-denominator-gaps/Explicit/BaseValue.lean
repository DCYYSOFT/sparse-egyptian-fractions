import Explicit.RaySquare
namespace Explicit.Lattice.Rays
open Finset
noncomputable section

theorem axis_ab (A B C D : ℤ) :
    value (along a^2*along b^2) (A,B,C,D) =
      if C = 0 ∧ D = 0 then ((A+1).toNat:ℝ)*(B+1).toNat else 0 := by
  rw [mul_comm,value_square (by decide) _ B (by
    intro k t
    simp [b,axis_a,show B-k ≠ 0 by omega])]
  by_cases h : 0 ≤ B
  · simp [b,axis_a,Int.toNat_of_nonneg h,mul_comm,mul_ite]
  · rw [show (B+1).toNat = 0 by omega];simp

theorem axis_abc (A B C D : ℤ) :
    value (along a^2*along b^2*along c^2) (A,B,C,D) =
      if D = 0 then ((A+1).toNat:ℝ)*(B+1).toNat*(C+1).toNat else 0 := by
  rw [mul_comm,value_square (by decide) _ C (by
    intro k t
    simp [c,axis_ab,show C-k ≠ 0 by omega])]
  by_cases h : 0 ≤ C
  · simp [c,axis_ab,Int.toNat_of_nonneg h,mul_ite,mul_comm,mul_assoc]
  · rw [show (C+1).toNat = 0 by omega];simp

theorem base_value (A B C D : ℤ) (h : 0 ≤ D) :
    value (along a^2*along b^2*along c^2*along d) (A,B,C,D) =
      ((A+1).toNat:ℝ)*(B+1).toNat*(C+1).toNat := by
  rw [mul_comm,value_unique (by decide) _ D (by
    intro k t
    simp [d,axis_abc,show D-k ≠ 0 by omega])]
  simp [h,d,axis_abc,Int.toNat_of_nonneg h]
end
end Explicit.Lattice.Rays
