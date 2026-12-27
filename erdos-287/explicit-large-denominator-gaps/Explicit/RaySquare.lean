import Explicit.RayEval
namespace Explicit.Lattice.Rays
open Finset
noncomputable section
variable {x v : Point} {P : Op}

theorem value_square (p : 0 < grade v) (x : Point) (j : ℤ)
    (h : ∀ k : ℕ, (k:ℤ) ≠ j → value P (x-k • v) = 0) :
    value (along v^2*P) x = ((j+1).toNat:ℝ)*value P (x-j.toNat • v) := by
  have u (k : ℕ) : value (along v*P) (x-k • v) =
      if (k:ℤ) ≤ j then value P (x-j.toNat • v) else 0 := by
    rw [value_unique p _ (j-k) (by
      intro l t
      rw [sub_sub,← add_smul]
      exact h _ (by omega))]
    split
    · rw [ite_eq_left (by omega : (k:ℤ) ≤ j),sub_sub,← add_smul,
        show k+(j-k).toNat = j.toNat by omega]
    · rw [ite_eq_right (by omega : ¬ (k:ℤ) ≤ j)]
  rw [pow_two,mul_assoc,value_sum p _ (j+1).toNat x (by
    intro k e;rw [u,ite_eq_right (by omega : ¬ (k:ℤ) ≤ j)])]
  have t (k : ℕ) (e : k ∈ range (j+1).toNat) :
      value (along v*P) (x-k • v) = value P (x-j.toNat • v) := by
    rw [mem_range] at e
    rw [u,ite_eq_left (by omega : (k:ℤ) ≤ j)]
  rw [sum_congr rfl t,sum_const,card_range,nsmul_eq_mul]

theorem axis_a (A B C D : ℤ) :
    value (along a^2) (A,B,C,D) =
      if B = 0 ∧ C = 0 ∧ D = 0 then ((A+1).toNat:ℝ) else 0 := by
  rw [← mul_one (along a^2),value_square (by decide) _ A (by
    intro k t
    rw [value_one,ite_eq_right]
    simp [a,Prod.mk_eq_zero]
    omega)]
  rw [value_one]
  by_cases l : 0 ≤ A
  · simp [a,Prod.mk_eq_zero,Int.toNat_of_nonneg l]
  · rw [show (A+1).toNat = 0 by omega]
    simp
end
end Explicit.Lattice.Rays
