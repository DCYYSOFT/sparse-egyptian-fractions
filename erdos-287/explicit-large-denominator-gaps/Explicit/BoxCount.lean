import Explicit.RayWeights
namespace Explicit.Lattice.Rays
open Finset
noncomputable section

def correction (A B C : ℤ) :=
  ∑ k ∈ range C.toNat, ((k:ℝ)+1)*lineSum (C-1-k) (lineSum (B-1-k) spike) A
def innerBox := -(box (ray a*along a^2)) + ray (b+c)*(along (b+c)^2*box 1)

theorem coord_bc (A B C D : ℤ) (k : ℕ) :
    (A,B,C,D)-(b+c)-k • (b+c) = (A,B-1-k,C-1-k,D) := by simp [b,c]

theorem inner_value (A B C D : ℤ) :
    value innerBox (A,B,C,D) = if D = 0 then
      -lineSum C (lineSum B positive) A + correction A B C else 0 := by
  rw [innerBox,value_add,value_neg,axial_positive.eval_box,value_ray,
    value_double (by decide) _ C.toNat _ (by
      intro k t
      rw [coord_bc,axial_one.eval_box,lineSum,show (C-1-k+1).toNat = 0 by omega]
      simp)]
  simp only [coord_bc,axial_one.eval_box]
  split <;> simp [*,correction]

theorem inner_eq :
    middle a b c*along (b-a)*along (c-a)*along (a+d) = along (a+d)*innerBox := by
  unfold innerBox middle box
  simp only [mul_one,neg_mul,add_mul,mul_add,mul_neg]
  congr 1
  · congr 1;ac_rfl
  · ac_rfl

theorem coord_ad (A B C D : ℤ) (k : ℕ) :
    (A,B,C,D)-k • (a+d) = (A-k,B,C,D-k) := by simp [a,d]

theorem exact_count (A B C D : ℤ) (h : 0 ≤ D) (u : A ≤ D) (v : B+C ≤ A+D) :
    value stationary (A,B,C,D) =
      -lineSum C (lineSum B positive) (A-D) + correction (A-D) B C +
      ((A+1).toNat:ℝ)*(B+1).toNat*(C+1).toNat := by
  have p : margin (A,B,C,D) ≤ 0 := sub_nonpos.mpr u
  have q : imbalance (A,B,C,D) ≤ 0 := by change B+C-A-D ≤ 0;omega
  rw [sorted_value p q,base_value A B C D h,inner_eq,
    value_unique (by decide) _ D (by
      intro k t
      rw [coord_ad,inner_value,ite_eq_right (by omega : D-k ≠ 0)]),
    ite_eq_left h,coord_ad,inner_value,Int.toNat_of_nonneg h,sub_self,ite_eq_left rfl]
end
end Explicit.Lattice.Rays
