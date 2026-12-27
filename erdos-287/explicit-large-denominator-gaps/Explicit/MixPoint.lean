import Explicit.MixLines
namespace Explicit.Design
open Geometry Mark Finset Real
noncomputable section
variable {k H p N : ℕ} (D : Design k H p) (a b : Label k)
def singleAt (N : ℕ) (n : ℕ) (x : MixIndex) :=
  D.rampAt N (mixLine x.1) a n * D.rampAt N (mixLine x.2) a n

theorem long_at_eq (N n : ℕ) :
    D.longAt N a n ^ 2 = ∑ x : MixIndex, massMix x * D.singleAt a N n x := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,massMix,share,Bool.false_eq_true,↓reduceIte,
    singleAt,D.short_ramp N n a _ (mix_unit _),longAt]
  rw [show (mixLine true).edge = 271437000/10^9 by rfl,
    show (mixLine false).edge = 225014750/10^9 by rfl]
  ring

theorem long_at_le (N n : ℕ) :
    D.longAt N a n ^ 2 ≤ ∑ x : Bool, D.rampAt N (mixLine x) a n ^ 2 := by
  rw [Fintype.sum_bool,D.short_ramp N n a _ (mix_unit true),D.short_ramp N n a _ (mix_unit false),
    show (mixLine true).edge = 271437000/10^9 by rfl,
    show (mixLine false).edge = 225014750/10^9 by rfl,longAt]
  nlinarith [sq_nonneg (D.shortAt N a (271437000/10^9) n - D.shortAt N a (225014750/10^9) n)]

variable {a b} (h : a ≠ b)
theorem mix_four (N n : ℕ) (x y : MixIndex) :
    D.fourAt (D.twoOrder h) (mixLines x.1 y.1) (mixLines x.2 y.2) N n =
      D.singleAt a N n x * D.singleAt b N n y := by
  simp only [fourAt,Fin.prod_univ_two,(D.right_two h).1,(D.right_two h).2,singleAt,mixLines,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem mix_long_eq (N n : ℕ) :
    D.longSquare N a b n = ∑ x : MixIndex, massMix x * ∑ y : MixIndex, massMix y *
      D.fourAt (D.twoOrder h) (mixLines x.1 y.1) (mixLines x.2 y.2) N n := by
  rw [longSquare,D.long_at_eq,D.long_at_eq,sum_mul_sum]
  simp only [D.mix_four h,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem mix_long_le (N n : ℕ) :
    D.longSquare N a b n ≤ ∑ x : Bool, ∑ y : Bool,
      D.fourAt (D.twoOrder h) (mixLines x y) (mixLines x y) N n := by
  apply (mul_le_mul (D.long_at_le a N n) (D.long_at_le b N n) (sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans
  rw [sum_mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [D.mix_four h N n (x,x) (y,y)]
  simp only [singleAt,sq]
end
end Explicit.Design
