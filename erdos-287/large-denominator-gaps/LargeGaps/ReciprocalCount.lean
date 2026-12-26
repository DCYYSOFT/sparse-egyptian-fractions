import LargeGaps.Divisors
import LargeGaps.Subpower
import Mathlib.Tactic.Linarith
namespace LargeGaps
open Finset

def equation (a b c d : ℕ) := (a+b)*(c*d) = (c+d)*(a*b)
instance (a b c d : ℕ) : Decidable (equation a b c d) := by unfold equation; infer_instance

theorem split_fraction {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : equation a b c d) :
    a*b < (a+b)*c ∧ a*b < (a+b)*d ∧
    ((a+b)*c-a*b)*((a+b)*d-a*b) = (a*b)^2 := by
  unfold equation at h
  have c1 : a*b < (a+b)*c := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    linarith [show 0 < c*(a*b) by positivity]
  have d1 : a*b < (a+b)*d := by
    apply Nat.lt_of_mul_lt_mul_right (a := c)
    linarith [show 0 < d*(a*b) by positivity]
  refine ⟨c1,d1,?_⟩
  have z := congrArg (fun x : ℕ => (x:ℤ)) h
  push_cast at z
  apply Nat.cast_injective (R := ℤ)
  push_cast [Nat.cast_sub c1.le,Nat.cast_sub d1.le]
  linear_combination ((a:ℤ)+b)*z

theorem reciprocal_fibre (S : Finset ℕ) (pos : ∀ y ∈ S, 0 < y)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((S ×ˢ S).filter fun z => equation a b z.1 z.2).card ≤ ((a*b)^2).divisors.card := by
  let f (x : ℕ) := (a+b)*x-a*b
  let T := (S ×ˢ S).filter fun z => equation a b z.1 z.2
  have h (z) (hz : z ∈ T) : a*b < (a+b)*z.1 ∧ a*b < (a+b)*z.2 ∧
      f z.1 * f z.2 = (a*b)^2 := by
    obtain ⟨m,e⟩ := mem_filter.mp hz
    exact split_fraction ha hb (pos _ (mem_product.mp m).1) (pos _ (mem_product.mp m).2) e
  apply card_le_card_of_injOn (fun z => f z.1)
  · intro z hz
    exact Nat.mem_divisors.mpr ⟨⟨f z.2,(h z hz).2.2.symm⟩,by positivity⟩
  · intro z hz w hw eq
    obtain ⟨x,y,e⟩ := h z hz
    obtain ⟨u,v,g⟩ := h w hw
    have p : 0 < f z.1 := Nat.sub_pos_of_lt x
    change f z.1 = f w.1 at eq
    have q : f z.2 = f w.2 := Nat.eq_of_mul_eq_mul_left p (e.trans (by rw [eq]; exact g.symm))
    unfold f at eq q
    apply Prod.ext
    · exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < a+b)
        (show (a+b)*z.1 = (a+b)*w.1 by omega)
    · exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < a+b)
        (show (a+b)*z.2 = (a+b)*w.2 by omega)
end LargeGaps
