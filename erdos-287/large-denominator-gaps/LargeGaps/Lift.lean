import LargeGaps.Collision
import LargeGaps.Energy
namespace LargeGaps
open Finset
variable {m q : ℕ}

def swapEnd (z : Four) : Four := ((z.1.1,z.2.2),(z.2.1,z.1.2))
theorem swap_inj : Function.Injective swapEnd := by
  have h : Function.LeftInverse swapEnd swapEnd := fun _ => rfl
  exact h.injective

theorem pairs_card {α : Type*} (s : Finset α) (a : α → ZMod q) :
    pairs s a = ((((s ×ˢ s).filter fun z => a z.1 = a z.2).card):ℝ) := by
  unfold pairs
  rw [← sum_product',sum_boole]

def products (L X : Finset ℕ) (m : ℕ) :=
  (((L ×ˢ X) ×ˢ (L ×ˢ X)).filter fun z => z.1.1*z.1.2 ≡ z.2.1*z.2.2 [MOD m]).card

theorem product_lift (hm : m ∣ q) (L X : Finset ℕ) (S : Finset (ℕ × ℕ))
    (sub : S ⊆ L ×ˢ X) (a : ℕ × ℕ → ZMod q) (c : ZMod q) (hc : IsUnit c)
    (law : ∀ z ∈ S, a z * z.2 = c * z.1) : pairs S a ≤ products L X m := by
  rw [pairs_card,Nat.cast_le]
  apply card_le_card_of_injOn swapEnd _ (swap_inj.injOn)
  intro z hz
  obtain ⟨h,e⟩ := mem_filter.mp hz
  obtain ⟨u,v⟩ := mem_product.mp h
  obtain ⟨aa,bb⟩ := mem_product.mp (sub u)
  obtain ⟨cc,dd⟩ := mem_product.mp (sub v)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨aa,dd⟩,mem_product.mpr ⟨cc,bb⟩⟩,?_⟩
  apply Nat.ModEq.of_dvd hm
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  change ((↑(z.1.1*z.2.2) : ZMod q)) = ↑(z.2.1*z.1.2)
  rw [Nat.cast_mul,Nat.cast_mul,← hc.mul_right_inj,← mul_assoc,← mul_assoc,
    ← law _ u,← law _ v,e,mul_right_comm]

theorem clear_reciprocal {a b c d x y z w : ZMod q}
    (u : x*a = 1) (v : y*b = 1) (r : z*c = 1) (s : w*d = 1)
    (e : x+w = z+y) :
    (a+d)*(c*b) = (c+b)*(a*d) := by
  have p : (x+w)*(a*d) = a+d := by
    linear_combination d*u + a*s
  have t : (z+y)*(c*b) = c+b := by
    linear_combination b*r + c*v
  rw [← p,← t,e,mul_right_comm]

theorem inverse_lift (hm : m ∣ q) (Y U : Finset ℕ) (sub : U ⊆ Y)
    (b : ℕ → ZMod q) (law : ∀ j ∈ U, b j * j = 1) :
    pairs (U ×ˢ U) (fun z => b z.1 - b z.2) ≤ energy Y m := by
  rw [pairs_card,Nat.cast_le]
  apply card_le_card_of_injOn swapEnd _ swap_inj.injOn
  intro z hz
  obtain ⟨h,e⟩ := mem_filter.mp hz
  obtain ⟨u,v⟩ := mem_product.mp h
  obtain ⟨a1,a2⟩ := mem_product.mp u
  obtain ⟨c1,c2⟩ := mem_product.mp v
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨sub a1,sub c2⟩,
    mem_product.mpr ⟨sub c1,sub a2⟩⟩,?_⟩
  apply Nat.ModEq.of_dvd hm
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [lhs,rhs,swapEnd,Nat.cast_mul,Nat.cast_add]
  apply clear_reciprocal (law _ a1) (law _ a2) (law _ c1) (law _ c2)
  exact sub_eq_sub_iff_add_eq_add.mp e
end LargeGaps
