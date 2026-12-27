import Explicit.AllPoints
import Explicit.Admissible
namespace Explicit.Geometry
open Finset
def links := (univ : Finset (Vertex × Vertex)).filter fun b =>
  b.1.val < b.2.val ∧ (b.2-b.1).val ∈ ([7,8,10,12,14,16,18,19] : List ℕ)
set_option maxHeartbeats 2000000 in
theorem links_card : links.card = 104 := by decide +kernel

variable {k K : ℕ}
def unpack (e : Edge k) := (((left e).1,(right e).1),((left e).2,(right e).2))

theorem edge_card (k : ℕ) : Fintype.card (Edge k) ≤ 104*k^2 := by
  have h : Function.Injective (unpack (k := k)) := by
    intro e f v
    simp only [unpack,Prod.mk.injEq] at v
    exact Subtype.ext (Prod.ext (Prod.ext v.1.1 v.2.1) (Prod.ext v.1.2 v.2.2))
  have g : (univ : Finset (Edge k)).image unpack ⊆ links ×ˢ (univ : Finset (Fin k × Fin k)) := by
    intro b m
    obtain ⟨e,_,rfl⟩ := mem_image.mp m
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,e.property.2,e.property.1⟩,mem_univ _⟩
  simpa only [card_image_of_injective _ h,card_product,links_card,card_univ,Fintype.card_prod,
    Fintype.card_fin,sq] using card_le_card g

namespace Placement
variable (S : Placement k K)
theorem total_bound : globalProduct S.D ≤ (2*K)^(104*k^2) := by
  have h := S.pos
  have a : globalProduct S.D ≤ (2*K)^Fintype.card (Edge k) := by
    rw [← card_univ,← prod_const]
    exact prod_le_prod fun i _ => S.D_bound i
  exact a.trans (Nat.pow_le_pow_right (by omega) (edge_card k))

theorem slope_bound (a : Label k) : S.slope a ≤ 2*K*globalProduct S.D := by
  have t := Nat.le_mul_of_pos_right (S.slope a) (S.local_pos a)
  rw [S.slope_spec] at t
  exact t.trans (Nat.mul_le_mul_right _ (S.bounds a).2)

theorem intercept_bound {r : ℕ} (h : r < globalProduct S.D) (a : Label k) :
    S.value r a ≤ 2*K*globalProduct S.D + 1 :=
  (Nat.div_le_self _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul (S.bounds a).2 h.le) 1)
end Placement
end Explicit.Geometry
