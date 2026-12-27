import Explicit.EdgeProduct
namespace Explicit.Geometry
open Finset
abbrev Label (k : ℕ) := Vertex × Fin k
variable {k : ℕ}
def forward (a b : Label k) := linked a.1 b.1 ∧ a.1.val < b.1.val
instance (a b : Label k) : Decidable (forward a b) := by unfold forward linked; infer_instance
abbrev Edge (k : ℕ) := {t : Label k × Label k // forward t.1 t.2}
def left (e : Edge k) := e.val.1
def right (e : Edge k) := e.val.2
def incident (a : Label k) := univ.filter fun e : Edge k => left e = a ∨ right e = a
def other (a : Label k) (e : Edge k) := if left e = a then right e else left e
def nbr (x : Vertex) := univ.filter fun y : Vertex =>
  (y-x).val ∈ ([7,8,10,12,14,16,18,19] : List ℕ)

theorem nbr_card : ∀ x, (nbr x).card = 8 := by decide +kernel

theorem order_edge (e : Edge k) : (left e).1.val < (right e).1.val := e.property.2
theorem side (a : Label k) {e : Edge k} (m : e ∈ incident a) :
    (left e = a ∧ right e = other a e) ∨ (right e = a ∧ left e = other a e) := by
  unfold other
  split
  · exact Or.inl ⟨by assumption,rfl⟩
  · exact Or.inr ⟨(mem_filter.mp m).2.resolve_left (by assumption),rfl⟩

theorem other_inj (a : Label k) : Set.InjOn (other a) (incident a) := by
  intro e m f n h
  have t := order_edge e
  have u := order_edge f
  have ne : ¬(left e = right f ∧ right e = left f) := by
    rintro ⟨p,q⟩
    rw [p,q] at t
    exact t.not_ge u.le
  rcases side a m with ⟨p,q⟩|⟨p,q⟩ <;> rcases side a n with ⟨r,s⟩|⟨r,s⟩
  · exact Subtype.ext (Prod.ext (p.trans r.symm) (q.trans (h.trans s.symm)))
  · exact (ne ⟨p.trans r.symm,q.trans (h.trans s.symm)⟩).elim
  · exact (ne ⟨q.trans (h.trans s.symm),p.trans r.symm⟩).elim
  · exact Subtype.ext (Prod.ext (q.trans (h.trans s.symm)) (p.trans r.symm))

theorem degree (a : Label k) : (incident a).card ≤ 8*k := by
  have sub : (incident a).image (other a) ⊆ (nbr a.1) ×ˢ (univ : Finset (Fin k)) := by
    intro b m
    obtain ⟨e,t,rfl⟩ := mem_image.mp m
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
    change linked a.1 (other a e).1
    have p : linked (left e).1 (right e).1 := e.property.1
    rcases side a t with ⟨r,s⟩|⟨r,s⟩
    · rwa [← s,← r]
    · rw [← s,← r]
      exact (orientations _ _ p).2
  simpa only [card_image_of_injOn (other_inj a),card_product,nbr_card,card_univ,Fintype.card_fin]
    using card_le_card sub
end Explicit.Geometry
