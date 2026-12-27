import Explicit.Graph
namespace Explicit
open Finset
variable {S : Finset Vertex}

theorem near {x y : Vertex} (a : independent S) (n : 7 ≤ S.card) (hx : x ∈ S) (hy : y ∈ S) :
    (y-x).val ≤ 6 ∨ (x-y).val ≤ 6 := by
  have t : ∀ d : Vertex, ¬linked 0 d → ¬far d → ¬far (-d) →
      d.val ≤ 6 ∨ (-d).val ≤ 6 := by decide +kernel
  have t' := t (y-x) (by simpa [linked] using a x hx y hy)
    (fun u => (far_bound a hx hy u).not_gt n)
  rw [neg_sub] at t'
  exact t' (fun u => (far_bound a hy hx u).not_gt n)

def startSet : Finset Vertex := univ.filter fun i => i.val ≤ 6

theorem start_size : startSet.card = 7 := by unfold startSet; decide +kernel

theorem block_of_seven (a : independent S) (n : 7 ≤ S.card) :
    ∃ z : Vertex, S.image (fun y => y-z) = startSet := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  let T := S.filter (fun y => (x-y).val ≤ 6)
  have xt : x ∈ T := mem_filter.mpr ⟨hx,by simp⟩
  obtain ⟨z,hz,maxi⟩ := T.exists_max_image (fun y => (x-y).val) ⟨x,xt⟩
  obtain ⟨zs,small⟩ := mem_filter.mp hz
  have lemma1 : ∀ i j : Vertex, i.val ≤ 6 → j.val ≤ 6 →
      ((i+j).val ≤ 6 ∨ (-(i+j)).val ≤ 6) → (i+j).val ≤ 6 := by decide +kernel
  have lemma2 : ∀ i j : Vertex, i.val ≤ 6 → j.val ≤ i.val → (i-j).val ≤ 6 := by decide +kernel
  refine ⟨z,eq_of_subset_of_card_le ?_ ?_⟩
  · intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases near a n hx hy with h|h
    · have e := lemma1 (y-x) (x-z) h small
      rw [sub_add_sub_cancel,neg_sub] at e
      exact e (near a n zs hy)
    · have e := lemma2 (x-z) (x-y) small (maxi y (mem_filter.mpr ⟨hy,h⟩))
      rwa [sub_sub_sub_cancel_left] at e
  · rw [start_size,card_image_of_injective _ sub_left_injective]
    exact n

theorem graph_bound (a : independent S) : S.card ≤ 7 := by
  by_contra! n
  obtain ⟨z,hz⟩ := block_of_seven a n.le
  have e := congrArg Finset.card hz
  rw [card_image_of_injective _ sub_left_injective,start_size] at e
  omega
end Explicit
