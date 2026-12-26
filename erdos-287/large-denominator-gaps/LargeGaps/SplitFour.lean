import LargeGaps.DyadicSplit
namespace LargeGaps
open Finset

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def levels (N : ℕ) : Finset Quad :=
  let s := range (Nat.log 2 N + 1)
  s ×ˢ s ×ˢ s ×ˢ s

theorem levels_card (N : ℕ) : (levels N).card = (Nat.log 2 N + 1)^4 := by
  simp [levels,card_product]
  ring

def classify (i : Quad) : Quad :=
  (Nat.log 2 i.1,Nat.log 2 i.2.1,Nat.log 2 i.2.2.1,Nat.log 2 i.2.2.2)

def bins (M L X Y : Finset ℕ) (j : Quad) :=
  piece M j.1 ×ˢ piece L j.2.1 ×ˢ piece X j.2.2.1 ×ˢ piece Y j.2.2.2

theorem split_four {α : Type*} [AddCommMonoid α] {M L X Y : Finset ℕ} {N : ℕ}
    (m : bounded M N) (l : bounded L N) (x : bounded X N) (y : bounded Y N) (f : Quad → α) :
    (∑ i ∈ M ×ˢ L ×ˢ X ×ˢ Y, f i) = ∑ j ∈ levels N, ∑ i ∈ bins M L X Y j, f i := by
  have toLevel {S : Finset ℕ} (b : bounded S N) {i : ℕ} (hi : i ∈ S) :
      Nat.log 2 i ∈ range (Nat.log 2 N + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b _ hi).2))
  have eq (j : Quad) : bins M L X Y j =
      (M ×ˢ L ×ˢ X ×ˢ Y).filter fun i => classify i = j := by
    ext i
    simp only [bins,piece,mem_product,mem_filter,classify,Prod.ext_iff]
    tauto
  simp_rw [eq]
  symm
  apply sum_fiberwise_of_maps_to
  intro i hi
  simp only [mem_product] at hi
  simp only [levels,mem_product,classify]
  exact ⟨toLevel m hi.1,toLevel l hi.2.1,toLevel x hi.2.2.1,toLevel y hi.2.2.2⟩
end LargeGaps
