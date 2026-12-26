import LargeGaps.Pad
namespace LargeGaps
open Finset Filter Function
noncomputable section
variable {ι α : Type*} [DecidableEq ι] [Fintype α] {w : ℕ}

theorem used_side {v : α → ℕ} (hp : ∀ p, (v p).Prime) (hv : Injective v)
    (f : α → Pick ι) (p : α) (h : f p ≠ none) :
    ∃ b i, v p ≤ side v f b i := by
  obtain ⟨⟨i,j⟩,e⟩ := Option.ne_none_iff_exists'.mp h
  have hm : ∃ b, mark b (f p) = some i := by
    rw [e]
    by_cases u : j = 1
    · exact ⟨true,by simp [mark,u]⟩
    · exact ⟨false,by simp [mark,u]⟩
  obtain ⟨b,a⟩ := hm
  exact ⟨b,i,Nat.le_of_dvd (allocated_pos hp _ _) (dvd_prod_of_mem id
    ((alloc_mem hv (fun q => mark b (f q)) i p).mpr a))⟩

def Covers (S : Finset (Above w)) (B : ℕ) := ∀ p : Above w, p.val ≤ B → p ∈ S

def BoundedPair (H : (ι → ℕ) → (ι → ℕ) → ℂ) (B : ℕ) :=
  ∀ r s, H r s ≠ 0 → ∀ i, r i ≤ B ∧ s i ≤ B

theorem stable_mean [Fintype ι] {B : ℕ} {S T : Finset (Above w)} (h : S ⊆ T) (hs : Covers S B)
    (prime : Bool) {H : (ι → ℕ) → (ι → ℕ) → ℂ} (hb : BoundedPair H B) :
    finiteMean prime S H = finiteMean prime T H := by
  classical
  let j : S → T := fun p => ⟨p.val,h p.property⟩
  have hj : Injective j := fun _ _ a => Subtype.ext (congrArg (fun p : T => p.val) a)
  apply Fintype.sum_of_injective (pad j) (pad_inj hj)
  · intro f hf
    by_contra hn
    have b := hb _ _ (right_ne_zero_of_mul hn)
    apply hf
    apply pad_range hj
    intro p m
    by_contra u
    obtain ⟨d,i,le⟩ := used_side (underlying_prime T) (underlying_inj T) f p u
    have l : underlying T p ≤ B := le.trans (by cases d; exact (b i).1; exact (b i).2)
    exact m ⟨⟨p.val,hs p.val l⟩,rfl⟩
  · intro f
    rw [← pad_joint hj,← pad_side hj (underlying_inj T),← pad_side hj (underlying_inj T)]
    rfl
end
end LargeGaps
