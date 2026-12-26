import LargeGaps.FiniteMean
namespace LargeGaps
open Finset Function
noncomputable section
variable {α β ι : Type*} {j : α → β}

def pad (j : α → β) (f : α → Pick ι) := extend j f (fun _ => none)

theorem pad_on (hj : Injective j) (f : α → Pick ι) (p : α) :
    pad j f (j p) = f p := hj.extend_apply _ _ _

theorem pad_off (f : α → Pick ι) (p : β) (h : p ∉ Set.range j) :
    pad j f p = none := extend_apply' _ _ _ h

theorem pad_inj (hj : Injective j) : Injective (pad (ι := ι) j) := by
  intro f g h
  funext p
  rw [← pad_on hj f p,h,pad_on hj]

theorem pad_range (hj : Injective j) (f : β → Pick ι)
    (h : ∀ p, p ∉ Set.range j → f p = none) : f ∈ Set.range (pad j) := by
  refine ⟨f ∘ j,?_⟩
  funext p
  by_cases m : p ∈ Set.range j
  · obtain ⟨q,rfl⟩ := m
    exact pad_on hj _ q
  · rw [pad_off _ _ m,h p m]

variable [Fintype α] [Fintype β]

theorem pad_joint (hj : Injective j) (v : β → ℕ) (f : α → Pick ι) :
    jointMod (v ∘ j) f = jointMod v (pad j f) := by
  simp only [jointMod,active,prod_filter]
  apply Fintype.prod_of_injective j hj
  · intro p h
    simp [pad_off f p h]
  · intro p
    rw [pad_on hj]
    rfl

theorem pad_side [DecidableEq ι] (hj : Injective j) {v : β → ℕ} (hv : Injective v)
    (f : α → Pick ι) (b : Bool) :
    side (v ∘ j) f b = side v (pad j f) b := by
  funext i
  unfold side allocated pool
  rw [prod_image (hv.comp hj).injOn,prod_image hv.injOn,prod_filter,prod_filter]
  apply Fintype.prod_of_injective j hj
  · intro p h
    simp [pad_off f p h,mark]
  · intro p
    simp only [pad_on hj,Function.comp_apply]
end
end LargeGaps
