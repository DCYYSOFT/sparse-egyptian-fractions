import LargeGaps.PhaseGroup
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*} {w r M : ℕ} {S : Finset (Above w)}

def partOf (S : Finset (Above w)) (r : ℕ) := S.filter (fun p => p.val ∣ r)
theorem part_sub (S : Finset (Above w)) (r : ℕ) : partOf S r ⊆ S := filter_subset _ _

theorem part_card (S : Finset (Above w)) (hr : 0 < r) :
    (partOf S r).card ≤ r.primeFactors.card := by
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨p.property.1,(mem_filter.mp hp).2,hr.ne'⟩

theorem forced_active (f : S → Pick ι) (hm : ∀ p : S, M.Coprime (underlying S p))
    (d : r ∣ M * jointMod (underlying S) f) (p : partOf S r) :
    projectPick (part_sub S r) f p ≠ none := by
  let q : S := ⟨p.val,part_sub S r p.property⟩
  have dp : underlying S q ∣ r := (mem_filter.mp p.property).2
  have b := (hm q).symm.dvd_of_dvd_mul_left (dp.trans d)
  have l := Nat.mem_primeFactors.mpr ⟨underlying_prime S q,b,(joint_pos (underlying_prime S) f).ne'⟩
  rw [joint_factors (underlying_prime S) (underlying_inj S)] at l
  obtain ⟨j,hj,e⟩ := mem_image.mp l
  have : j = q := underlying_inj S e
  subst j
  exact (mem_filter.mp hj).2

def onPart (r : ℕ) (f : S → Pick ι) (p : S) : Pick ι :=
  if underlying S p ∣ r then f p else none

theorem part_mod (r : ℕ) (f : S → Pick ι) :
    jointMod (underlying S) (onPart r f) =
    ∏ p ∈ (active f).filter (fun p => underlying S p ∣ r), underlying S p := by
  unfold jointMod
  congr 1
  ext p
  by_cases h : underlying S p ∣ r <;> simp [active,onPart,h]

theorem part_dvd (f : S → Pick ι) :
    r ∣ M * jointMod (underlying S) f ↔ r ∣ M * jointMod (underlying S) (onPart r f) := by
  rw [part_mod]
  constructor
  · intro h
    have e := prod_filter_mul_prod_filter_not (active f) (fun p => underlying S p ∣ r) (underlying S)
    rw [jointMod,← e,← mul_assoc] at h
    exact (Nat.coprime_prod_right_iff.mpr (fun p hp =>
      ((underlying_prime S p).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2).symm)).dvd_of_dvd_mul_right h
  · exact fun h => h.trans (Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)))

theorem part_same (f j : S → Pick ι)
    (e : projectPick (part_sub S r) j = projectPick (part_sub S r) f) :
    onPart r j = onPart r f := by
  funext p
  unfold onPart
  split_ifs with m
  · exact congrFun e ⟨p.val,mem_filter.mpr ⟨p.property,m⟩⟩
  · rfl
end
end LargeGaps
