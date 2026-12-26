import LargeGaps.ConductorPart
import LargeGaps.Shell
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*} {w M r : ℕ} {S : Finset (Above w)}

theorem part_cover (f : S → Pick ι) (d : r ∣ M * jointMod (underlying S) f) :
    r ∣ M * blanket (partOf S r) := by
  apply ((part_dvd f).mp d).trans
  apply Nat.mul_dvd_mul_left
  rw [part_mod]
  let u := fun p : S => p.val
  have a : Function.Injective u := Subtype.val_injective
  have b : ((active f).filter (fun p => underlying S p ∣ r)).image u ⊆ partOf S r := by
    intro p hp
    obtain ⟨q,m,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨q.property,(mem_filter.mp m).2⟩
  have v := prod_dvd_prod_of_subset _ _ (fun p : Above w => p.val) b
  rw [prod_image a.injOn] at v
  exact v

theorem phase_ge [Fintype ι] : 1 ≤ phaseBase ι := by
  have h : (1:ℝ) ≤ Fintype.card (Pick ι) := by exact_mod_cast Fintype.card_pos
  unfold phaseBase
  linarith

theorem part_cost [Fintype ι] (x : PrimitiveChar) (hm : 0 < M)
    (f : S → Pick ι) (d : x.q ∣ M * jointMod (underlying S) f) :
    phaseBase ι ^ (partOf S x.q).card/(blanket (partOf S x.q):ℝ) ≤ M * charCost (phaseBase ι) x := by
  have v := blanket_pos (partOf S x.q)
  have y : (x.q:ℝ) ≤ M * (blanket (partOf S x.q):ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hm v) (part_cover f d)
  have b := phase_ge (ι := ι)
  have z := x.pos
  rw [charCost,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul (pow_le_pow_right₀ b (part_card S z)) y
    (by positivity) (pow_nonneg (zero_le_one.trans b) _))
  exact le_of_eq (by ring)
end
end LargeGaps
