import Explicit.ForbiddenWave
import Explicit.Omission
namespace Explicit.Design
open LargeGaps Finset
noncomputable section
variable {k H p : ℕ} (D : Design k H p)

theorem split_forbidden (f : ℕ → ℂ) :
    ∏ q ∈ D.forbidden.primeFactors, f q =
    (∏ q ∈ below (H^2), f q.val) * ∏ q ∈ D.omitted, f q.val := by
  let A := (below (H^2)).image Subtype.val
  let B := D.omitted.image Subtype.val
  have c : ∀ n ∈ A, n.Prime ∧ n ≤ H^2 := by
    intro n u
    obtain ⟨q,h,rfl⟩ := mem_image.mp u
    exact ⟨q.property,Nat.le_of_lt_succ (mem_range.mp (mem_subtype.mp h))⟩
  have d : ∀ n ∈ B, n.Prime ∧ H^2 < n ∧ n ∣ D.forbidden := by
    intro n u
    obtain ⟨q,h,rfl⟩ := mem_image.mp u
    exact ⟨q.property.1,q.property.2,(mem_filter.mp h).2⟩
  have m : Disjoint A B := disjoint_left.mpr fun n a b => (d n b).2.1.not_ge (c n a).2
  have e : D.forbidden.primeFactors = A ∪ B := by
    ext n
    rw [mem_union,Nat.mem_primeFactors]
    constructor
    · rintro ⟨r,h,_⟩
      rcases le_or_gt n (H^2) with l|l
      · exact Or.inl (mem_image.mpr ⟨⟨n,r⟩,mem_subtype.mpr (mem_range.mpr (Nat.lt_succ_of_le l)),rfl⟩)
      · let q : Above (H^2) := ⟨n,r,l⟩
        exact Or.inr (mem_image.mpr ⟨q,mem_filter.mpr
          ⟨cutoff_covers _ _ q (Nat.le_of_dvd D.forbidden_pos h),h⟩,rfl⟩)
    · rintro (h|h)
      · exact ⟨(c n h).1,D.small_primes _ (c n h).1 (c n h).2,D.forbidden_pos.ne'⟩
      · exact ⟨(d n h).1,(d n h).2.2,D.forbidden_pos.ne'⟩
  rw [e,prod_union m]
  exact congrArg₂ (· * ·) (prod_image Subtype.val_injective.injOn) (prod_image Subtype.val_injective.injOn)
end
end Explicit.Design
