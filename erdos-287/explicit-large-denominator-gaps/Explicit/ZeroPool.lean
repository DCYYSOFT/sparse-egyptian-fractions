import Explicit.PrunedLimit
import Explicit.FiniteRatio
namespace Explicit.Design
open LargeGaps Finset Filter
open scoped Topology
noncomputable section
variable {k H p : ℕ} (D : Design k H p)

theorem zero_product (B : ℕ) :
    ∏ q ∈ D.poolAt B, LargeGaps.density H 0 q = ∏ n ∈ range (B+1), Local.factor H D.forbidden n := by
  have e : ∏ q ∈ D.poolAt B, LargeGaps.density H 0 q =
      ∏ n ∈ (D.poolAt B).image Subtype.val, Local.factor H D.forbidden n := by
    rw [prod_image Subtype.val_injective.injOn]
    apply prod_congr rfl
    intro q h
    rw [Local.factor,ite_eq_left (And.intro q.property.1 (mem_filter.mp h).2)]
    simp [LargeGaps.density,div_eq_mul_inv]
  rw [e]
  apply prod_subset
  · intro n m
    obtain ⟨q,h,rfl⟩ := mem_image.mp m
    exact mem_subtype.mp (mem_filter.mp h).1
  · intro n m u
    unfold Local.factor
    split
    next h =>
      let q : Above (H^2) := ⟨n,h.1,D.forbidden_large h.1 h.2⟩
      exact (u (mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_subtype.mpr m,h.2⟩,rfl⟩)).elim
    next => rfl

theorem zero_limit : Tendsto (fun B => ∏ q ∈ D.poolAt B, LargeGaps.density H 0 q) atTop
    (𝓝 (Local.constant H D.forbidden)) := by
  simp_rw [D.zero_product]
  have h := D.large
  exact (Local.euler_product (by omega : 2 ≤ H) D.small_primes).tendsto_prod_nat.comp
    (tendsto_add_atTop_nat 1)
end
end Explicit.Design
