import Explicit.Network
namespace Explicit.Geometry
open Finset
variable {k K : ℕ}
def localProduct (D : Edge k → ℕ) (a : Label k) := ∏ e ∈ incident a, D e
def globalProduct (D : Edge k → ℕ) := ∏ e, D e

theorem local_dvd (D : Edge k → ℕ) (a : Label k) : localProduct D a ∣ globalProduct D :=
  prod_dvd_prod_of_subset _ _ _ (subset_univ _)

theorem remove_factor {D : Edge k → ℕ} (pos : ∀ e, 0 < D e)
    {a : Label k} {e : Edge k} (m : e ∈ incident a) :
    localProduct D a / D e = ∏ t ∈ (incident a).erase e, D t := by
  unfold localProduct
  rw [← mul_prod_erase _ _ m, Nat.mul_div_cancel_left _ (pos e)]

theorem multiplier_limit {D : Edge k → ℕ} (pos : ∀ e, 0 < D e)
    (size : ∀ e, D e ≤ 2*K) (pk : 0 < K)
    {a : Label k} {e : Edge k} (m : e ∈ incident a) {v : ℕ} (h : v ≤ 2*K) (G : ℕ) :
    v/G*(localProduct D a/D e) ≤ (2*K)^(8*k) := by
  have b : localProduct D a/D e ≤ (2*K)^((incident a).erase e).card := by
    rw [remove_factor pos m,← prod_const]
    exact prod_le_prod (fun t _ => size t)
  refine (product_bound (G := G) h b).trans (Nat.pow_le_pow_right (by omega) ?_)
  have := card_pos.mpr (show (incident a).Nonempty from ⟨e,m⟩)
  rw [card_erase_of_mem m]
  have := degree a
  omega

theorem left_mem (e : Edge k) : e ∈ incident (left e) :=
  mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
theorem right_mem (e : Edge k) : e ∈ incident (right e) :=
  mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩
end Explicit.Geometry
