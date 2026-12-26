import LargeGaps.Cap
import Mathlib.Analysis.Complex.Basic
namespace LargeGaps
open Finset Filter
noncomputable section

def fibre (P m : ℕ) :=
  (Icc 1 P ×ˢ Icc 1 P).filter fun x : ℕ × ℕ => x.1.lcm x.2 = m

def lcm_weight (P : ℕ) (u v : ℕ → ℂ) (m : ℕ) :=
  ∑ x ∈ fibre P m, u x.1 * v x.2

theorem fold_lcm (P : ℕ) (u v F : ℕ → ℂ) :
    (∑ a ∈ Icc 1 P, ∑ b ∈ Icc 1 P, u a * v b * F (a.lcm b)) =
    ∑ m ∈ Icc 1 (P^2), lcm_weight P u v m * F m := by
  let s := Icc 1 P ×ˢ Icc 1 P
  have toM (x : ℕ × ℕ) (hx : x ∈ s) : x.1.lcm x.2 ∈ Icc 1 (P^2) := by
    obtain ⟨a,b⟩ := mem_product.mp hx
    obtain ⟨u,h⟩ := mem_Icc.mp a
    obtain ⟨v,k⟩ := mem_Icc.mp b
    rw [sq]
    exact mem_Icc.mpr ⟨Nat.lcm_pos u v,(Nat.lcm_le_mul u v).trans (Nat.mul_le_mul h k)⟩
  rw [← sum_product',← sum_fiberwise_of_maps_to toM]
  apply sum_congr rfl
  intro m _
  unfold lcm_weight
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

theorem lcm_weight_bound {P m : ℕ} (mp : 0 < m) (u v : ℕ → ℂ)
    (hu : ∀ a ∈ Icc 1 P, ‖u a‖ ≤ 1) (hv : ∀ b ∈ Icc 1 P, ‖v b‖ ≤ 1) :
    ‖lcm_weight P u v m‖ ≤ (m.divisors.card:ℝ)^2 := by
  have sub : fibre P m ⊆ m.divisors ×ˢ m.divisors := by
    intro x hx
    have e := (mem_filter.mp hx).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨e ▸ Nat.dvd_lcm_left ..,mp.ne'⟩,
      Nat.mem_divisors.mpr ⟨e ▸ Nat.dvd_lcm_right ..,mp.ne'⟩⟩
  apply (norm_sum_le _ _).trans
  have u1 (x) (hx : x ∈ fibre P m) : ‖u x.1*v x.2‖ ≤ 1 := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hx).1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu _ a)).trans (hv _ b)
  apply (sum_le_sum u1).trans
  rw [sum_const,nsmul_eq_mul,mul_one,sq]
  have c := card_le_card sub
  rw [card_product] at c
  exact_mod_cast c
end
end LargeGaps
