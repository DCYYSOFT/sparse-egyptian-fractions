import LargeGaps.Correction
namespace Explicit
open Finset
variable {ι : Type*} (s : Finset ι) (f : ι → ℂ)

theorem product_linear (a : ∑ i ∈ s, ‖f i‖ ≤ 1/2) :
    ‖∏ i ∈ s, (1+f i) - 1‖ ≤ 2 * ∑ i ∈ s, ‖f i‖ ∧
    ‖∏ i ∈ s, (1+f i) - 1 - ∑ i ∈ s, f i‖ ≤ (∑ i ∈ s, ‖f i‖)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s m ih =>
    rw [sum_insert m] at a
    obtain ⟨u,v⟩ := ih (by linarith [norm_nonneg (f i)])
    rw [prod_insert m,sum_insert m,sum_insert m]
    let P := ∏ i ∈ s, (1+f i)
    have t : ‖P‖ ≤ 2 := by
      have g := norm_sub_norm_le P 1
      rw [norm_one] at g
      change ‖P-1‖ ≤ _ at u
      linarith [norm_nonneg (f i)]
    constructor
    · rw [show (1+f i)*P-1 = (P-1)+f i*P by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      linarith [mul_le_mul_of_nonneg_left t (norm_nonneg (f i))]
    · rw [show (1+f i)*P-1-(f i+∑ j ∈ s, f j) =
        (P-1-∑ j ∈ s, f j)+f i*(P-1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      change ‖P-1‖ ≤ _ at u
      change ‖P-1-_‖ ≤ _ at v
      linarith [sq_nonneg ‖f i‖,mul_le_mul_of_nonneg_left u (norm_nonneg (f i))]
end Explicit
