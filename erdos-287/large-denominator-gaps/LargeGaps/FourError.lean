import Mathlib.Analysis.Complex.Basic
namespace LargeGaps
open Finset
variable {α : Type*}

theorem step_error (S : Finset α) (w f g : α → ℂ) (B : ℝ)
    (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) (err : ∀ i ∈ S, ‖f i-g i‖ ≤ B) :
    ‖(∑ i ∈ S, w i * f i) - ∑ i ∈ S, w i * g i‖ ≤ S.card*B := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw i hi)).trans (err i hi)

noncomputable def doubleWeight (S : Finset α) (u v : α → ℂ) (f : α → α → ℂ) :=
  ∑ i ∈ S, ∑ j ∈ S, u i * v j * f i j

theorem double_error (S : Finset α) (u v : α → ℂ) (f g : α → α → ℂ) (B : ℝ)
    (hu : ∀ i ∈ S, ‖u i‖ ≤ 1) (hv : ∀ i ∈ S, ‖v i‖ ≤ 1)
    (err : ∀ i ∈ S, ∀ j ∈ S, ‖f i j-g i j‖ ≤ B) :
    ‖doubleWeight S u v f - doubleWeight S u v g‖ ≤ (S.card:ℝ)^2*B := by
  unfold doubleWeight
  rw [← sum_product',← sum_product',sq,← Nat.cast_mul,← card_product]
  apply step_error (S ×ˢ S) (fun p => u p.1*v p.2) (fun p => f p.1 p.2) (fun p => g p.1 p.2)
  · intro i hi
    obtain ⟨a,b⟩ := mem_product.mp hi
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu _ a)).trans (hv _ b)
  · intro i hi
    obtain ⟨a,b⟩ := mem_product.mp hi
    exact err _ a _ b
end LargeGaps
