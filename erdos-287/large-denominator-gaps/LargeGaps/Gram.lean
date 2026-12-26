import LargeGaps.Collision
namespace LargeGaps
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι α : Type*} (I : Finset ι) (S : Finset α) (w : α → ℝ) (u : ι → α → ℂ)

def gramEntry (i j : ι) := ∑ x ∈ S, (w x:ℂ)*(u i x*conj (u j x))

theorem dual_square (c : ι → ℂ) :
    ((∑ x ∈ S, w x * ‖∑ i ∈ I, c i * u i x‖^2 : ℝ):ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, c i*conj (c j)*gramEntry S w u i j := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,expand,gramEntry,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by rw [map_mul]; ring

theorem gram_bound [DecidableEq ι] {A B : ℝ} (b : 0 ≤ B)
    (diag : ∀ i ∈ I, ‖gramEntry S w u i i‖ ≤ A)
    (off : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ‖gramEntry S w u i j‖ ≤ B) (c : ι → ℂ) :
    ∑ x ∈ S, w x * ‖∑ i ∈ I, c i * u i x‖^2 ≤
      (A+I.card*B)*∑ i ∈ I, ‖c i‖^2 := by
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,dual_square]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((if i = j then A*‖c i‖^2 else 0) + B*‖c i‖*‖c j‖) := by
      apply sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro j hj
      rw [norm_mul,norm_mul,RCLike.norm_conj]
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl,← sq,mul_comm (‖c i‖^2)]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (diag i hi) (sq_nonneg _))
          (by positivity)
      rw [ite_eq_right h,zero_add,mul_assoc B,mul_comm B]
      exact mul_le_mul_of_nonneg_left (off i hi j hj h) (by positivity)
    _ ≤ _ := by
      simp only [sum_add_distrib,sum_ite_eq,← mul_sum]
      rw [sum_congr rfl (fun i hi => ite_eq_left hi),← mul_sum,← sum_mul,← mul_sum]
      rw [mul_assoc,← sq,add_mul,mul_comm (I.card:ℝ),mul_assoc B]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq b)
end
end LargeGaps
