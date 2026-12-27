import Explicit.ProductSupport
namespace Explicit.Products
open Finset
noncomputable section
variable {l r : ℕ} {B : ℝ}
theorem decreasing (h : l < r) (f : ℕ → ℝ) (z : ℕ → ℂ)
    (a : ∀ n ∈ Ioc l r, 0 ≤ f n) (b : ∀ n ∈ Ico (l+1) r, f (n+1) ≤ f n)
    (c : ∀ k ∈ Ioc l r, ‖∑ n ∈ Ioc l k, z n‖ ≤ B) :
    ‖∑ n ∈ Ioc l r, (f n:ℂ)*z n‖ ≤ f (l+1)*B := by
  have e : (∑ n ∈ Ioc l r, (f n:ℂ)*z n) =
      (f r:ℂ)*(∑ n ∈ Ioc l r, z n) +
      ∑ k ∈ Ico (l+1) r, ((f k-f (k+1):ℝ):ℂ)*(∑ n ∈ Ioc l k, z n) := by
    have w (k : ℕ) (t : k ∈ Ico (l+1) r) :
        Ioc l k = (Ioc l r).filter fun n => n ≤ k := by
      obtain ⟨i,j⟩ := mem_Ico.mp t
      ext n
      simp only [mem_Ioc,mem_filter]
      omega
    rw [sum_congr (rfl : Ico (l+1) r = Ico (l+1) r) (g := fun k => ((f k-f (k+1):ℝ):ℂ)*
      (∑ n ∈ (Ioc l r).filter (fun n => n ≤ k), z n)) (fun k t => by rw [← w k t])]
    simp only [sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm (s := Ico (l+1) r),← sum_add_distrib]
    refine sum_congr rfl fun n t => ?_
    obtain ⟨i,j⟩ := mem_Ioc.mp t
    rw [← sum_filter,show (Ico (l+1) r).filter (fun k => n ≤ k) = Ico n r by
      ext k;simp only [mem_filter,mem_Ico];omega,← sum_mul,← Complex.ofReal_sum]
    have v : (∑ k ∈ Ico n r, (f k-f (k+1))) = f n-f r := by
      rw [← neg_sub,← sum_Ico_sub f j,← sum_neg_distrib]
      simp only [neg_sub]
    rw [v,Complex.ofReal_sub]
    ring
  rw [e]
  have t := mem_Ioc.mpr (show l < r ∧ r ≤ r from ⟨h,le_rfl⟩)
  have d := sum_Ico_sub f h
  rw [← neg_inj,← sum_neg_distrib] at d
  simp only [neg_sub] at d
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_of_nonneg (a _ t)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (c _ t) (a _ t))
    ((norm_sum_le _ _).trans (sum_le_sum (g := fun k => (f k-f (k+1))*B) ?_))).trans_eq ?_
  · intro k y
    obtain ⟨i,j⟩ := mem_Ico.mp y
    rw [norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr (b k y))]
    exact mul_le_mul_of_nonneg_left (c k (mem_Ioc.mpr ⟨i,j.le⟩)) (sub_nonneg.mpr (b k y))
  · rw [← sum_mul,d];ring
end
end Explicit.Products
