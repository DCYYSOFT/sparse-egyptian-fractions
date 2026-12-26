import LargeGaps.Gram
namespace LargeGaps
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι α : Type*} (I : Finset ι) (S : Finset α) (w : α → ℝ) (u : ι → α → ℂ)

theorem weighted_cauchy (hw : ∀ x ∈ S, 0 ≤ w x) (z y : α → ℂ) :
    ‖∑ x ∈ S, (w x:ℂ)*z x*y x‖^2 ≤
      (∑ x ∈ S, w x*‖z x‖^2) * (∑ x ∈ S, w x*‖y x‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have t := sum_mul_sq_le_sq_mul_sq S (fun x => Real.sqrt (w x)*‖z x‖)
    (fun x => Real.sqrt (w x)*‖y x‖)
  simp only [mul_pow,mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),← sq] at t
  have eq : ∀ x ∈ S, Real.sqrt (w x)^2 = w x := fun x hx => Real.sq_sqrt (hw x hx)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  convert t using 2
  · exact sum_congr rfl fun x hx => by rw [eq x hx,abs_of_nonneg (hw x hx)]
  · exact sum_congr rfl fun x hx => by rw [eq x hx]
  · exact sum_congr rfl fun x hx => by rw [eq x hx]

theorem weighted_bessel {A B : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) (hw : ∀ x ∈ S, 0 ≤ w x)
    (diag : ∀ i ∈ I, ‖gramEntry S w u i i‖ ≤ A)
    (off : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ‖gramEntry S w u i j‖ ≤ B) (z : α → ℂ) :
    ∑ i ∈ I, ‖∑ x ∈ S, (w x:ℂ)*z x*u i x‖^2 ≤
      (A+I.card*B)*(∑ x ∈ S, w x*‖z x‖^2) := by
  classical
  let f := fun i => ∑ x ∈ S, (w x:ℂ)*z x*u i x
  let c := fun i => conj (f i)
  let J := ∑ i ∈ I, ‖f i‖^2
  let y := fun x => ∑ i ∈ I, c i*u i x
  have eq : ∑ x ∈ S, (w x:ℂ)*z x*y x = (J:ℂ) := by
    simp only [y,mul_sum,J,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul']
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_rhs => rhs; unfold f
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by unfold c; ring
  have jp : 0 ≤ J := sum_nonneg fun _ _ => sq_nonneg _
  have e := weighted_cauchy S w hw z y
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg jp] at e
  have k := gram_bound I S w u b diag off c
  simp only [c,Complex.norm_conj] at k
  have p := e.trans (mul_le_mul_of_nonneg_left k (sum_nonneg fun x hx =>
    mul_nonneg (hw x hx) (sq_nonneg _)))
  change J^2 ≤ _ * (_ * J) at p
  change J ≤ _
  rcases jp.eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (by positivity) (sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _))
  apply le_of_mul_le_mul_right _ h
  linarith only [p]
end
end LargeGaps
