import LargeGaps.Separation
namespace LargeGaps
open Finset
variable {α : Type*}

theorem variation (S : Finset α) (U : Finset ℕ) {Y : ℕ} (yp : 0 < Y)
    (sub : ∀ y ∈ U, Y ≤ y ∧ y < 2*Y) (f b : α → ℕ → ℂ)
    {B K : ℝ} (bp : 0 < B)
    (start : ∀ i ∈ S, ‖f i Y‖ ≤ B)
    (diff : ∀ i ∈ S, ∀ t ∈ range Y, ‖f i (Y+t+1)-f i (Y+t)‖ ≤ B/Y)
    (bound : ∀ (w : α → ℂ) (V : Finset ℕ), V ⊆ U → (∀ i ∈ S, ‖w i‖ ≤ 1) →
      ‖∑ i ∈ S, w i * ∑ y ∈ V, b i y‖ ≤ K) :
    ‖∑ i ∈ S, ∑ y ∈ U, f i y * b i y‖ ≤ 2*B*K := by
  have scale (w : α → ℂ) (V : Finset ℕ) (v : V ⊆ U)
      (r : ℝ) (rp : 0 < r) (h : ∀ i ∈ S, ‖w i‖ ≤ r) :
      ‖∑ i ∈ S, w i * ∑ y ∈ V, b i y‖ ≤ r*K := by
    have e := bound (fun i => w i / r) V v (by
      intro i hi
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le,div_le_iff₀ rp,one_mul]
      exact h i hi)
    simp_rw [div_mul_eq_mul_div] at e
    rw [← sum_div,norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le,div_le_iff₀ rp,
      mul_comm K] at e
    exact e
  rw [separate_y S U Y sub]
  apply (norm_add_le _ _).trans
  apply (add_le_add (scale _ _ (Subset.refl _) B bp start) (norm_sum_le _ _)).trans
  apply (add_le_add le_rfl (sum_le_sum (s := range Y) (fun t ht =>
    scale (fun i => f i (Y+t+1)-f i (Y+t)) _ (filter_subset _ _) (B/Y)
      (by positivity) (fun i hi => diff i hi t ht)))).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)
end LargeGaps
