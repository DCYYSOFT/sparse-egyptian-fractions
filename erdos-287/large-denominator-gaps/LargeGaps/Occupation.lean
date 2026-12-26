import LargeGaps.Groups
namespace LargeGaps
open Finset
variable {ι : Type*}
noncomputable section

def occupied (U : ι → Finset ℕ) (j : ℕ) (i : ι) : ℝ :=
  if j ∈ U i then 1 else 0

theorem occupation (s : Finset ι) (w : ι → ℝ) (U : ι → Finset ℕ)
    (X Y : ℕ → ι → ℝ) (g m : ℕ) (hg : 2*m ≤ g) (hm : 0 < m)
    (D t a κ b : ℝ) (hd : 0 < D) (ht : 0 < t)
    (hw : ∀ i ∈ s, 0 ≤ w i) (one : ∑ i ∈ s, w i = 1)
    (small : ∀ i ∈ s, w i ≤ b) (labels : ∀ i ∈ s, U i ⊆ range g)
    (hit : ∀ j ∈ range g, ∀ i ∈ s, X j i ≤ occupied U j i * Y j i)
    (first : ∀ j ∈ range g, a ≤ mean s w (X j))
    (second : ∀ j ∈ range g, mean s w (fun i => (Y j i - D)^2) ≤ t^2)
    (margin : D * (m + κ) ≤ g * (a-t)) :
    ∃ T : Finset ι, T ⊆ s ∧ κ ≤ T.card * (g*b) ∧
      ∀ i ∈ T, ∃ x ∈ U i, ∃ y ∈ U i, x+m ≤ y ∧ y+m ≤ x+g := by
  classical
  have prob (j) (hj : j ∈ range g) : a-t ≤ D * mean s w (occupied U j) := by
    have zi : ∀ i ∈ s, (occupied U j i)^2 ≤ 1 := by
      intro i _
      unfold occupied
      split <;> norm_num
    linarith [first j hj, group_bound s w (X j) (Y j) (occupied U j) D t ht hw one
      (hit j hj) zi (second j hj)]
  let V (i : ι) : ℝ := (U i).card
  have e : ∑ j ∈ range g, mean s w (occupied U j) = mean s w V := by
    unfold mean
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← mul_sum]
    simp [occupied,V,inter_eq_right.mpr (labels i hi)]
  have h := sum_le_sum prob
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,e] at h
  have top : ∀ i ∈ s, V i ≤ g := by
    intro i hi
    unfold V
    exact_mod_cast (show (U i).card ≤ g by simpa using card_le_card (labels i hi))
  have mass := mass_bound s w V m g κ b hw one top (by positivity) (by positivity)
    small (le_of_mul_le_mul_left (margin.trans h) hd)
  refine ⟨_,filter_subset _ _,mass,?_⟩
  intro i hi
  obtain ⟨his,hv⟩ := mem_filter.mp hi
  exact edge hg hm (U i) (fun _ hx => mem_range.mp (labels i his hx))
    (by unfold V at hv; exact_mod_cast hv)
end
end LargeGaps
