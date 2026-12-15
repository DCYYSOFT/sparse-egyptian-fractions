import Occupancy
open Finset
namespace E287
noncomputable section

variable {Ω : Type} (s : Finset Ω) (w : Ω → ℝ) (Y : Ω → ℕ → ℕ → ℝ) (m : ℕ)

def rowCount (n : Ω) (g : ℕ) : ℝ := ∑ i ∈ range m, Y n g i

/-- First moment from one lower bound at each individual coordinate. -/
theorem sum_singles (C : ℝ)
    (h : ∀ g < 26, ∀ i < m, C ≤ ∑ n ∈ s, w n * Y n g i) :
    26*m*C ≤ first s w (rowCount Y m) := by
  unfold first rowCount
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _g ∈ range 26, ∑ _i ∈ range m, C := by simp; ring
    _ ≤ _ := by
      refine sum_le_sum fun g hg => ?_
      rw [sum_comm (s := s)]
      exact sum_le_sum fun i hi => h g (mem_range.mp hg) i (mem_range.mp hi)

/-- Ordered pairs, with the diagonal isolated using idempotence. -/
theorem sum_pairs (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ n ∈ s, ∀ g < 26, ∀ i < m, Y n g i ^ 2 = Y n g i)
    (h : ∀ g < 26, ∀ i < m, ∀ j < m, i ≠ j →
      (∑ n ∈ s, w n * (Y n g i * Y n g j)) ≤ C) :
    second s w (rowCount Y m) ≤ first s w (rowCount Y m) + 26*(m:ℝ)^2*C := by
  let B := fun n g i j => if i = j then (0:ℝ) else Y n g i * Y n g j
  have eq (n) (hn : n ∈ s) (g) (hg : g ∈ range 26) :
      rowCount Y m n g ^2 = rowCount Y m n g +
        ∑ i ∈ range m, ∑ j ∈ range m, B n g i j := by
    unfold rowCount
    rw [pow_two,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    conv_rhs => lhs; rw [← sum_ite_eq_of_mem (range m) i (fun j => Y n g j) hi]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    by_cases e : i = j
    · subst j
      simpa [B,pow_two] using hb n hn g (mem_range.mp hg) i (mem_range.mp hi)
    · simp [B,e]
  have de : second s w (rowCount Y m) = first s w (rowCount Y m) +
      ∑ n ∈ s, w n * ∑ g ∈ range 26, ∑ i ∈ range m, ∑ j ∈ range m, B n g i j := by
    unfold second first
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [← mul_add,← sum_add_distrib]
    congr 1
    exact sum_congr rfl (eq n hn)
  rw [de]
  apply add_le_add_right
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _g ∈ range 26, ∑ _i ∈ range m, ∑ _j ∈ range m, C := by
      refine sum_le_sum fun g hg => ?_
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      by_cases e : i = j
      · simpa [B,e] using hc
      · simpa only [B,ite_eq_right e] using h g (mem_range.mp hg) i (mem_range.mp hi)
          j (mem_range.mp hj) e
    _ = _ := by simp; ring

/-- End-to-end finite occupancy implication with the single and off-diagonal
inputs stated only at individual positions. -/
theorem separated_hits (hm : 0 < m) {T U : ℝ} (ht : 1204 ≤ T) (hu : 0 < U)
    (hw : ∀ n ∈ s, 0 ≤ w n)
    (hy : ∀ n ∈ s, ∀ g < 26, ∀ i < m, Y n g i ^ 2 = Y n g i)
    (h0 : 0 < mass s w) (h1 : mass s w ≤ (1+1/10^5)*U)
    (h2 : ∀ g < 26, ∀ i < m,
      (1-1/10^5)*(1-1/10^7)*T*U/(26*m) ≤ ∑ n ∈ s, w n * Y n g i)
    (h3 : ∀ g < 26, ∀ i < m, ∀ j < m, i ≠ j →
      (∑ n ∈ s, w n * (Y n g i * Y n g j)) ≤
      (2/(541698/10^6)+3/10^4+1/10^5)*(1+1/10^7)*T^2*U/(26*m)^2) :
    ∃ n ∈ s, ∃ g < 26, ∃ l < 26, g+7 ≤ l ∧ l ≤ g+19 ∧
      (∃ i < m, Y n g i = 1) ∧ ∃ j < m, Y n l j = 1 := by
  have hx : ∀ n ∈ s, ∀ g < 26, 0 ≤ rowCount Y m n g := by
    intro n hn g hg
    refine sum_nonneg fun i hi => ?_
    rw [← hy n hn g hg i (mem_range.mp hi)]
    exact sq_nonneg _
  have b := sum_singles s w Y m _ h2
  rw [mul_div_cancel₀ _ (by positivity)] at b
  have c := sum_pairs s w Y m _ (by positivity) hy h3
  have cc : second s w (rowCount Y m) ≤ first s w (rowCount Y m) +
      ((2/(541698/10^6)+3/10^4+1/10^5)*(1+1/10^7)/26)*T^2*U := by
    refine c.trans_eq ?_
    congr 1
    field_simp
  obtain ⟨n,hn,hg⟩ := eight_groups s w (rowCount Y m) hw hx ht hu h0 h1 b cc
  obtain ⟨g,hg,l,hl,sep,bnd⟩ := group_pair _ (filter_subset ..) hg
  have hit (r) (hr : r ∈ occupied (rowCount Y m) n) :
      r < 26 ∧ ∃ i < m, Y n r i = 1 := by
    obtain ⟨h,p⟩ := mem_filter.mp hr
    have h' := mem_range.mp h
    refine ⟨h',?_⟩
    by_contra! miss
    have z : rowCount Y m n r = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi' := mem_range.mp hi
      rcases mul_eq_zero.mp (show Y n r i * (Y n r i-1) = 0 by
        linarith only [hy n hn r h' i hi']) with e | e
      · exact e
      · exact False.elim (miss i hi' (sub_eq_zero.mp e))
    exact (ne_of_gt p) z
  exact ⟨n,hn,g,(hit g hg).1,l,(hit l hl).1,sep,bnd,(hit g hg).2,(hit l hl).2⟩

end
end E287
