import Explicit.Tiny
namespace Explicit.Lattice
open Real Mark Finset
noncomputable section
variable {m d : ℕ} {i : Entry} {y : Fin d → ℕ}
set_option maxRecDepth 8192

theorem band_data (h : 5 ≤ i.val) :
    1/5 ≤ lower i ∧ lower i < upper i ∧ s i < lower i := by
  obtain ⟨a,b,_,c⟩ := (intervals i).2.2.2.2 h
  have t : (2450:ℝ) ≤ lo i := by exact_mod_cast a
  have u : (lo i:ℝ) < hi i := by exact_mod_cast b
  have v : (first i:ℝ) < (lo i:ℝ)*100000 := by exact_mod_cast c
  unfold lower upper s
  exact ⟨by linarith,by linarith,by linarith⟩

theorem many_coords (q : 0 < m) (e : ∑ a, y a = m) (S : Finset (Fin d)) {a : ℝ}
    (h : ∀ k ∈ S, a ≤ coords m y k) : S.card*a ≤ 1 := by
  have t : ∑ k, coords m y k = 1 := by
    simp only [coords,← sum_div,← Nat.cast_sum,e,div_self (by positivity : (m:ℝ) ≠ 0)]
  have u := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at u
  exact u.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun k _ _ => by unfold coords;positivity)).trans_eq t)

theorem mark_count (q : 0 < m) (e : ∑ a, y a = m) (i : Entry) :
    |Mark.multiplicity i univ (coords m y)| ≤ 5 := by
  unfold Mark.multiplicity
  split
  · norm_num
  next h =>
    rw [abs_of_nonneg (by positivity)]
    have t := (band_data (i := i) (by omega)).1
    have u := many_coords q e (univ.filter fun k =>
      lower i < coords m y k ∧ coords m y k ≤ upper i)
      (fun _ l => t.trans (mem_filter.mp l).2.1.le)
    linarith

def markWeight (m : ℕ) (i : Entry) : SeqR := fun k =>
  if lower i < k/m ∧ (k:ℝ)/m ≤ upper i then 1 else 0

theorem mark_tally (h : 5 ≤ i.val) (m : ℕ) (y : Fin d → ℕ) :
    Mark.multiplicity i univ (coords m y) = tally (markWeight m i) d y := by
  classical
  simp only [Mark.multiplicity,ite_eq_right (not_lt.mpr h),coords,tally,markWeight,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
end
end Explicit.Lattice
