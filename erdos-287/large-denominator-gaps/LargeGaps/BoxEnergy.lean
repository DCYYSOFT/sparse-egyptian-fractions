import LargeGaps.BoxCut
namespace LargeGaps
open Finset MeasureTheory
noncomputable section
variable {ι : Type*} [Fintype ι] {J : ℕ} {a : ℝ}

def boxLine (ha : 0 < a) (p : ι → Fin J) (i : ι) := dyadicLine ha (p i).val

omit [Fintype ι] in
theorem distinct_box (ha : 0 < a) {p q : ι → Fin J} (hne : p ≠ q) :
    ∃ i, ∀ x, deriv (boxLine ha p i).f x * deriv (boxLine ha q i).f x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact ⟨i,dyadic_separated ha (fun e => hi (Fin.ext e))⟩

theorem box_factor (ha : 0 < a) (p : ι → Fin J) :
    ∏ i, lineEnergy (boxLine ha p i) = (baseEnergy/a)^Fintype.card ι * boxMass p := by
  rw [boxMass,← card_univ,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold boxLine dyadicLine binWidth
  rw [shelf_energy,← div_div,div_eq_mul_inv _ (2^_)]

theorem box_energy (ha : 0 < a) (S : Finset (ι → Fin J)) :
    (∫ r, mixedSum S (boxLine ha) r ^ 2 ∂orthant ι) =
      (baseEnergy/a)^Fintype.card ι * ∑ p ∈ S, boxMass p := by
  rw [orthogonal_energy S _ (fun _ _ _ _ h => distinct_box ha h),mul_sum]
  exact sum_congr rfl fun p _ => box_factor ha p

theorem box_support (ha : 0 < a) (p : ι → Fin J) (r : ι → ℝ)
    (h : ∏ i, (boxLine ha p i).f (r i) ≠ 0) (i : ι) :
    r i ≤ 2*a*binWidth (p i) := by
  have e := (prod_ne_zero_iff.mp h i (mem_univ _))
  have b := bin_pos (p i)
  have lt : |r i| < 3*(a*binWidth (p i))/2 :=
    lt_of_not_ge fun hu => e (shelf_vanish (mul_pos ha b) hu)
  nlinarith [le_abs_self (r i),mul_pos ha b]

theorem boxes_narrow [DecidableEq ι] (ha : 0 < a) (J : ℕ) (T : ℝ) :
    narrow (tensorSum (boxes ι J T) (boxLine ha)) (2*a*T) := by
  intro r _ h
  obtain ⟨p,hp,hn⟩ := exists_ne_zero_of_sum_ne_zero h
  apply (sum_le_sum (fun i _ => box_support ha p r hn i)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (mem_filter.mp hp).2 (by positivity)
end
end LargeGaps
