import Explicit.CycleExp
namespace Explicit.Lattice
open Finset
noncomputable section
variable {K : ℝ}

theorem ordered_diff (d r : ℕ) (f g : (Fin d → ℕ) → ℝ) (b : ∀ y, |f y-g y| ≤ K) :
    |ordered d r f-ordered d r g| ≤ cycle (fun _ => 1) d r*K := by
  induction d generalizing r with
  | zero =>
    by_cases e : r = 0
    · simpa [ordered,cycle,e] using b Fin.elim0
    · simp [ordered,cycle,e]
  | succ d ih =>
    rw [ordered,ordered,← sum_sub_distrib,cycle_step,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),one_mul,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (ih _ _ _ fun y => b (Fin.cons i y)) (by positivity)

theorem cycle_pos (d r : ℕ) : 0 ≤ cycle (fun _ => 1) d r := by
  induction d generalizing r with
  | zero => simp [cycle,ordered];split <;> norm_num
  | succ d ih =>
    rw [cycle_step]
    exact sum_nonneg fun i _ => div_nonneg (mul_nonneg zero_le_one (ih _)) (Nat.cast_nonneg _)

theorem interval_norm (r a b : ℕ) :
    ∑ d ∈ Icc a b, cycle (fun _ => 1) d r / d.factorial ≤ 1 := by
  refine le_trans ?_ (series_one r).le
  rw [series_extend _ (le_max_left r b)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => div_nonneg (cycle_pos d r) (by positivity))
  intro d i
  exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp i).2.trans (le_max_right _ _)))

theorem interval_diff (r a b : ℕ) (f g : (d : ℕ) → (Fin d → ℕ) → ℝ) (p : 0 ≤ K)
    (h : ∀ d ∈ Icc a b, ∀ y, |f d y-g d y| ≤ K) :
    |(∑ d ∈ Icc a b, r*ordered d r (f d)/d.factorial)-
      ∑ d ∈ Icc a b, r*ordered d r (g d)/d.factorial| ≤ r*K := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg r) p) (interval_norm r a b))
  rw [sum_mul]
  refine sum_le_sum fun d i => ?_
  rw [← sub_div,← mul_sub,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d.factorial),
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r),div_mul_eq_mul_div,mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ordered_diff _ _ _ _ (h d i)) (by positivity)) (by positivity)
end
end Explicit.Lattice
