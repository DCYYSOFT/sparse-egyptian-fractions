import Explicit.Insertion
namespace Explicit.Lattice
open Finset
noncomputable section
variable {r : ℕ}

theorem order_compare (d r : ℕ) (f g b : (Fin d → ℕ) → ℝ)
    (h : ∀ y, (∀ i, 0 < y i) → (∑ i, y i) = r → |f y-g y| ≤ b y) :
    |ordered d r f-ordered d r g| ≤ ordered d r b := by
  induction d generalizing r with
  | zero =>
    by_cases a : r = 0
    · subst r
      simpa [ordered] using h Fin.elim0 (fun i => Fin.elim0 i) (by simp)
    · simp [ordered,a]
  | succ d ih =>
    rw [ordered,ordered,ordered,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i t => ?_)
    rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)]
    refine div_le_div_of_nonneg_right (ih _ _ _ _ ?_) (by positivity)
    intro y a e
    apply h
    · intro k
      cases k using Fin.cases with
      | zero => exact (mem_Ioc.mp t).1
      | succ k => simpa using a k
    · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,e]
      exact Nat.add_sub_of_le (mem_Ioc.mp t).2

theorem expect_compare (f g b : Stat)
    (h : ∀ d y, (∀ i, 0 < y i) → (∑ i, y i) = r → |f d y-g d y| ≤ b d y) :
    |expect r f-expect r g| ≤ expect r b := by
  unfold expect
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact div_le_div_of_nonneg_right (order_compare _ _ _ _ _ (h d)) (by positivity)

theorem expect_add (r : ℕ) (f g : Stat) :
    expect r (fun d y => f d y+g d y) = expect r f+expect r g := by
  simp only [expect,ordered_add,add_div,sum_add_distrib]

theorem expect_mul (r : ℕ) (c : ℝ) (f : Stat) :
    expect r (fun d y => c*f d y) = c*expect r f := by
  simp only [expect,ordered_mul,mul_div_assoc,mul_sum]
end
end Explicit.Lattice
