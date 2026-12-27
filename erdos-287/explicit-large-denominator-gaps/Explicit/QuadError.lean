import Explicit.QuadReal
import Explicit.Thresholds
namespace Explicit
open Finset
noncomputable section
def isDC (j : Freq) : Bool := decide (j = 0)
def residualWeights (j : Freq) := lifted (rest (isDC j))
def controlWeights (j : Freq) := lifted (row (isDC j))

theorem diagonal_error {T : Entry → Entry → ℝ}
    (h : ∀ i j, |T i j - entry i j| ≤ 0.0000002) (j : Freq) :
    form T (residualWeights j) ≤ quadCeil j + 0.000005 := by
  refine (perturb h _).trans (le_trans (b := (diagInt (isDC j):ℝ)/1000000 + 4.3^2*0.0000002) (add_le_add (bound_rest _) ?_) ?_)
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (sum_nonneg fun i _ => abs_nonneg _) (norm_rest (isDC j)) 2) (by norm_num))
  · unfold quadCeil isDC diagInt
    by_cases m : j = 0 <;> norm_num [m]

theorem control_sum (j : Freq) :
    controlWeights j 1 + controlWeights j 3 + controlWeights j 4 = mixCeil j := by
  have a := (row_bounds (isDC j)).2.2
  unfold controlWeights lifted
  rw [← add_div,← add_div,← Int.cast_add,← Int.cast_add,a]
  unfold mixCeil isDC mixInt
  by_cases m : j = 0 <;> norm_num [m]

theorem weights_sub (j : Freq) (i : Entry) :
    residualWeights j i = lifted baseInt i - controlWeights j i := by
  simp only [residualWeights,controlWeights,lifted,rest,Int.cast_sub,sub_div]
end
end Explicit
