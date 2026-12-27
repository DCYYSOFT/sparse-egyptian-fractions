import Explicit.EffTotalError
import Explicit.Reciprocal
namespace Explicit.Oscillation
open Real Finset Filter
theorem tail_sum : (∑' l : ℤ, 1/(l:ℝ)^2) ≤ 4 := by
  have h := (summable_one_div_int_pow.mpr (by decide : 1 < 2)).hasSum.nat_add_neg
  have u := h.tendsto_sum_nat
  simp only [Int.cast_natCast,Int.cast_neg,neg_sq,Int.cast_zero,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,div_zero,add_zero,sum_add_distrib] at u
  apply le_of_tendsto u
  refine Eventually.of_forall fun n => ?_
  have b := reciprocal_sq n
  simp only [div_pow,one_pow] at b
  linarith
end Explicit.Oscillation
