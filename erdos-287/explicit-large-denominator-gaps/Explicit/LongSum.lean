import Explicit.LongAll
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R : Fin 2 → RampData) (i : Fin 2)
theorem long_sum (m : onset H ≤ M) (v : Fits R) (w : ∀ x, (R x).stretch = 1) :
    ∑ q ∈ tinyPrimes (scale M), D.forcedSum l e R i (scale M) q /
      (D.energy m l).K ≤ 1/10^38 := by
  let S := tinyPrimes (scale M)
  let L := log (scale M)
  have a : 0 < L := D.log_pos_scale m
  have b : ∑ q ∈ S, (if q = p then (1:ℝ)/10^40 else 0) ≤ 1/10^40 := by
    rw [sum_ite_eq']; split <;> norm_num
  have c : ∑ q ∈ S, (1/(q:ℝ))^2 ≤ 2 := by
    have f : S ⊆ range (tinyTop (scale M)+1) := fun q u =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp u).1).2)
    exact (sum_le_sum_of_subset_of_nonneg f fun _ _ _ => sq_nonneg _).trans (reciprocal_sq _)
  have d := tiny_energy D.large m D.smooth_order (R i) (w i)
  have g : 2*(1/(10^100*L^(1/8:ℝ)))*(∑ q ∈ S, 1/(q:ℝ)) ≤ 200/10^100 := by
    refine (mul_le_mul_of_nonneg_left (tiny_reciprocal (log_ten D.large m))
      (by positivity : 0 ≤ 2*(1/(10^100*L^(1/8:ℝ))))).trans_eq ?_
    unfold L at *
    field_simp; norm_num
  refine (sum_le_sum fun q u => D.all_long l e R i m u v w).trans ?_
  simp only [longPart,sum_add_distrib,← mul_sum,← sum_div] at *
  unfold S L at *
  linarith only [b,c,d,g]
end
end Explicit.Design
