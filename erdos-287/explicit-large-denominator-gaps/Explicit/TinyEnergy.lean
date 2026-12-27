import Explicit.TinyPrimeSet
import Explicit.RampShiftEnergy
import Explicit.GuardLines
namespace Explicit.Mark
open Real MeasureTheory Finset
noncomputable section
variable {H M j : ℕ}
theorem tiny_energy (h : 10000 ≤ H) (m : onset H ≤ M) (p : 0 < j)
    (r : RampData) (u : r.stretch = 1) :
    ∑ q ∈ tinyPrimes (scale M), r.shiftEnergy j (coord (scale M) q)/q ≤ 4/10^110 := by
  have t := mul_le_mul_of_nonneg_left (tiny_squares h m)
    (by norm_num : (0:ℝ) ≤ 10^30)
  rw [mul_sum] at t
  refine le_trans (sum_le_sum ?_) (t.trans (by norm_num))
  intro q _
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (r.shift_energy p u
    (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))) (Nat.cast_nonneg _)

theorem guard_tiny_energy (h : 10000 ≤ H) (m : onset H ≤ M) (p : 0 < j)
    (r : RampData) (u : r.stretch = 1) :
    (∑ q ∈ tinyPrimes (scale M), pairEnergy j guardLine guardLine *
      r.shiftEnergy j (coord (scale M) q)/q) ≤ 8/10^40 := by
  have t := (guardLine.pair_range guardLine p)
  have a : pairEnergy j guardLine guardLine ≤ 2*10^70 := t.2.trans (by norm_num [guardLine,eps])
  simp_rw [mul_div_assoc,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (tiny_energy h m p r u) t.1).trans
    ((mul_le_mul_of_nonneg_right a (by positivity)).trans (by norm_num))
end
end Explicit.Mark
