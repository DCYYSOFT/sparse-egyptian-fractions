import Explicit.MarkSet
namespace Explicit.Mark.ShortChoice
open Real Finset Products Distribution
noncomputable section
variable (w : ShortChoice) {H M : ℕ}
theorem mark_mass (h : 10000 ≤ H) (m : onset H ≤ M) :
    |(∑ q ∈ w.markSet (scale M), 1/(q:ℝ)) - w.massFactor| ≤ 1/10^40 := by
  have t := Design.log_ten h m
  have y : 0 < log (scale M) := by linarith
  by_cases g : w.square ∨ w.j.val < 5
  · norm_num [markSet,massFactor,g]
  obtain ⟨a,b,_⟩ := Lattice.band_data (le_of_not_gt (not_or.mp g).2)
  have s : Strip (scale M) (exp (lower w.j * log (scale M)))
      (exp (upper w.j * log (scale M))) := by
    refine ⟨exp_pos _,?_,exp_le_exp.mpr (mul_le_mul_of_nonneg_right b.le y.le),?_⟩
    · rw [log_exp,div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right
        ((by norm_num : ((10:ℝ)^70)⁻¹ ≤ 1/5).trans a) y.le
    rw [log_exp]
    exact mul_le_mul_of_nonneg_right ((supported w.j).2.2.2.le.trans (by norm_num)) y.le
  have r := reciprocal_prime h m s
  rw [log_exp,log_exp,mul_div_mul_right _ _ y.ne'] at r
  rw [markSet,ite_eq_right g,massFactor,ite_eq_right g]
  refine r.trans ?_
  rw [neg_div,exp_neg,one_div]
  apply inv_anti₀ (by norm_num : (0:ℝ) < 10^40)
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  norm_num
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),Z_lower h m,(shift_box h m).2.1]
end
end Explicit.Mark.ShortChoice
