import LargeGaps.ShiftTest
namespace LargeGaps
open MeasureTheory FourierTransform Filter
open scoped Real
noncomputable section

theorem third_moment (g : TestLine) :
    Integrable (fun s => (2*‖vertical s‖*‖g s‖)*‖vertical s‖^2) := by
  have k (s : ℝ) : ‖vertical s‖ ≤ 1+2*Real.pi*‖s‖ := by
    apply (norm_add_le _ _).trans
    simp [Real.norm_of_nonneg Real.pi_pos.le]
  have h : Integrable (fun s => (1+2*Real.pi*‖s‖)*‖g s‖) := by
    simp_rw [add_mul,one_mul,mul_assoc (2*Real.pi)]
    have b : Integrable (fun s => ‖s‖*‖g s‖) := by simpa only [pow_one] using g.integrable_pow_mul volume 1
    exact g.integrable.norm.add (b.const_mul (2*Real.pi))
  have j : Integrable (fun s => (1+2*Real.pi*‖s‖)*(‖s‖^2*‖g s‖)) := by
    have e (s : ℝ) : (1+2*Real.pi*‖s‖)*(‖s‖^2*‖g s‖) =
        (‖s‖^2*‖g s‖) + 2*Real.pi*(‖s‖^3*‖g s‖) := by ring
    simp_rw [e]
    exact (g.integrable_pow_mul volume 2).add ((g.integrable_pow_mul volume 3).const_mul (2*Real.pi))
  apply ((h.add (j.const_mul ((2*Real.pi)^2))).const_mul 2).mono'
  · unfold vertical
    fun_prop
  apply Eventually.of_forall
  intro s
  change ‖2*‖vertical s‖*‖g s‖*‖vertical s‖^2‖ ≤ 2*((1+2*Real.pi*‖s‖)*‖g s‖+
    (2*Real.pi)^2*((1+2*Real.pi*‖s‖)*(‖s‖^2*‖g s‖)))
  rw [Real.norm_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (k s) (by norm_num : (0:ℝ) ≤ 2))
      (norm_nonneg (g s))) (sq_nonneg _))
  rw [Complex.sq_norm,Complex.normSq_apply,vertical_re,Real.norm_eq_abs,sq_abs]
  simp [vertical]
  exact le_of_eq (by ring)
end
end LargeGaps
