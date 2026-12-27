import Explicit.MarkScale
namespace Explicit.Design
open LargeGaps MeasureTheory Real Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p M : ℕ} (D : Design k H p) (A : Spectrum ι μ)
theorem mark_kernel (m : onset H ≤ M) (d : Fintype.card ι + 1 = H)
    (q : Above (H^2)) (h : 1+log (scale M) ≤ (q.val:ℝ)) (z : β) :
    let L := log (scale M)
    let C := D.multiplierAt (Fintype.card ι) L⁻¹
    ‖A.g z * (D.pruned A (selector true) L⁻¹ z / localFactor A q (selector true) L⁻¹ z)
      - A.g z * D.principal A L⁻¹ z‖ ≤
        (16+48*H)*C*L^(-(3/8):ℝ)*weighted A H z := by
  intro L C
  have l : 0 < L := D.log_pos_scale m
  have a := log_ten D.large m
  have c : 0 ≤ C := (by positivity : 0 ≤ L⁻¹^(2*H)).trans (D.multiplier_floor a (by omega))
  have e : 0 ≤ envelope A H z :=
    (zero_le_one.trans (moment_ge A z)).trans (envelope_ge A H z)
  have f := D.factor_bounds A q (by omega) (selector_le true) (inv_pos.mpr l) z
  have g := D.kernel_error A m true d z
  have b : 1*‖D.principal A L⁻¹ z‖ ≤ C*envelope A H z := by
    rw [one_mul,principal,norm_mul,Complex.norm_of_nonneg c]
    exact mul_le_mul_of_nonneg_left ((kernel_weight A z).trans (envelope_ge A H z)) c
  have w : 1 ≤ 2*(L⁻¹*1)*q.val := by
    change 1+L ≤ (q.val:ℝ) at h
    field_simp
    linarith
  have r := erase_scalar f.2.1 f.2.2 (by
      exact g.trans_eq (show 2*C*L^(-(3/8):ℝ)*envelope A H z =
        2*(C*envelope A H z)*L^(-(3/8):ℝ) by ring))
    b a (by exact_mod_cast q.property.1.pos) (Nat.cast_nonneg H) (mul_nonneg c e)
    zero_le_one zero_le_one (by norm_num) (by norm_num) w
  rw [one_mul,one_mul] at r
  rw [← mul_sub,norm_mul,weighted]
  exact (mul_le_mul_of_nonneg_left r (norm_nonneg _)).trans_eq (by ring)
end
end Explicit.Design
