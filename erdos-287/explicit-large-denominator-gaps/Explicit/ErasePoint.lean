import Explicit.EraseScalar
import Explicit.EraseIntegrable
namespace Explicit.Design
open LargeGaps MeasureTheory Real Filter
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p M : ℕ} (D : Design k H p) (T : Transform ι μ)
theorem erase_point (m : onset H ≤ M) (d : Fintype.card ι = H)
    (q : Above (H^2)) (i : ι) (u : 0 ≤ coord (scale M) q.val) (z : β × β) :
    let L := log (scale M)
    let C := D.multiplierAt (Fintype.card ι) L⁻¹
    let A := (shiftTransform T i u).square
    ‖A.g z * (D.pruned A (selector false) L⁻¹ z / localFactor A q (selector false) L⁻¹ z)
      - A.g z * D.principal A L⁻¹ z‖ ≤
        (16+48*H)*C*L^(-(3/8):ℝ)*weighted T.square H z := by
  intro L C A
  have l : 0 < L := D.log_pos_scale m
  have a := log_ten D.large m
  have c : 0 ≤ C := (by positivity : 0 ≤ L⁻¹^(2*H)).trans (D.multiplier_floor a d.le)
  have e : 0 ≤ envelope A H z :=
    (zero_le_one.trans (moment_ge A z)).trans (envelope_ge A H z)
  have f := D.factor_bounds A q d.le (selector_le false) (inv_pos.mpr l) z
  have g := D.kernel_error A m false (by simpa using d) z
  have r := erase_scalar f.2.1 f.2.2 (by
      exact g.trans_eq (show 2*C*L^(-(3/8):ℝ)*envelope A H z =
        2*(C*envelope A H z)*L^(-(3/8):ℝ) by ring))
    (D.principal_coord A a d.le z i) a (by exact_mod_cast q.property.1.pos)
    (Nat.cast_nonneg H) (mul_nonneg c e) (norm_nonneg _) (norm_nonneg _)
    (shift_norm T i u z.1) (shift_norm T i u z.2) (shift_linear T i l q.property.1.pos z.1)
  rw [← mul_sub,norm_mul,weighted]
  have b : ‖A.g z‖ = ‖T.square.g z‖ *
      (‖shiftFactor T i (coord (scale M) q.val) z.1‖ *
       ‖shiftFactor T i (coord (scale M) q.val) z.2‖) := by
    simp only [A,Transform.square,shiftTransform,norm_mul]; ring
  rw [b,mul_assoc]
  refine (mul_le_mul_of_nonneg_left r (norm_nonneg _)).trans_eq ?_
  change ‖T.square.g z‖ * ((16+48*H)*(C*envelope T.square H z)*L^(-(3/8):ℝ)) = _
  ring
end
end Explicit.Design
