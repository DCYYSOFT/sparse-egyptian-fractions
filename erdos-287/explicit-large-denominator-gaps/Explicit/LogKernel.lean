import Explicit.ThetaTotal
namespace Explicit.Products
open Real MeasureTheory
noncomputable section
variable {a b x : ℝ}
def reciprocal (x : ℝ) := (x*log x)⁻¹

theorem reciprocal_diff (p : 0 < x) (w : 1 ≤ log x) :
    HasDerivAt reciprocal (-(log x + 1)/(x*log x)^2) x := by
  have t : 0 < log x := by linarith
  have e := ((hasDerivAt_id' x).mul (Real.hasDerivAt_log p.ne')).inv
    (mul_ne_zero p.ne' t.ne')
  simp only [one_mul,mul_inv_cancel₀ p.ne'] at e
  exact e

theorem reciprocal_cont (p : 0 < a) (w : 1 ≤ log a) :
    ContinuousOn (deriv reciprocal) (Set.Icc a b) := by
  have g (y : ℝ) (i : y ∈ Set.Icc a b) := w.trans (log_le_log p i.1)
  have z : ∀ y ∈ Set.Icc a b, y ≠ 0 := fun _ i => (p.trans_le i.1).ne'
  have c := Real.continuousOn_log.mono (show Set.Icc a b ⊆ {0}ᶜ from fun _ i => z _ i)
  refine ContinuousOn.congr ((c.add (continuousOn_const (c := (1:ℝ)))).neg.div
    ((continuousOn_id.mul c).pow 2) ?_) ?_
  · intro y i
    exact pow_ne_zero 2 (mul_ne_zero (z y i) (by linarith [g y i] : log y ≠ 0))
  · exact fun y i => (reciprocal_diff (p.trans_le i.1) (g y i)).deriv

theorem reciprocal_bound (p : 0 < x) (w : 1 ≤ log x) :
    |reciprocal x| * x ≤ 1 ∧ |deriv reciprocal x| * x ≤ 2 * x⁻¹ := by
  have t : 0 < log x := by linarith
  rw [(reciprocal_diff p w).deriv,reciprocal,abs_of_pos (by positivity),abs_div,
    abs_neg,abs_of_pos (by positivity),abs_of_pos (by positivity)]
  constructor <;> field_simp <;> nlinarith

theorem integral_reciprocal (p : 0 < a) (w : 1 ≤ log a) (s : a ≤ b) :
    (∫ x in a..b, reciprocal x) = log (log b / log a) := by
  have g (y : ℝ) (i : y ∈ Set.Icc a b) : 0 < log y := by linarith [log_le_log p i.1]
  have h (y : ℝ) (i : y ∈ Set.uIcc a b) :
      HasDerivAt (fun y => log (log y)) (reciprocal y) y := by
    rw [Set.uIcc_of_le s] at i
    have e := (Real.hasDerivAt_log (p.trans_le i.1).ne').log (g y i).ne'
    simpa [reciprocal,div_eq_mul_inv,mul_comm] using e
  have c : ContinuousOn reciprocal (Set.Icc a b) :=
    fun y i => (reciprocal_diff (p.trans_le i.1) (w.trans (log_le_log p i.1))).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((intervalIntegrable_iff_integrableOn_Icc_of_le s).mpr c.integrableOn_Icc),
    log_div (g b ⟨s,le_rfl⟩).ne' (by linarith)]
end
end Explicit.Products
