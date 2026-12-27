import Explicit.Length
namespace Explicit
open Real MeasureTheory intervalIntegral
noncomputable section
def decay (l x : ℝ) := l/(l+x)
variable {l r : ℝ}
theorem decay_continuous (p : 0 < l) (h : 0 ≤ r) :
    ContinuousOn (decay l) (Set.uIcc 0 (l*r)) := by
  rw [Set.uIcc_of_le (by positivity)]
  apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
  intro x t
  exact (add_pos_of_pos_of_nonneg p t.1).ne'

theorem first_integral (p : 0 < l) (h : 0 ≤ r) :
    (∫ x in (0:ℝ)..l*r, decay l x) = l*log (1+r) := by
  have g (x : ℝ) (t : x ∈ Set.uIcc 0 (l*r)) :
      HasDerivAt (fun y => l*log (l+y)) (decay l x) x := by
    rw [Set.uIcc_of_le (by positivity)] at t
    have z : l+x ≠ 0 := (add_pos_of_pos_of_nonneg p t.1).ne'
    convert (((hasDerivAt_id' x).const_add l).log z).const_mul l using 1
    unfold decay
    ring
  rw [integral_eq_sub_of_hasDerivAt g (decay_continuous p h).intervalIntegrable]
  rw [show l+l*r = l*(1+r) by ring,log_mul p.ne' (by positivity),add_zero]
  ring

theorem second_integral (p : 0 < l) (h : 0 ≤ r) :
    (∫ x in (0:ℝ)..l*r, decay l x ^ 2) = l * (1-1/(1+r)) := by
  have g (x : ℝ) (t : x ∈ Set.uIcc 0 (l*r)) :
      HasDerivAt (fun y => -(l^2)*(l+y)⁻¹) (decay l x ^ 2) x := by
    rw [Set.uIcc_of_le (by positivity)] at t
    have z : l+x ≠ 0 := (add_pos_of_pos_of_nonneg p t.1).ne'
    convert (((hasDerivAt_id' x).const_add l).inv z).const_mul (-(l^2)) using 1
    unfold decay
    rw [div_pow]
    ring
  rw [integral_eq_sub_of_hasDerivAt g ((decay_continuous p h).pow 2).intervalIntegrable]
  rw [show l+l*r = l*(1+r) by ring,add_zero]
  field_simp
  ring
end
end Explicit
