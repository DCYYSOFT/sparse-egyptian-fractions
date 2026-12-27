import Explicit.Law
namespace Explicit.Slice
open MeasureTheory Real
noncomputable section
variable {l r : ℝ} (s : Slice l r)
def linearDensity (x : ℝ) := s.g x/s.A
def linearLaw := (line l r).withDensity fun x => ENNReal.ofReal (s.linearDensity x)
theorem a_pos : 0 < s.A :=
  (mul_pos s.lp (log_pos (by linarith [s.rp]))).trans_le s.A_bounds.1
theorem linear_int : Integrable s.linearDensity (line l r) :=
  (s.continuous.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).div_const _
theorem linear_nn : 0 ≤ᵐ[line l r] s.linearDensity := by
  unfold line
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x m
  exact div_nonneg (s.bounds x ⟨m.1.le,m.2⟩).1 s.a_pos.le

instance : IsProbabilityMeasure s.linearLaw := by
  constructor
  rw [linearLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal s.linear_int s.linear_nn]
  unfold linearDensity
  rw [integral_div]
  have b : (∫ x, s.g x ∂line l r) = s.A :=
    (intervalIntegral.integral_of_le (mul_pos s.lp s.rp).le).symm
  rw [b,div_self s.a_pos.ne',ENNReal.ofReal_one]

theorem linear_ae : ∀ᵐ x ∂s.linearLaw, x ∈ Set.Ioc 0 (l*r) :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
def extras (ρ : Type*) [Fintype ρ] := Measure.pi (fun _ : ρ => s.linearLaw)
instance (ρ : Type*) [Fintype ρ] : IsProbabilityMeasure (s.extras ρ) := by unfold extras;infer_instance
end
end Explicit.Slice
