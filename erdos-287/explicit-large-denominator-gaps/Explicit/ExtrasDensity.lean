import Explicit.ProductDensity
import Explicit.LinearLaw
namespace Explicit.Slice
open MeasureTheory Finset Filter
noncomputable section
variable {l r : ℝ} (s : Slice l r) {ι : Type*} [Fintype ι]

theorem extra_pos (ι : Type*) [Fintype ι] :
    ∀ᵐ x ∂Measure.pi (fun _ : ι => line l r), 0 ≤ ∏ i, s.linearDensity (x i) := by
  rw [line,← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with x m
  apply prod_nonneg
  intro i _
  have a := m i (Set.mem_univ i)
  exact div_nonneg (s.bounds _ ⟨a.1.le,a.2⟩).1 s.a_pos.le

theorem extras_density (ι : Type*) [Fintype ι] :
    s.extras ι = (Measure.pi fun _ : ι => line l r).withDensity
      (fun x => ENNReal.ofReal (∏ i, s.linearDensity (x i))) := by
  apply Measure.pi_eq
  intro T m
  rw [withDensity_apply _ (MeasurableSet.univ_pi m),Measure.restrict_pi_pi]
  have a : Integrable (fun x : ι → ℝ => ∏ i, s.linearDensity (x i))
      (Measure.pi fun i => (line l r).restrict (T i)) :=
    Integrable.fintype_prod (f := fun _ => s.linearDensity) (fun _ => s.linear_int.restrict)
  have g : ∀ᵐ x ∂Measure.pi (fun i => (line l r).restrict (T i)), 0 ≤ ∏ i, s.linearDensity (x i) := by
    rw [← Measure.restrict_pi_pi]
    exact ae_restrict_of_ae (s.extra_pos ι)
  rw [← ofReal_integral_eq_lintegral_ofReal a g,
    integral_fintype_prod_eq_prod (fun _ : ι => s.linearDensity),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg_of_ae (ae_restrict_of_ae s.linear_nn))]
  apply prod_congr rfl
  intro i _
  rw [linearLaw,withDensity_apply _ (m i)]
  exact ofReal_integral_eq_lintegral_ofReal s.linear_int.restrict (ae_restrict_of_ae s.linear_nn)

theorem extra_expectation (u : (ι → ℝ) → ℝ) :
    (∫ x, u x ∂s.extras ι) =
    (∫ x, (∏ i, s.g (x i)) * u x ∂Measure.pi (fun _ : ι => line l r))/s.A^Fintype.card ι := by
  have a := Integrable.fintype_prod (μ := fun _ : ι => line l r)
    (f := fun _ => s.linearDensity) (fun _ => s.linear_int)
  rw [s.extras_density,integral_withDensity_eq_integral_toReal_smul₀
    a.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [s.extra_pos ι] with x h
  rw [ENNReal.toReal_ofReal h,smul_eq_mul]
  simp only [linearDensity,prod_div_distrib,prod_const,card_univ,div_mul_eq_mul_div]
end
end Explicit.Slice
