import Explicit.ProductLaw
namespace Explicit.Slice
open MeasureTheory Finset Filter
noncomputable section
variable {l r : ℝ} (s : Slice l r) {ι : Type*} [Fintype ι]
instance line_finite (l r : ℝ) : IsFiniteMeasure (line l r) := by unfold line; infer_instance

theorem joint_density (ι : Type*) [Fintype ι] :
    s.joint ι = (Measure.pi fun _ : ι => line l r).withDensity
      (fun x => ENNReal.ofReal (∏ i, s.density (x i))) := by
  apply Measure.pi_eq
  intro T m
  rw [withDensity_apply _ (MeasurableSet.univ_pi m),Measure.restrict_pi_pi]
  have a : Integrable (fun x : ι → ℝ => ∏ i, s.density (x i))
      (Measure.pi fun i => (line l r).restrict (T i)) :=
    Integrable.fintype_prod (f := fun _ => s.density) (fun _ => s.density_int.restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal a
    (Eventually.of_forall fun _ => prod_nonneg fun _ _ => s.density_nn _),
    integral_fintype_prod_eq_prod (fun _ : ι => s.density),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg s.density_nn)]
  apply prod_congr rfl
  intro i _
  rw [law,withDensity_apply _ (m i)]
  exact ofReal_integral_eq_lintegral_ofReal s.density_int.restrict
    (Eventually.of_forall s.density_nn)

theorem joint_expectation (u : (ι → ℝ) → ℝ) :
    (∫ x, u x ∂s.joint ι) =
    (∫ x, (∏ i, s.g (x i))^2 * u x ∂Measure.pi (fun _ : ι => line l r))/s.D^Fintype.card ι := by
  have a := Integrable.fintype_prod (μ := fun _ : ι => line l r)
    (f := fun _ => s.density) (fun _ => s.density_int)
  rw [s.joint_density,integral_withDensity_eq_integral_toReal_smul₀
    a.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (prod_nonneg (s := univ) fun i _ => s.density_nn (x i)),smul_eq_mul]
  simp only [density,prod_div_distrib,prod_const,card_univ,prod_pow,div_mul_eq_mul_div]
end
end Explicit.Slice
