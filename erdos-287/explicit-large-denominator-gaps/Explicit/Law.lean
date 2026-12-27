import Explicit.SliceBounds
import Mathlib.Probability.Moments.Variance
namespace Explicit.Slice
open MeasureTheory ProbabilityTheory
noncomputable section
variable {l r : ℝ} (s : Slice l r)

def line (l r : ℝ) := MeasureTheory.volume.restrict (Set.Ioc 0 (l*r))
def density (x : ℝ) := s.g x^2/s.D
def law := (line l r).withDensity fun x => ENNReal.ofReal (s.density x)

theorem d_pos : 0 < s.D := by
  have h := s.rp
  have t : 1/(1+r/2) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  exact (mul_pos s.lp (sub_pos.mpr t)).trans_le s.D_bounds.1

theorem square_int : Integrable (fun x => s.g x ^ 2) (line l r) :=
  (s.continuous.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem density_int : Integrable s.density (line l r) := s.square_int.div_const _

theorem density_nn (x : ℝ) : 0 ≤ s.density x := div_nonneg (sq_nonneg _) s.d_pos.le

instance : IsProbabilityMeasure s.law := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal s.density_int (Filter.Eventually.of_forall s.density_nn)]
  unfold density
  rw [integral_div]
  have b : (∫ x, s.g x ^ 2 ∂line l r) = s.D :=
    (intervalIntegral.integral_of_le (mul_pos s.lp s.rp).le).symm
  rw [b,div_self s.d_pos.ne',ENNReal.ofReal_one]

theorem expectation (u : ℝ → ℝ) :
    (∫ x, u x ∂s.law) = (∫ x in (0:ℝ)..l*r, s.g x^2 * u x)/s.D := by
  rw [law,integral_withDensity_eq_integral_toReal_smul₀
    s.density_int.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (s.density_nn _)]
  simp only [smul_eq_mul,density,div_mul_eq_mul_div,
    integral_div,line,intervalIntegral.integral_of_le (mul_pos s.lp s.rp).le]

theorem support_ae : ∀ᵐ x ∂s.law, x ∈ Set.Ioc 0 (l*r) :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem id_mem : MemLp id 2 s.law := by
  apply MemLp.of_bound aestronglyMeasurable_id (l*r)
  filter_upwards [s.support_ae] with x m
  simpa [Real.norm_eq_abs,abs_of_pos m.1] using m.2
end
end Explicit.Slice
