import LargeGaps.Shelf
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
namespace LargeGaps
open MeasureTheory Set Filter
noncomputable section

def lineEnergy (v : SmoothLine) := ∫ r in Ioi (0:ℝ), deriv v.f r ^ 2

theorem energy_integrable (v : SmoothLine) :
    IntegrableOn (fun r => deriv v.f r ^ 2) (Ioi (0:ℝ)) := by
  have h : Continuous (deriv v.f) := v.smooth.continuous_deriv (by simp)
  exact ((h.pow 2).integrable_of_hasCompactSupport
    (by simpa only [sq] using v.compact.deriv.mul_right (f' := deriv v.f))).integrableOn

theorem energy_pos (v : SmoothLine) {b : ℝ} (hb : 0 < b) (hv : v.f b ≠ v.f 0) :
    0 < lineEnergy v := by
  obtain ⟨x,hx,e⟩ := exists_deriv_eq_slope v.f hb v.smooth.continuous.continuousOn
    (v.smooth.differentiable (by simp)).differentiableOn
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun r => sq_nonneg _))
    (energy_integrable v)).mpr
  have h : Continuous (deriv v.f) := v.smooth.continuous_deriv (by simp)
  apply ((h.pow 2).isOpen_support.inter isOpen_Ioi).measure_pos volume
  refine ⟨x,?_,hx.1⟩
  exact pow_ne_zero _ (e ▸ div_ne_zero (sub_ne_zero.mpr hv) (by linarith))

def baseEnergy := lineEnergy (shelf (show (0:ℝ)<1 by norm_num))

theorem baseEnergy_pos : 0 < baseEnergy := by
  apply energy_pos _ (show (0:ℝ)<2 by norm_num)
  change shelfFn 1 2 ≠ shelfFn 1 0
  rw [shelf_vanish (by norm_num) (by norm_num),shelf_core (by norm_num) (by norm_num)]
  norm_num

theorem shelf_scaled {a : ℝ} (ha : 0 < a) (r : ℝ) :
    deriv (shelf ha).f r = deriv (shelf zero_lt_one).f (a⁻¹*r) * a⁻¹ := by
  have eq : (shelf ha).f = fun x => (shelf zero_lt_one).f (a⁻¹*x) := by
    funext x
    simp [shelf,shelfFn]
  rw [eq]
  have h := ((shelf zero_lt_one).smooth.differentiable (by simp) (a⁻¹*r)).hasDerivAt
  simpa only [Function.comp_def,mul_one] using (h.comp r ((hasDerivAt_id' r).const_mul a⁻¹)).deriv

theorem shelf_energy {a : ℝ} (ha : 0 < a) : lineEnergy (shelf ha) = baseEnergy / a := by
  unfold lineEnergy
  simp_rw [shelf_scaled ha,mul_pow]
  rw [integral_mul_const,integral_comp_mul_left_Ioi
    (fun x => deriv (shelf zero_lt_one).f x ^ 2) 0 (inv_pos.mpr ha),mul_zero,inv_inv,smul_eq_mul]
  change a * baseEnergy * (a⁻¹)^2 = _
  field_simp
end
end LargeGaps
