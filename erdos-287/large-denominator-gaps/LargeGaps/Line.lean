import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
namespace LargeGaps
open MeasureTheory FourierTransform
open scoped SchwartzMap Real
noncomputable section

def vertical (v : ℝ) : ℂ := 1+2*Real.pi*Complex.I*v

theorem vertical_re (v : ℝ) : (vertical v).re = 1 := by simp [vertical]

theorem vertical_moment (g : 𝓢(ℝ,ℂ)) :
    Integrable (fun v => ‖g v‖ * ‖vertical v‖^2) := by
  have e (v : ℝ) : ‖g v‖ * ‖vertical v‖^2 =
      ‖g v‖ + (2*Real.pi)^2*(‖v‖^2*‖g v‖) := by
    rw [Complex.sq_norm,Complex.normSq_apply,vertical_re,Real.norm_eq_abs,sq_abs]
    simp [vertical]
    ring
  simp_rw [e]
  exact g.integrable.norm.add ((g.integrable_pow_mul volume 2).const_mul _)

theorem line_exp (v r : ℝ) :
    Complex.exp (-vertical v*r) = Complex.exp (-(r:ℂ)) *
      Complex.exp (((-2*Real.pi*v*r:ℝ):ℂ)*Complex.I) := by
  rw [← Complex.exp_add]
  unfold vertical
  push_cast
  congr 1
  ring

theorem line_inverse (g : 𝓢(ℝ,ℂ)) (r : ℝ) :
    (∫ v, g v * Complex.exp (-vertical v*r)) = Complex.exp (-(r:ℂ)) * 𝓕 g r := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [line_exp,smul_eq_mul]
  ring

theorem line_moment (g : 𝓢(ℝ,ℂ)) : Integrable (fun v : ℝ => v • g v) := by
  apply (g.integrable_pow_mul volume 1).mono' (by fun_prop)
  filter_upwards with v
  simp

theorem line_derivative (g : 𝓢(ℝ,ℂ)) (r : ℝ) :
    (∫ v, g v * (-vertical v*Complex.exp (-vertical v*r))) =
      Complex.exp (-(r:ℂ)) * (deriv (𝓕 (g : ℝ → ℂ)) r - 𝓕 g r) := by
  have h : Integrable (fun v : ℝ => (-2 * Real.pi * Complex.I * v : ℂ) • g v) := by
    simpa only [Complex.real_smul,mul_smul,smul_eq_mul,mul_assoc] using
      (line_moment g).const_mul (-2 * Real.pi * Complex.I)
  have m (f : ℝ → ℂ) (hf : Integrable f) :
      Integrable (fun v : ℝ => Complex.exp (((-2*Real.pi*v*r:ℝ):ℂ)*Complex.I) • f v) := by
    have a : Continuous (fun v : ℝ => Complex.exp (((-2*Real.pi*v*r:ℝ):ℂ)*Complex.I)) := by fun_prop
    apply hf.norm.mono' (a.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    filter_upwards with v
    simp [Complex.norm_exp]
  rw [SchwartzMap.fourier_coe,Real.deriv_fourier g.integrable (line_moment g),
    Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
    ← integral_sub (m _ h) (m _ g.integrable),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  simp only [line_exp,smul_eq_mul]
  unfold vertical
  ring
end
end LargeGaps
