import LargeGaps.MarkLine
namespace LargeGaps
open FourierTransform MeasureTheory
open scoped Real
noncomputable section

def waveLine (v : SmoothLine) (s t : ℝ) :=
  Complex.exp (((-2*Real.pi*t*(-s):ℝ):ℂ)*Complex.I) * v.test t

theorem wave_integrable (v : SmoothLine) (s : ℝ) : Integrable (waveLine v s) := by
  apply v.test.integrable.norm.mono'
  · unfold waveLine
    fun_prop
  · filter_upwards with t
    simp [waveLine,Complex.norm_exp]

theorem wave_formula (v : SmoothLine) (s : ℝ) : 𝓕⁻ v.test s = ∫ t, waveLine v s t := by
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  rfl

theorem wave_diff (v : SmoothLine) (x s t : ℝ) :
    waveLine (v.diff x) s t =
      waveLine v s t - Complex.exp (-vertical s*x) * waveLine v s (t+x) := by
  have eq (u : SmoothLine) (z : ℝ) : u.test z = Complex.exp z * (u.f z:ℂ) := rfl
  unfold waveLine
  rw [eq,eq,eq,show (v.diff x).f t = v.f t - v.f (t+x) from rfl,Complex.ofReal_sub,
    mul_sub,mul_sub]
  apply congrArg (fun y : ℂ => Complex.exp (((-2*Real.pi*t*(-s):ℝ):ℂ)*Complex.I) * (Complex.exp t * (v.f t:ℂ)) - y)
  simp only [← mul_assoc,← Complex.exp_add]
  unfold vertical
  push_cast
  apply congrArg (fun y : ℂ => Complex.exp y * (v.f (t+x):ℂ))
  ring

theorem wave_multiplier (v : SmoothLine) (x s : ℝ) :
    𝓕⁻ (v.diff x).test s = (1-Complex.exp (-vertical s*x)) * 𝓕⁻ v.test s := by
  rw [wave_formula,wave_formula,sub_mul,one_mul]
  simp_rw [wave_diff]
  rw [integral_sub (wave_integrable v s) (((wave_integrable v s).comp_add_right x).const_mul _),
    integral_const_mul,integral_add_right_eq_self]

theorem wave_small (v : SmoothLine) {x : ℝ} (hx : 0 < x) (s : ℝ) :
    ‖𝓕⁻ (v.diff x).test s‖ ≤ x * (2*‖vertical s‖*‖𝓕⁻ v.test s‖) := by
  rw [wave_multiplier,norm_mul,← mul_assoc, norm_sub_rev]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have e : ‖-vertical s*(x:ℂ)‖ = ‖vertical s‖*x := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hx.le]
  by_cases h : ‖-vertical s*(x:ℂ)‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le h).trans (by rw [e]; exact le_of_eq (by ring))
  have b : ‖Complex.exp (-vertical s*x)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp [Complex.mul_re,vertical_re,hx.le]
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  nlinarith
end
end LargeGaps
