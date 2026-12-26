import LargeGaps.Line
import LargeGaps.MangoldtBessel
namespace LargeGaps
open Finset MeasureTheory FourierTransform
open scoped SchwartzMap
noncomputable section

def logWave (t : ℝ) (n : ℕ) :=
  Complex.exp (((-2*Real.pi*t*Real.log n:ℝ):ℂ)*Complex.I)

theorem wave_norm (t : ℝ) (n : ℕ) : ‖logWave t n‖ = 1 := by rw [logWave,Complex.norm_exp_ofReal_mul_I]

def logKernel (ψ : 𝓢(ℝ,ℂ)) (N : ℕ) (t : ℝ) :=
  𝓕⁻ ψ t * Complex.exp (((2*Real.pi*t*Real.log N:ℝ):ℂ)*Complex.I)

theorem logKernel_norm (ψ : 𝓢(ℝ,ℂ)) (N : ℕ) (t : ℝ) : ‖logKernel ψ N t‖ = ‖𝓕⁻ ψ t‖ := by
  rw [logKernel,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem wave_inverse (ψ : 𝓢(ℝ,ℂ)) (N : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ψ (Real.log (↑(m*n:ℕ)) - Real.log N) =
      ∫ t, logKernel ψ N t * logWave t m * logWave t n := by
  let r := Real.log (↑(m*n:ℕ)) - Real.log N
  calc
    _ = 𝓕 (𝓕⁻ ψ) r := by rw [fourier_fourierInv_eq]
    _ = _ := by
      rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      filter_upwards with t
      rw [smul_eq_mul,mul_comm]
      simp only [logKernel,logWave,mul_assoc,← Complex.exp_add]
      unfold r
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      push_cast
      congr 2
      ring

theorem log_wave_integrable (ψ : 𝓢(ℝ,ℂ)) (N m n : ℕ) (c : ℂ) :
    Integrable (fun t => logKernel ψ N t * logWave t m * logWave t n * c) := by
  refine (((𝓕⁻ ψ).integrable (μ := volume)).norm.mul_const ‖c‖).mono' ?_ ?_
  · unfold logKernel logWave; fun_prop
  filter_upwards with t
  simp only [norm_mul,wave_norm,logKernel_norm,mul_one,le_refl]
end
end LargeGaps
