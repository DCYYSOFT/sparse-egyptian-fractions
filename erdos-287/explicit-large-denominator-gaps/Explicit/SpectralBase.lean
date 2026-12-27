import Explicit.SpectralStep
namespace Explicit.Smoothing
open FourierTransform Real MeasureTheory Set
open scoped ContDiff
noncomputable section
def Bounded (f : ℝ → ℂ) (A : ℝ) : Prop :=
  Function.support f ⊆ Icc 0 1 ∧ ∀ x, ‖f x‖ ≤ A

theorem base {f : ℝ → ℂ} {A : ℝ} (c : Continuous f) (h : Bounded f A) (x : ℝ) :
    ‖𝓕 f x‖ ≤ A := by
  apply (Real.norm_fourier_le_integral_norm f x).trans
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc 0 1)
    (fun y hy => norm_eq_zero.mpr (by by_contra hn; exact hy (h.1 hn)))]
  apply le_trans (setIntegral_mono_on (c.norm.integrableOn_Icc)
    (integrableOn_const (by simp)) measurableSet_Icc (fun y _ => h.2 y))
  simp [setIntegral_const,Real.volume_real_Icc]

theorem spectral_base {f : ℝ → ℂ} {A : ℝ} (c : Continuous f) (h : Bounded f A) (x : ℝ) :
    spectral f x ≤ 9*A := by
  have s := HasCompactSupport.of_support_subset_isCompact isCompact_Icc h.1
  rw [spectral,(freq_diff c s x).deriv]
  have a := (norm_nonneg _).trans (h.2 0)
  apply (add_le_add (base c h x) (base (by fun_prop) (A := 8*A) _ x)).trans (by linarith)
  constructor
  · intro y hy
    apply h.1
    exact fun e => hy (by simp [e])
  intro y
  by_cases e : f y = 0
  · simp only [e,smul_zero,norm_zero]; positivity
  obtain ⟨lo,hi⟩ := h.1 e
  simp only [smul_eq_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,abs_of_nonneg lo,mul_one]
  exact mul_le_mul (by nlinarith [pi_lt_four,pi_pos]) (h.2 y) (norm_nonneg _) (by norm_num)
end
end Explicit.Smoothing
