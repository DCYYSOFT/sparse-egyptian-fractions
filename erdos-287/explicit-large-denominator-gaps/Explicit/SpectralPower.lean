import Explicit.SpectralBase
namespace Explicit.Smoothing
open FourierTransform Real MeasureTheory Set LargeGaps
open scoped ContDiff SchwartzMap
noncomputable section

theorem spectral_power {f : ℝ → ℂ} {A : ℝ} (d : ContDiff ℝ ∞ f) (k : ℕ)
    (h : ∀ i ≤ k, Bounded (iteratedDeriv i f) A) (x : ℝ) :
    (1+|x|)^k * spectral f x ≤ 3^k*(9*A) := by
  induction k generalizing f with
  | zero =>
    simpa using spectral_base d.continuous (by simpa using h 0 le_rfl : Bounded f A) x
  | succ n ih =>
    have t : Bounded f A := by simpa using h 0 (by omega)
    have s := HasCompactSupport.of_support_subset_isCompact isCompact_Icc t.1
    have a := ih d (fun i hi => h i (by omega))
    have b := ih (contDiff_infty_iff_deriv.mp d).2 (fun i hi => by
      rw [← iteratedDeriv_succ'];exact h _ (by omega))
    rw [pow_succ,mul_assoc,pow_succ]
    apply (mul_le_mul_of_nonneg_left (spectral_step d s x) (by positivity : 0 ≤ (1+|x|)^n)).trans
    linarith only [a,b]

theorem window_bound {f : 𝓢(ℝ,ℂ)} {A K : ℝ} (p : 0 < K) (a : 0 ≤ A)
    (h : ∀ i ≤ 12, Bounded (iteratedDeriv i (f : ℝ → ℂ)) A)
    (b : 3^12*(9*A) ≤ K) : Effective.WindowBound f K := by
  refine ⟨p,fun k hk x => ?_⟩
  rw [SchwartzMap.fourier_coe]
  have t := spectral_power (f.smooth ⊤) k (fun i hi => h i (hi.trans hk)) x
  have q := t.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk)
    (by positivity : 0 ≤ 9*A)).trans b)
  unfold spectral at q
  rw [mul_add] at q
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans q,(le_add_of_nonneg_left (by positivity)).trans q⟩
end
end Explicit.Smoothing
