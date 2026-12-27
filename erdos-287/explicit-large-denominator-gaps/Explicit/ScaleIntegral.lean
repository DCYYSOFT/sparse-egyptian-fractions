import Explicit.PrimeIntegral
namespace Explicit.Products
open Real Distribution MeasureTheory
noncomputable section
variable {H M : ℕ} {a b : ℝ}

theorem exp_scale (L : ℝ) (p : 0 < L) (t : 0 < a) (s : a ≤ b) :
    (∫ x in a..b, exp (L*x)/x) = ∫ y in exp (L*a)..exp (L*b), (log y)⁻¹ := by
  have d (x : ℝ) (_ : x ∈ Set.uIcc a b) :
      HasDerivAt (fun x => exp (L*x)) (exp (L*x)*L) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul L).exp
  have c : ContinuousOn (fun y => (log y)⁻¹) ((fun x => exp (L*x)) '' Set.uIcc a b) := by
    rintro _ ⟨x,i,rfl⟩
    rw [Set.uIcc_of_le s] at i
    exact ((Real.continuousAt_log (exp_pos _).ne').inv₀
      (by rw [log_exp];exact (mul_pos p (t.trans_le i.1)).ne')).continuousWithinAt
  rw [← intervalIntegral.integral_comp_mul_deriv' d (by fun_prop) c]
  apply intervalIntegral.integral_congr
  intro x i
  rw [Set.uIcc_of_le s] at i
  have u := t.trans_le i.1
  simp only [Function.comp_apply,log_exp]
  field_simp

theorem scale_count (h : 10000 ≤ H) (m : onset H ≤ M) (l : 1/10^70 ≤ a)
    (s : a ≤ b) (u : b ≤ 2) :
    |(primeCount ((scale M:ℝ)^a) ((scale M:ℝ)^b):ℝ) -
      (∫ x in a..b, exp (log (scale M)*x)/x)| ≤
      3*((scale M:ℝ)^b)*exp (-Y (scale M)/3) := by
  have p := scale_pos h m
  have t : 0 < log (scale M) := by linarith [Design.log_ten h m]
  have v : Strip (scale M) ((scale M:ℝ)^a) ((scale M:ℝ)^b) := by
    refine ⟨by positivity,?_,rpow_le_rpow_of_exponent_le ((log_nonneg_iff p).mp t.le) s,?_⟩
    · rw [log_rpow p]
      linarith [mul_le_mul_of_nonneg_right l t.le]
    · rw [log_rpow p]
      exact mul_le_mul_of_nonneg_right u t.le
  rw [exp_scale _ t (by linarith : 0 < a) s,← rpow_def_of_pos p,← rpow_def_of_pos p]
  exact prime_integral h m v
end
end Explicit.Products
