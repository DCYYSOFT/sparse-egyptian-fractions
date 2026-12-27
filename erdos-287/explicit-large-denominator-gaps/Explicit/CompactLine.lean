import Explicit.SafeDecay
namespace Explicit
open MeasureTheory FourierTransform LargeGaps Real Filter
open scoped ContDiff
noncomputable section
variable {f : ℝ → ℝ}

theorem complex_iterate (h : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun x => (f x:ℂ)) = fun x => Complex.ofReal (iteratedDeriv n f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    exact ((h.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr
      (ENat.natCast_lt_top n)) x).hasDerivAt.ofReal_comp).deriv

def embed (f : SmoothLine) : TestLine :=
  (f.compact.comp_left (show Complex.ofReal 0 = 0 by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp f.smooth)

theorem derivative_integral (f : SmoothLine) (h : ∀ x, 1 < |x| → f.f x = 0)
    (j : ℕ) {B : ℝ} (b : ∀ x, |x| ≤ 1 → |iteratedDeriv j f.f x| ≤ B) :
    (∫ x, ‖iteratedDeriv j (embed f : ℝ → ℂ) x‖) ≤ 2*B := by
  change (∫ x, ‖iteratedDeriv j (fun t => (f.f t:ℂ)) x‖) ≤ _
  rw [complex_iterate f.smooth]
  have e : ∀ x ∉ Set.Icc (-1:ℝ) 1, ‖Complex.ofReal (iteratedDeriv j f.f x)‖ = 0 := by
    intro x m
    have c : 1 < |x| := lt_of_not_ge (fun t => m (abs_le.mp t))
    have u : f.f =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds c)] with y t
      exact h _ t
    rw [u.iteratedDeriv_eq j,iteratedDeriv_const]
    split <;> simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero e]
  have t := norm_setIntegral_le_of_norm_le_const (f := fun x => ‖Complex.ofReal (iteratedDeriv j f.f x)‖)
    (C := B) (measure_Icc_lt_top (μ := MeasureTheory.volume) (a := (-1:ℝ)) (b := 1))
    (fun x hx => by simpa using b x (abs_le.mpr hx))
  rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num),Real.norm_eq_abs] at t
  exact (le_abs_self _).trans (t.trans (by linarith))
end
end Explicit
