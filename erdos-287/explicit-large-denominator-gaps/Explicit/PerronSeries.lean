import Explicit.PerronInversion
namespace Explicit.Perron
open Real MeasureTheory Distribution
noncomputable section
variable {η c : ℝ}
def atom (a : ℕ → ℂ) (s : ℂ) (n : ℕ) := a n * Complex.exp (-s*log n)
def wave (η c X : ℝ) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :=
  a n * (Complex.exp (-atHeight c t * (↑(log n-X):ℂ)) * kernel η (atHeight c t))

theorem atom_term {a : ℕ → ℂ} (h : a 0 = 0) (s : ℂ) (n : ℕ) :
    atom a s n = LSeries.term a s n := by
  by_cases t : n = 0
  · simp [atom,t,h]
  rw [atom,LSeries.term_of_ne_zero t,Complex.cpow_def_of_ne_zero (by exact_mod_cast t : (n:ℂ) ≠ 0),
    div_eq_mul_inv,← Complex.exp_neg,Complex.ofReal_log (by positivity),Complex.ofReal_natCast]
  ring_nf

theorem wave_norm (η c X : ℝ) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖wave η c X a n t‖ = ‖atom a c n‖ * (exp (c*X)*‖kernel η (atHeight c t)‖) := by
  rw [wave,atom,norm_mul,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    axis_height,mul_zero,sub_zero]
  rw [show -c*(log n-X) = -c*log n + c*X by ring,exp_add]
  ring

theorem wave_int (h : 1/2 ≤ c) (u : c ≤ 2) (p : 0 ≤ η) (v : η ≤ 1/10)
    (X : ℝ) (a : ℕ → ℂ) (n : ℕ) : Integrable (wave η c X a n) := by
  refine (((kernel_int h u p v).norm.const_mul (exp (c*X))).const_mul ‖atom a c n‖).mono' ?_
    (Filter.Eventually.of_forall fun t => (wave_norm η c X a n t).le)
  apply Measurable.aestronglyMeasurable
  unfold wave kernel atHeight
  fun_prop

theorem wave_sum (η c X : ℝ) (a : ℕ → ℂ) (t : ℝ) :
    (∑' n, wave η c X a n t) =
      (∑' n, atom a (atHeight c t) n) * Complex.exp (atHeight c t*X) * kernel η (atHeight c t) := by
  rw [← tsum_mul_right,← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [wave,atom,mul_assoc (a n),← Complex.exp_add,Complex.ofReal_sub,
    show -atHeight c t*↑(log n)+atHeight c t*X =
      -atHeight c t*(↑(log n)-(X:ℂ)) by ring]
  ring
end
end Explicit.Perron
