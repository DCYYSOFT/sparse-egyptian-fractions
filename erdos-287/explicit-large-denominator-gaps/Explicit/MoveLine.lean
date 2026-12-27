import Explicit.Rectangle
namespace Explicit.Perron
open MeasureTheory Real Distribution
noncomputable section
variable {b c X η T K A : ℝ} {F : ℂ → ℂ}

theorem integrand_norm (h : 1/2 ≤ c) (u : c ≤ 2) (p : 0 ≤ η) (v : η ≤ 1/10)
    (x : 0 ≤ X) {t : ℝ} (g : ‖F (atHeight c t)‖ ≤ K) {r : ℝ} (a : c ≤ r) :
    ‖integrand F η X (atHeight c t)‖ ≤ (K * exp (r*X) * 12)/(1+t^2) := by
  rw [integrand,norm_mul,norm_mul,Complex.norm_exp,Complex.mul_re,axis_height,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv,mul_assoc (K*_) 12]
  exact mul_le_mul (mul_le_mul g (exp_le_exp.mpr (mul_le_mul_of_nonneg_right a x))
    (exp_pos _).le ((norm_nonneg _).trans g)) (kernel_decay h u p v t)
      (norm_nonneg _) (by have := (norm_nonneg _).trans g;positivity)

theorem line_estimate (h : 1/2 ≤ b) (j : b ≤ c) (u : c ≤ 2) (p : 0 ≤ η) (v : η ≤ 1/10)
    (x : 0 ≤ X) (w : 0 < T) (k : 0 ≤ K) (a : 0 ≤ A)
    (d : ∀ z : ℂ, b ≤ z.re → z.re ≤ c → |z.im| ≤ T →
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ K)
    (l : ∀ t : ℝ, T ≤ |t| → ‖F (atHeight c t)‖ ≤ A) :
    ‖∫ t, integrand F η X (atHeight c t)‖ ≤
      K*exp (b*X)*12*(2*T) + 2*((K*exp (c*X)*12/T^2)*(c-b)) + 2*(A*exp (c*X)*12/T) := by
  refine (truncate w (show 0 ≤ A*exp (c*X)*12 by positivity) ?_).trans (add_le_add ?_ le_rfl)
  · intro t m
    refine (integrand_norm (h.trans j) u p v x (l t m) le_rfl).trans ?_
    have e : 0 < t^2 := sq_pos_of_ne_zero (abs_pos.mp (w.trans_le m))
    exact div_le_div_of_nonneg_left (by positivity) e (by linarith)
  apply rectangle w j
  · intro z i o m
    have f := (d z i o m).1
    have nz : z ≠ 0 := by intro e;rw [e,Complex.zero_re] at i;linarith
    unfold integrand kernel
    fun_prop (disch := positivity)
  · intro t m
    have g := d (atHeight b t) (by simp) (by simpa using j) (by simpa using m)
    exact (integrand_norm h (j.trans u) p v x g.2 le_rfl).trans
      (div_le_self (by positivity) (by nlinarith))
  · intro s i o t m
    have g := d (atHeight s t) (by simpa using i) (by simpa using o) (by simpa using m.le)
    refine (integrand_norm (h.trans i) (o.trans u) p v x g.2 o).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [← m,sq_abs];linarith)
end
end Explicit.Perron
