import Explicit.PsiCentered
namespace Explicit.Perron
open Real Distribution
noncomputable section
variable {N : ℕ} {X : ℝ}

theorem centered_bound (s : Scope (Y N) X) (d : Corridor (Y N) (shift N) regularZeta)
    (z : ℂ) (b : left (Y N) ≤ z.re) (c : z.re ≤ right X) (t : |z.im| ≤ exp (3*Y N)) :
    DifferentiableAt ℂ centeredF z ∧ ‖centeredF z‖ ≤ exp (4*Y N) := by
  obtain ⟨_,i,j⟩ := d.rect b (c.trans s.R2) t
  have r : 1/8 < z.re := by linarith [s.L]
  constructor
  · have g := transform_diff (by unfold fraction;fun_prop) fraction_le (show z ∈ half from r)
    exact (i.neg.sub_const 1).add (differentiableAt_id.mul g)
  · unfold centeredF
    have y : 1 ≤ exp (3*Y N) := one_le_exp_iff.mpr (by linarith [s.pos])
    have a : ‖z‖ ≤ 2+exp (3*Y N) := by
      have g := norm_add_le (z.re:ℂ) ((z.im:ℂ)*Complex.I)
      rw [Complex.re_add_im] at g
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < z.re)] at g
      linarith [s.R2]
    have w := j.trans (s.sizes.2.trans (exp_le_exp.mpr (by linarith [s.pos] : Y N/8 ≤ 3*Y N)))
    have l : 30*exp (3*Y N) ≤ exp (4*Y N) := by
      rw [show 4*Y N = Y N + 3*Y N by ring,exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (Y N),s.big]) (exp_pos _).le
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_neg,norm_one,norm_mul]
    linarith only [l,w,a,y,mul_le_mul_of_nonneg_left (transform_norm fraction_le r) (norm_nonneg z)]

theorem psi_zeta (s : Scope (Y N) X) (d : Corridor (Y N) (shift N) regularZeta) :
    ‖segment centered X‖ + 1 ≤ exp (X-Y N/2) :=
  s.apply_series centered_small centered_series (centered_bound s d)
end
end Explicit.Perron
