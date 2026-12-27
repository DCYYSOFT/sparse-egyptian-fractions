import Explicit.RightSeries
namespace Explicit.Perron.Scope
open Real Distribution
noncomputable section
variable {B X : ℝ} (s : Scope B X)
include s

theorem right_cost : poleSignal (right X) 0 + (riemannZeta (right X)).re ≤ exp (B/2) := by
  have p : 0 < X := by linarith [s.Xbig]
  have t : 0 < 1/X := by positivity
  have a := right_signal (by linarith [s.big] : 1000 ≤ B) t
    (by rw [div_le_iff₀ p];linarith [s.Xbig]) (show |(0:ℝ)| ≤ 4*exp (4*B) by
      rw [abs_zero]; positivity)
  rw [show (1/X)/( (1/X)^2+0^2) = X by norm_num;field_simp] at a
  have h : 1 < (↑(right X):ℂ).re := s.R
  have e := zeta_regular h
  have m := (Complex.re_le_norm _).trans e
  rw [Complex.sub_re,Complex.norm_of_nonneg (by linarith [s.R] : 0 ≤ right X),
    show ((↑(right X):ℂ)-1)⁻¹ = (X:ℂ) by unfold right;push_cast;ring_nf;simp,
    Complex.ofReal_re] at m
  have v := s.R2
  have y := s.sizes.1.trans (exp_le_exp.mpr (by linarith [s.pos] : B/8 ≤ B/2))
  unfold right at m v ⊢
  linarith only [m,v,y,s.BX,a,s.Xbig]

theorem apply_series {a : ℕ → ℂ} {F : ℂ → ℂ} (g : Small a)
    (w : ∀ z : ℂ, 1 < z.re → LSeries a z = F z)
    (d : ∀ z : ℂ, left B ≤ z.re → z.re ≤ right X → |z.im| ≤ exp (3*B) →
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ exp (4*B)) :
    ‖segment a X‖ + 1 ≤ exp (X-B/2) := by
  have e (t : ℝ) : (∑' n, atom a (atHeight (right X) t) n) = F (atHeight (right X) t) := by
    simp_rw [atom_term g.zero]
    exact w _ (by simpa using s.R)
  refine s.sharp g.zero g.bound_log (s.moved (g.summable s.R) e d ?_)
  intro t
  rw [← e]
  have b := g.right_bound (s := atHeight (right X) t) (by simpa using s.R)
  rw [axis_height] at b
  exact b.trans s.right_cost
end
end Explicit.Perron.Scope
