import Explicit.ZeroBox
namespace Explicit.Distribution
open Real Metric Complex
noncomputable section
variable {B α t β : ℝ}

theorem Candidate.twice (g : Candidate B α β t) :
    |2*t| ≤ 4*Real.exp (4*B) := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [g.ordinate]

theorem Candidate.single (g : Candidate B α β t) : |t| ≤ 4*Real.exp (4*B) := by
  linarith [g.ordinate,Real.exp_pos (4*B)]

theorem height_norm (x t : ℝ) : ‖atHeight x t - 1‖ ≤ |x-1| + |t| := by
  rw [show atHeight x t - 1 = (↑(x-1):ℂ) + t*I by unfold atHeight;push_cast;ring]
  simpa only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using norm_add_le (↑(x-1):ℂ) ((t:ℂ)*I)

namespace Box
variable (U : Box B α)
include U

theorem zeta_free (g : Candidate B α β t) : regularZeta (atHeight β t) ≠ 0 := by
  by_cases b : |t| < 10*α
  · apply regular_near
    apply (height_norm _ _).trans
    rw [abs_of_nonpos (by linarith [g.high] : β-1 ≤ 0)]
    linarith [g.low,U.tiny]
  intro v
  have p := U.pos
  have y : 1 < 1+α := by linarith
  have c := (zeta_disc (height_center U.large g.single)).retain (U.candidate_dist g) v
    (U.distance t) (by simpa using y)
  let z := atHeight (1+α) t
  have e : 1 < z.re := by simpa [z] using y
  have a : z ≠ 1 := by intro w;rw [w,one_re] at e;exact lt_irrefl _ e
  have r : α * (1/(z-1)).re ≤ 0.01 := by
    rw [show z-1 = atHeight α t by apply Complex.ext <;> simp [z],
      phase_recip,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have j := pow_le_pow_left₀ (by positivity) (not_lt.mp b) 2
    rw [sq_abs] at j
    nlinarith
  rw [regular_log a (riemannZeta_ne_zero_of_one_le_re e.le),add_re] at c
  have d := U.pole_distant g.twice (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
                                       ;linarith [not_lt.mp b,abs_nonneg t])
  have k := mul_nonneg p.le (phase_triple y t)
  have w := U.pole
  unfold poleSignal at k d w
  unfold z at r
  linarith only [mul_le_mul_of_nonneg_left c p.le,r,d,k,w,U.gain g,U.budget]
end Box
end
end Explicit.Distribution
