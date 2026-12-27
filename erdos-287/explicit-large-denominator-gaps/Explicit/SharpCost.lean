import Explicit.TaperCost
namespace Explicit.Perron.Scope
open Real Distribution
noncomputable section
variable {B X : ℝ} (s : Scope B X)
include s

theorem BX : B ≤ X := by nlinarith [s.big,s.low]

theorem sizes : 20000*X ≤ exp (B/8) ∧ 3*10^14*B^2 ≤ exp (B/8) := by
  have a : 1 ≤ B := by linarith [s.big]
  have h : B^3 ≤ B^4 := pow_le_pow_right₀ a (by decide)
  have i : B^2 ≤ B^4 := pow_le_pow_right₀ a (by decide)
  constructor <;> linarith [s.poly,s.upper,sq_nonneg B]

theorem truncation :
    exp (X-7*B/4)/exp (-B) + (2*exp X*exp (-B)+1)*(X+2) + 1 ≤ exp (X-B/2) := by
  have g : 1 ≤ exp (X-B) := one_le_exp_iff.mpr (sub_nonneg.mpr s.BX)
  have a : 1 ≤ exp (X-3*B/4) :=
    one_le_exp_iff.mpr (by linarith [s.BX,s.pos])
  have e : X+2 ≤ exp (B/8) := by linarith [s.sizes.1,s.Xbig]
  have w : (2*exp X*exp (-B)+1)*(X+2) ≤ 3*exp (X-3*B/4) := by
    rw [mul_assoc,← exp_add,← sub_eq_add_neg]
    refine (mul_le_mul (by linarith : 2*exp (X-B)+1 ≤ 3*exp (X-B)) e
      (by linarith [s.Xbig]) (by positivity)).trans ?_
    rw [mul_assoc,← exp_add]
    gcongr
    linarith [s.pos]
  have c : 5*exp (X-3*B/4) ≤ exp (X-B/2) := by
    rw [show X-B/2 = B/4+(X-3*B/4) by ring,exp_add (B/4)]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (B/4),s.big]) (exp_pos _).le
  rw [← exp_sub,show X-7*B/4- -B = X-3*B/4 by ring]
  linarith only [w,a,c]

theorem sharp {a : ℕ → ℂ} (h : a 0 = 0) (g : ∀ n, ‖a n‖ ≤ log n + 1)
    (v : ‖weighted a (exp (-B)) X‖ ≤ exp (X-7*B/4)) :
    ‖segment a X‖ + 1 ≤ exp (X-B/2) := by
  have t := taper_error h (exp_pos _) s.tiny s.Xbig g
  exact (add_le_add_left (t.trans (add_le_add_left
    (div_le_div_of_nonneg_right v (exp_pos _).le) _)) _).trans s.truncation
end
end Explicit.Perron.Scope
