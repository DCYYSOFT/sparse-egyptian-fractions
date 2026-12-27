import Explicit.ZetaPole
namespace Explicit
open LargeGaps

theorem near_ratio {a b c : ℂ} {u : ℝ} (h : u ≤ 1/100)
    (x : ‖a-1‖ ≤ 3*u) (y : ‖b-1‖ ≤ 3*u) (z : ‖c-1‖ ≤ 6*u) :
    ‖c/(a*b)-1‖ ≤ 30*u := by
  have p : 0 ≤ u := by linarith [norm_nonneg (a-1)]
  have m : ‖b‖ ≤ 2 := by
    have t := norm_sub_norm_le b 1
    rw [norm_one] at t
    linarith
  have n : ‖a*b-1‖ ≤ 9*u := by
    rw [show a*b-1 = (a-1)*b + (b-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    linarith [mul_le_mul x m (norm_nonneg b) (by positivity)]
  have l : 1/2 ≤ ‖a*b‖ := by
    have t := norm_sub_norm_le 1 (a*b)
    rw [norm_one,norm_sub_rev] at t
    linarith
  have t : 0 < ‖a*b‖ := by linarith
  rw [div_sub_one (norm_pos_iff.mp t),norm_div,div_le_iff₀ t]
  rw [show c-a*b = (c-1)-(a*b-1) by ring]
  refine (norm_sub_le _ _).trans ?_
  nlinarith

theorem pair_error {x y : ℂ} {t u : ℝ} (p : 0 < x.re) (q : 0 < y.re)
    (v : 0 < t) (h : u ≤ 1/100) (a : t*‖x‖ ≤ u) (b : t*‖y‖ ≤ u) :
    ‖zetaPair x y t / (x*y/(x+y))-1‖ ≤ 30*u := by
  have c : t*‖x+y‖ ≤ 2*u := by
    linarith [mul_le_mul_of_nonneg_left (norm_add_le x y) v.le]
  have e : 0 < (x+y).re := by rw [Complex.add_re];linarith
  rw [show zetaPair x y t / (x*y/(x+y)) =
    (pole (x+y) t*(x+y))/((pole x t*x)*(pole y t*y)) by
      simp only [zetaPair,div_eq_mul_inv,mul_inv_rev,inv_inv];ring]
  exact near_ratio h (by linarith [pole_error p v (by linarith)])
    (by linarith [pole_error q v (by linarith)]) (by linarith [pole_error e v (by linarith)])
end Explicit
