import Explicit.PrunedIdentity
import Explicit.PoleRatio
namespace Explicit.Design
open LargeGaps Finset MeasureTheory
noncomputable section
variable {k H p : ℕ} (D : Design k H p) {t w : ℝ} {x y : ℂ}

theorem quotient_error {a b : ℂ} {u v : ℝ} (h : ‖a-1‖ ≤ u) (g : ‖b-1‖ ≤ v)
    (p : v ≤ 1/2) : ‖a/b-1‖ ≤ 2*(u+v) := by
  have e : 1/2 ≤ ‖b‖ := by
    have t := norm_sub_norm_le 1 b
    rw [norm_one,norm_sub_rev] at t
    linarith
  have n : 0 < ‖b‖ := by linarith
  rw [div_sub_one (norm_pos_iff.mp n),norm_div,div_le_iff₀ n]
  have m : 0 ≤ u+v := by linarith [norm_nonneg (a-1),norm_nonneg (b-1)]
  rw [show a-b = (a-1)-(b-1) by ring]
  linarith [norm_sub_le (a-1) (b-1),mul_le_mul_of_nonneg_left e m]

def coordRatio (x y : ℂ) (t : ℝ) :=
  (zetaPair x y t / (x*y/(x+y)))/D.adjustment x y t

theorem coord_error (a : 0 < t) (v : 0 ≤ w) (hx : 0 < x.re) (hy : 0 < y.re)
    (r : t*‖x‖ ≤ w) (s : t*‖y‖ ≤ w) (l : 128*w*((H:ℝ)^5+1) ≤ 1/2) :
    ‖D.coordRatio x y t - 1‖ ≤ 128*w*((H:ℝ)^5+1) := by
  have n : 0 ≤ w*(H:ℝ)^5 := by positivity
  have u := pair_error hx hy a (by linarith : w ≤ 1/100) r s
  have g := D.adjustment_bound a.le v hx.le hy.le r (by linarith)
  exact (quotient_error u g (by linarith)).trans (by linarith)

theorem coord_split (a : 0 ≤ t) (hx : 0 < x.re) (hy : 0 < y.re) :
    zetaPair x y t / D.basic x y t =
    D.boost * (x*y/(x+y)) * D.coordRatio x y t := by
  have b : x*y/(x+y) ≠ 0 := div_ne_zero (mul_ne_zero (by rintro rfl;simp at hx)
    (by rintro rfl;simp at hy)) (by
      have z : 0 < (x+y).re := by rw [Complex.add_re];linarith
      exact fun e => by rw [e] at z;simp at z)
  rw [D.basic_adjust a hx.le hy.le,coordRatio,mul_assoc,← mul_div_assoc,
    mul_div_cancel₀ _ b]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
end
end Explicit.Design
