import LargeGaps.Waves
import LargeGaps.Pole
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
namespace LargeGaps
open Filter Finset
open scoped Topology

theorem shifted_gt {x : ℂ} {t : ℝ} (tp : 0 < t) (hp : 0 < x.re) : 1 < (shifted x t).re := by
  rw [shifted,Complex.add_re,Complex.one_re,Complex.re_ofReal_mul]
  exact lt_add_of_pos_right _ (mul_pos tp hp)

theorem shifted_power {p : ℕ} (hp : 0 < p) (x : ℂ) (t : ℝ) :
    (p:ℂ)^(-shifted x t) = ((1/(p:ℝ):ℝ):ℂ)*pWave p x t := by
  rw [shifted,neg_add,← neg_mul,Complex.cpow_add _ _ (by exact_mod_cast hp.ne'),
    Complex.cpow_neg_one,pWave]
  push_cast
  rw [one_div]

theorem extract_zeta {x y : ℂ} {t : ℝ} (tp : 0 < t) (hx : 0 < x.re) (hy : 0 < y.re) :
    HasProd (fun p : Nat.Primes => localZ (1/(p.val:ℝ)) (pWave p.val x t) (pWave p.val y t))
      ((t:ℂ)*zetaPair x y t) := by
  have h := (riemannZeta_eulerProduct_hasProd (shifted_gt (x := x+y) tp
    (by rw [Complex.add_re]; positivity))).div₀
    ((riemannZeta_eulerProduct_hasProd (shifted_gt tp hx)).mul
      (riemannZeta_eulerProduct_hasProd (shifted_gt tp hy)))
    (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re (shifted_gt tp hx))
      (riemannZeta_ne_zero_of_one_lt_re (shifted_gt tp hy)))
  have e : (t:ℂ)*zetaPair x y t = riemannZeta (shifted (x+y) t) /
      (riemannZeta (shifted x t) * riemannZeta (shifted y t)) := by
    have nz := Complex.ofReal_ne_zero.mpr tp.ne'
    unfold zetaPair pole
    rw [← mul_div_assoc,← mul_assoc,show (t:ℂ)*riemannZeta (shifted x t)*
        (t*riemannZeta (shifted y t)) = (t*t:ℂ)*
        (riemannZeta (shifted x t)*riemannZeta (shifted y t)) by ring,
      mul_div_mul_left _ _ (mul_ne_zero nz nz)]
  rw [e]
  refine h.congr_fun (fun p => ?_)
  have hp := p.property.pos
  have eq : pWave p.val (x+y) t = pWave p.val x t*pWave p.val y t := by
    unfold pWave
    rw [mul_add,Complex.cpow_add _ _ (by exact_mod_cast hp.ne')]
  rw [shifted_power hp,shifted_power hp,shifted_power hp,eq,localZ,← mul_inv,
    inv_div_inv]
end LargeGaps
