import Explicit.Triple
namespace Explicit.Distribution
open Complex LargeGaps
open scoped ComplexConjugate
noncomputable section
variable {σ : ℝ}

theorem cross_positive (h : 1 < σ) (x y : PrimitiveChar)
    [NeZero x.q] [NeZero y.q] [NeZero (x.q*y.q)] (r : y.χ^2 = 1) :
    0 ≤ poleSignal σ 0 + signal σ 0 x.χ + signal σ 0 y.χ + signal σ 0 (x.cross y) := by
  apply HasSum.nonneg _ ((((pole_sum h 0).add (signal_sum h 0 x.χ)).add
    (signal_sum h 0 y.χ)).add (signal_sum h 0 (x.cross y)))
  intro n
  simp only [show twist 0 n = 1 by simp [twist],one_re,mul_one,x.cross_val]
  have t : (y.val n).im = 0 := by
    unfold PrimitiveChar.val
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr r n with a|a|a <;> simp [a]
  have e (z : PrimitiveChar) : 0 ≤ 1+(z.val n).re := by
    linarith [(abs_le.mp ((abs_re_le_norm _).trans (z.bound n))).1]
  rw [mul_re,conj_re,conj_im,t]
  change 0 ≤ scaleTerm σ n + scaleTerm σ n * (x.val n).re +
    scaleTerm σ n * (y.val n).re + _
  convert mul_nonneg (scaleTerm_nn σ n) (mul_nonneg (e x) (e y)) using 1
  ring

theorem phase_recip (x t : ℝ) :
    (1/atHeight x t).re = x/(x^2+t^2) := by
  rw [one_div,inv_re,Complex.normSq_apply,axis_height,im_height,sq,sq]
theorem sub_height (σ t β u : ℝ) :
    atHeight σ t - atHeight β u = atHeight (σ-β) (t-u) := by
  apply Complex.ext <;> simp

theorem right_signal {B α t : ℝ} (l : 1000 ≤ B) (p : 0 < α) (j : α ≤ 1/10)
    (g : |t| ≤ 4*Real.exp (4*B)) :
    poleSignal (1+α) t ≤ α/(α^2+t^2) + 15000*B := by
  let z := atHeight (1+α) t
  have a : 1 < z.re := by simp [z,p]
  have e : z ≠ 1 := by intro w;rw [w,one_re] at a;exact lt_irrefl _ a
  have u : dist z (atHeight 2 t) ≤ 11/10 := by
    rw [height_distance,abs_le];constructor <;> linarith
  have c := (zeta_disc (height_center l g)).upper u a
  rw [regular_log e (riemannZeta_ne_zero_of_one_le_re a.le),add_re,
    show z-1 = atHeight α t by apply Complex.ext <;> simp [z],phase_recip] at c
  unfold poleSignal
  unfold z at c
  linarith
end
end Explicit.Distribution
