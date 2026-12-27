import Explicit.ForbiddenSum
import Explicit.WaveChange
namespace Explicit.Design
open LargeGaps Finset Real
noncomputable section
variable {k H p : ℕ} (D : Design k H p) {x y : ℂ} {t w : ℝ}
def adjustment (x y : ℂ) (t : ℝ) := ∏ q ∈ D.forbidden.primeFactors,
  (1+Local.shift (1/q) (pWave q x t) (pWave q y t))

theorem adjustment_bound (a : 0 ≤ t) (v : 0 ≤ w) (hx : 0 ≤ x.re) (hy : 0 ≤ y.re)
    (z : t*‖x‖ ≤ w) (l : 16*w*((H:ℝ)^5+1) ≤ 1/2) :
    ‖D.adjustment x y t - 1‖ ≤ 32*w*((H:ℝ)^5+1) := by
  let f (q : ℕ) := Local.shift (1/q) (pWave q x t) (pWave q y t)
  have h (q) (m : q ∈ D.forbidden.primeFactors) : ‖f q‖ ≤ 16*w*primeTax q := by
    have r := Nat.prime_of_mem_primeFactors m
    have b := above_half (w := 0) ⟨q,r,r.pos⟩
    have u := pWave_bound r.pos hx a
    have g := pWave_bound r.pos hy a
    have c : ‖1-pWave q y t‖ ≤ 2 := by linarith [norm_sub_le (1:ℂ) (pWave q y t),norm_one (α := ℂ)]
    refine (Local.shift_bound (by positivity) b u g).trans ?_
    have j := mul_le_mul_of_nonneg_left (Local.wave_dist r.pos hx a z)
      (show 0 ≤ 4*(1/(q:ℝ)) by positivity)
    refine (mul_le_mul j c (norm_nonneg _) ((by positivity : 0 ≤ 4*(1/(q:ℝ))*‖1-pWave q x t‖).trans j)).trans ?_
    unfold primeTax
    exact le_of_eq (by ring)
  have g := sum_le_sum h
  rw [← mul_sum] at g
  have b := g.trans (mul_le_mul_of_nonneg_left D.forbidden_tax (by positivity))
  exact (product_linear _ f (b.trans l)).1.trans (by linarith)
end
end Explicit.Design
