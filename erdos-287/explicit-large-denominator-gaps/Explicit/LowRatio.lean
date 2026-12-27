import Explicit.CoordinateProduct
namespace Explicit.Design
open LargeGaps Finset MeasureTheory
noncomputable section
variable {ι : Type*} [Fintype ι] {k H p : ℕ} (D : Design k H p)
variable {t w : ℝ} (x y : ι → ℂ)

def remainder (e t : ℝ) := D.outside x y e t / (Local.constant H D.forbidden:ℂ) *
  ∏ i, D.coordRatio (x i) (y i) t

theorem low_ratio (prime : Bool) (m : Fintype.card ι + prime.toNat = H)
    (a : 0 < t) (v : 0 ≤ w)
    (hx : ∀ i, 1 ≤ (x i).re) (hy : ∀ i, 1 ≤ (y i).re)
    (r : ∀ i, t*‖x i‖ ≤ w) (s : ∀ i, t*‖y i‖ ≤ w)
    (l : 10000*(H:ℝ)^6*w ≤ 1) :
    ‖D.remainder x y (selector prime) t-1‖ ≤ 10000*(H:ℝ)^6*w := by
  have b : (1:ℝ) ≤ H := by exact_mod_cast D.dim_pos
  have c := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (show 2 ≤ 6 by decide)) v
  have d : 0 ≤ (H:ℝ)^6*w := by positivity
  have u := D.outside_bound x y prime m a v (by linarith) hx hy r
  have g := D.coord_product x y (by omega) a v hx hy r s (by linarith)
  let P := ∏ i, D.coordRatio (x i) (y i) t
  let A := D.outside x y (selector prime) t / (Local.constant H D.forbidden:ℂ)
  change ‖P-1‖ ≤ _ at g
  change ‖A-1‖ ≤ _ at u
  have q : ‖P‖ ≤ 2 := by
    have z := norm_sub_norm_le P 1
    rw [norm_one] at z
    linarith
  change ‖A*P-1‖ ≤ _
  rw [show A*P-1 = (A-1)*P+(P-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_left q (norm_nonneg (A-1))]
end
end Explicit.Design
