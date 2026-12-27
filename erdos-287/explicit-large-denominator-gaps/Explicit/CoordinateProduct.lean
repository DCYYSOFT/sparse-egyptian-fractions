import Explicit.CoordinateError
namespace Explicit.Design
open LargeGaps Finset MeasureTheory
noncomputable section
variable {ι : Type*} [Fintype ι] {k H p : ℕ} (D : Design k H p)
variable {t w : ℝ} (x y : ι → ℂ)

theorem coord_product (m : Fintype.card ι ≤ H) (a : 0 < t) (v : 0 ≤ w)
    (hx : ∀ i, 1 ≤ (x i).re) (hy : ∀ i, 1 ≤ (y i).re)
    (r : ∀ i, t*‖x i‖ ≤ w) (s : ∀ i, t*‖y i‖ ≤ w)
    (l : 256*(H:ℝ)^6*w ≤ 1/2) :
    ‖(∏ i, D.coordRatio (x i) (y i) t)-1‖ ≤ 512*(H:ℝ)^6*w := by
  have b : (1:ℝ) ≤ H := by exact_mod_cast D.dim_pos
  have c : 128*w*((H:ℝ)^5+1) ≤ 256*w*(H:ℝ)^5 := by
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ b (n := 5)) v]
  have e : 128*w*((H:ℝ)^5+1) ≤ 1/2 := by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b (show 5 ≤ 6 by decide)) v]
  let f (i : ι) := D.coordRatio (x i) (y i) t - 1
  have g : ∑ i, ‖f i‖ ≤ 256*(H:ℝ)^6*w := by
    refine (sum_le_sum fun i _ => (D.coord_error a v (zero_lt_one.trans_le (hx i))
      (zero_lt_one.trans_le (hy i)) (r i) (s i) e).trans c).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m)
      (by positivity : 0 ≤ 256*w*(H:ℝ)^5)]
  have z := (product_linear _ f (g.trans l)).1
  simp only [f,add_sub_cancel] at z
  unfold f at g
  linarith
end
end Explicit.Design
