import Explicit.ShiftLinear
namespace Explicit
open Real
theorem erase_scalar {U V P : ℂ} {s t x q H L E : ℝ}
    (a : ‖U⁻¹‖ ≤ 2) (b : ‖U⁻¹-1‖ ≤ 2*(6*H/q))
    (c : ‖V-P‖ ≤ 2*E*L^(-(3/8):ℝ)) (d : x*‖P‖ ≤ E)
    (l : 10 ≤ L) (p : 0 < q) (h : 0 ≤ H) (e : 0 ≤ E)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (u : s ≤ 2) (v : t ≤ 2)
    (w : s ≤ 2*(L⁻¹*x)*q) :
    s*t*‖V/U-P‖ ≤ (16+48*H)*E*L^(-(3/8):ℝ) := by
  have lp : 0 < L := by linarith
  have g : L⁻¹ ≤ L^(-(3/8):ℝ) := by
    rw [← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [show V/U-P = (V-P)*U⁻¹ + P*(U⁻¹-1) by rw [div_eq_mul_inv]; ring]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hs ht)).trans ?_
  rw [norm_mul,norm_mul,mul_add,add_mul,add_mul]
  apply add_le_add
  · exact (mul_le_mul (mul_le_mul u v ht (by norm_num))
      (mul_le_mul c a (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)).trans_eq
        (by ring)
  · refine (mul_le_mul (mul_le_mul w v ht (hs.trans w))
      (mul_le_mul_of_nonneg_left b (norm_nonneg _)) (by positivity)
        (mul_nonneg (hs.trans w) (by norm_num))).trans ?_
    calc
      _ = 48*H*(x*‖P‖)*L⁻¹ := by field_simp; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left d (by positivity)) g
        (by positivity) (by positivity)
end Explicit
