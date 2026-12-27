import Explicit.FrequencyScale
namespace Explicit
open Real
variable {H : ℕ} {L C : ℝ}

theorem high_room (a : 10 ≤ L) (h : 0 < H) (c : L⁻¹^(2*H) ≤ C) :
    (2*L)^(6*H) ≤ C * L^(-(3/8):ℝ) * L^(16*H) ∧
    1 ≤ L^(-(3/8):ℝ)*L^(16*H) := by
  have p : 1 ≤ L := by linarith
  have b : 0 < L := by linarith
  have g : L⁻¹ ≤ L^(-(3/8):ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le p (by norm_num)
  constructor
  · calc
      _ ≤ (L^2)^(6*H) := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      _ ≤ L^(14*H-1) := by rw [← pow_mul];exact pow_le_pow_right₀ p (by omega)
      _ = L⁻¹^(2*H)*L⁻¹*L^(16*H) := by
        rw [← pow_succ,inv_pow,inv_mul_eq_div,eq_div_iff (pow_ne_zero _ b.ne'),← pow_add]
        congr 1;omega
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul c g (by positivity)
        (le_trans (by positivity) c)) (by positivity)
  · have t := pow_le_pow_right₀ p (by omega : 1 ≤ 16*H)
    rw [pow_one] at t
    exact (inv_mul_cancel₀ b.ne').symm.le.trans (mul_le_mul g t b.le (by positivity))
end Explicit
