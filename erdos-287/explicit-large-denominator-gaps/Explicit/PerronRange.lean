import Explicit.MoveLine
namespace Explicit.Perron
open Real Distribution
noncomputable section
variable {H M : ℕ} {B X : ℝ}

def left (B : ℝ) := 1-1/(10^10*B)/2
def right (X : ℝ) := 1+1/X
structure Scope (B X : ℝ) : Prop where
  big : 10^100 ≤ B
  lower : B^3/(2*10^70) ≤ X
  upper : X ≤ 2*B^3

theorem Y_cube (N : ℕ) : (Y N)^3 = log N := by
  rw [Y,← rpow_mul_natCast (log_natCast_nonneg _)]
  norm_num

set_option maxRecDepth 8192 in
theorem Y_large (h : 10000 ≤ H) (m : onset H ≤ M) : 10^100 ≤ Y (scale M) := by
  have a : (10:ℝ) ≤ H := by exact_mod_cast (show 10 ≤ H by omega)
  have b : (10:ℝ)^(100*3) ≤ (Y (scale M))^3 := by
    rw [Y_cube]
    exact (pow_le_pow_left₀ (by norm_num) a _).trans
      ((pow_le_pow_right₀ (by linarith) (by nlinarith : 100*3 ≤ 9999*H^2)).trans (onset_power h m))
  rw [pow_mul] at b
  exact le_of_not_gt fun t => b.not_gt (pow_lt_pow_left₀ t
    (show 0 ≤ Y (scale M) by unfold Y;exact rpow_nonneg (log_natCast_nonneg _) _) (by decide))

namespace Scope
variable (s : Scope B X)
include s

theorem pos : 0 < B := lt_of_lt_of_le (by norm_num) s.big
theorem low : 2*10^11*B^2 ≤ X := by
  refine le_trans ?_ s.lower
  rw [le_div_iff₀ (by norm_num)]
  have w : 4*10^81 ≤ B := (by norm_num : (4:ℝ)*10^81 ≤ 10^100).trans s.big
  linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg B)]
theorem Xbig : 10 ≤ X := by nlinarith [s.low,s.big]
theorem L : 1/2 ≤ left B := by
  unfold left
  have a : 1/(10^10*B) ≤ 1 := (div_le_one (by linarith [s.big])).mpr (by linarith [s.big])
  linarith
theorem L1 : left B ≤ 1 := by have := s.pos;unfold left; exact sub_le_self _ (by positivity)
theorem R : 1 < right X := by have := s.Xbig;unfold right;exact lt_add_of_pos_right _ (by positivity)
theorem R2 : right X ≤ 2 := by
  have := s.Xbig
  unfold right
  linarith [(div_le_one (by linarith : 0 < X)).mpr (show 1 ≤ X by linarith)]
theorem shift_saving : left B*X ≤ X-10*B := by
  have := s.pos
  rw [left,sub_mul,one_mul,sub_le_sub_iff_left,div_mul_eq_mul_div,le_div_iff₀ (by norm_num),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [s.low]
theorem start : right X*X = X+1 := by
  rw [right,add_mul,one_mul,div_mul_cancel₀ _ (by linarith [s.Xbig])]
theorem tiny : exp (-B) ≤ 1/10 := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [s.big,add_one_le_exp B])
end Scope
end
end Explicit.Perron
