import Explicit.SlopeLine
namespace Explicit.Mark.RampData
open Real Smoothing LargeGaps
noncomputable section
variable {H : ℕ} (r : RampData) (h : 10000 ≤ H) (l : 1940400 ≤ log H)

include h l in
theorem rate :
    1+(4*↑(1000*H:ℕ)+10^97*↑(1000*H:ℕ)) ≤ (H:ℝ)^10 := by
  have a : (10000:ℝ) ≤ H := by exact_mod_cast h
  have b : (10:ℝ)^101 ≤ H := by
    rw [← log_le_log_iff (by positivity) (by linarith : (0:ℝ) < H),log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ H) (by decide : 2 ≤ 10))
  push_cast
  linarith only [a,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) H)]

def controlled : Controlled H where
  f := r.line (1000*H)
  compact := compact_unit (r.line_support (by omega : 0 < 1000*H))
  smooth := r.line_diff (by omega)
  support := r.line_support (by omega)
  bounds n u _ m := (r.line_cost (by omega) u m).trans
    (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (rate h l) _)
      (by positivity) (by positivity))

theorem controlled_value {x : ℝ} (u : 0 ≤ x) :
    weightedValue (embed (r.controlled h l).toSmoothLine) x =
      (r.normalized (1000*H) x:ℂ) := by
  change Complex.exp (-(x:ℂ))*Complex.ofReal (r.line (1000*H) x) = _
  rw [line,step_flat zero_lt_one (by omega : 0 < 1000*H) (by linarith : -x ≤ 0),
    one_mul,Complex.ofReal_mul,Complex.ofReal_exp,← mul_assoc,← Complex.exp_add,
    neg_add_cancel,Complex.exp_zero,one_mul]
end
end Explicit.Mark.RampData
