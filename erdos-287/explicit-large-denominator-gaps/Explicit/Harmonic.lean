import Explicit.PartialSum
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Explicit.Sieve
open Real
theorem four_bound : log 4 ≤ 1.387 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith [log_two_lt_d9]

theorem small_harmonic {H : ℕ} (m : 2 ≤ H) (h : 1000 ≤ log H) :
    recip H (H^4) ≤ 1.93 := by
  have n : H ≤ H^4 := Nat.le_self_pow (by decide) _
  have a := reciprocal_interval m n
  rw [Nat.cast_pow,log_pow,log_mul (by norm_num) (by linarith),add_sub_cancel_right] at a
  push_cast at a
  have b : 1/log H ≤ 0.001 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine a.trans ?_
  have u := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have p : 0 < log H := by linarith
  exact (mul_le_mul four_bound (add_le_add four_bound b) (by positivity) (by norm_num)).trans
    (by norm_num)
end Explicit.Sieve
