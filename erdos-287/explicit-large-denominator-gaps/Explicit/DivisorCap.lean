import Explicit.DivisorLocal
namespace Explicit
open Real Finset Products
noncomputable section
variable {n H M : ℕ}
theorem divisor_cap (h : 10000 ≤ H) (l : 1940400 ≤ log H) (m : onset H ≤ M)
    (v : n ≤ scale M ^ 20) :
    (n.divisors.card:ℝ) ≤ (scale M:ℝ)^(1/10^16:ℝ) := by
  by_cases a : n = 0
  · simp only [a,Nat.divisors_zero,card_empty,Nat.cast_zero]; positivity
  have y := Design.log_ten h m
  have b := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero a) : (0:ℝ) < n)
    (Nat.cast_le.mpr v)
  rw [Nat.cast_pow,log_pow] at b
  norm_num at b
  have j := omega_split (L := 2*log (scale M)) (by linarith) (Nat.pos_of_ne_zero a) (by linarith)
  have t : (10:ℝ)^80 ≤ log (2*log (scale M)) := by
    have g : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    exact (le_mul_of_one_le_right (by positivity) g).trans ((loglog_room h l m).trans
      (log_le_log (by linarith) (by linarith)))
  have u : 0 < n.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,a⟩⟩
  rw [← log_le_log_iff (by positivity) (by have := Distribution.scale_pos h m; positivity),
    log_rpow (Distribution.scale_pos h m)]
  linarith only [divisor_log (Nat.pos_of_ne_zero a),b,j,y,
    mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) n.primeFactors.card)]
end
end Explicit
