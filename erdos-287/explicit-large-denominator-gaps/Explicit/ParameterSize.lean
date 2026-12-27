import Explicit.RawSize
namespace Explicit.Sieve
open Real Geometry
variable {H k : ℕ}
theorem K_ten (h : 10000 ≤ H) : 10000000 ≤ K H := by exact_mod_cast K_lower h
theorem box_power (h : 10000 ≤ H) :
    (2*K H)^(5*H^2) ≤ H^(275*H^3) := by
  have q : 0 < H := by omega
  have t : 2*K H ≤ H^(55*H) := by
    refine (Nat.mul_le_mul_right _ (show 2 ≤ H by omega)).trans ?_
    unfold K
    rw [← pow_succ']
    exact Nat.pow_le_pow_right q (by omega)
  refine (Nat.pow_le_pow_left t _).trans_eq ?_
  rw [← pow_mul]
  congr 1
  ring

theorem exp_bound (h : 10000 ≤ H) :
    (↑((2*K H)^(5*H^2):ℕ):ℝ) < exp ((H:ℝ)^5) := by
  refine (Nat.cast_le.mpr (box_power h)).trans_lt ?_
  rw [Nat.cast_pow]
  have hr : (10000:ℝ) ≤ H := by exact_mod_cast h
  have p : (0:ℝ) < H := by linarith
  rw [← log_lt_iff_lt_exp (by positivity),log_pow]
  push_cast
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p)
    (by positivity : 0 ≤ 275*(H:ℝ)^3)
  nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (H:ℝ)^4 by positivity),
    show 0 < (H:ℝ)^4 by positivity,show 0 < (H:ℝ)^3 by positivity]

theorem width_bound (h : 10000 ≤ H) (m : 26*k = H) (S : Placement k (K H)) :
    40000000*K H*globalProduct S.D ≤ (2*K H)^(5*H^2) := by
  have t := K_ten h
  have b : 40000000*K H ≤ (2*K H)^2 := by nlinarith
  refine (Nat.mul_le_mul b S.total_bound).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have kp : 1 ≤ k := by omega
  rw [← m]
  nlinarith
end Explicit.Sieve
