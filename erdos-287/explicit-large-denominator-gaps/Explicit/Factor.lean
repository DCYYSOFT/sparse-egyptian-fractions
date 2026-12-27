import Explicit.Statement
namespace Explicit
open Real
variable {C N p : ℕ}

theorem factorial_room (c : 0 < C) (n : 0 < N) (h : 12*(C:ℝ)^2 < log N)
    (b : (N:ℝ) / C ≤ p) : (3*C)*(3*C).factorial < p := by
  let B := 3*C
  have bp : 0 < B := by unfold B; positivity
  have q : (0:ℝ) < C := by exact_mod_cast c
  have m : (0:ℝ) < B := by exact_mod_cast bp
  have l : log ((B:ℝ) * (B:ℝ)^B * C) ≤ 12*(C:ℝ)^2 := by
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    have eq : (B:ℝ) = 3*C := by unfold B; push_cast; rfl
    have u := log_le_sub_one_of_pos m
    have v := log_le_sub_one_of_pos q
    have f : (1:ℝ) ≤ C := by exact_mod_cast c
    rw [eq] at u ⊢
    nlinarith [mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ 3*C)]
  have a := (log_lt_log_iff (by positivity) (by positivity)).mp (l.trans_lt h)
  have y := lt_of_lt_of_le a ((div_le_iff₀ q).mp b)
  have z : B*B^B < p := by exact_mod_cast lt_of_mul_lt_mul_right y q.le
  exact lt_of_le_of_lt (Nat.mul_le_mul_left B (Nat.factorial_le_pow B)) z
end Explicit
