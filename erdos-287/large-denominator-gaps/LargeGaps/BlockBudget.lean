import LargeGaps.Compress
namespace LargeGaps

theorem block_budget {P Z M X Y A R N : ℝ} (pp : 0 < P) (zp : 1 ≤ Z)
    (mp : 0 < M) (xp : 0 < X) (yp : 0 < Y) (ap : 0 < A) (rp : 0 < R)
    (m : M ≤ P^2) (x : X ≤ P/Z) (y : Y ≤ P/Z) (a : R*A ≤ N/Z) :
    R*M^3*X^3*Y^2*(M+Y^2)*(M*(A/(M*X*Y))+X) ≤
    2*(P^11*N+R*P^14)/Z^4 := by
  have z : 0 < Z := by linarith
  have np : 0 < N := pos_of_mul_pos_left (show 0 < N*Z⁻¹ by
    rw [← div_eq_mul_inv]; exact (mul_pos rp ap).trans_le a) (by positivity)
  have y' := y.trans (div_le_self pp.le zp)
  calc
    _ = M^3*X^2*Y*(M+Y^2)*(R*A+R*X^2*Y) := by field_simp
    _ ≤ (P^2)^3*(P/Z)^2*(P/Z)*(P^2+P^2)*(N/Z+R*(P/Z)^2*(P/Z)) := by
      have u := pow_le_pow_left₀ yp.le y' 2
      gcongr
    _ = 2*(P^11*N+R*P^14/Z^2)/Z^4 := by field_simp; ring
    _ ≤ _ := by
      have e : R*P^14/Z^2 ≤ R*P^14 := div_le_self (by positivity) (one_le_pow₀ zp)
      gcongr
end LargeGaps
