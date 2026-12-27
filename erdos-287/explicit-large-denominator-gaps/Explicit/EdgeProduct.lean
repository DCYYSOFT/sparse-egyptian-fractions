import Explicit.Outputs
namespace Explicit.Geometry

theorem product_identity {u v U G D P F : ℕ} (h : G ∣ v) (d : D ∣ P)
    (g : G*D = u-v) (p : P*F = u*U+1) :
    (v/G*(P/D))*F*(u-v) = v*(u*U+1) := by
  rw [← g,← p]
  calc
    _ = (v/G*G)*(P/D*D)*F := by ring
    _ = _ := by rw [Nat.div_mul_cancel h,Nat.div_mul_cancel d,mul_assoc]

theorem product_identity' {u v U G D P F : ℕ} (h : G ∣ u) (d : D ∣ P)
    (g : G*D = u-v) (p : P*F = v*U+1) :
    (u/G*(P/D))*F*(u-v) = u*(v*U+1) := by
  rw [← g,← p]
  calc
    _ = (u/G*G)*(P/D*D)*F := by ring
    _ = _ := by rw [Nat.div_mul_cancel h,Nat.div_mul_cancel d,mul_assoc]

theorem product_bound {u G D P K m : ℕ} (h : u ≤ 2*K) (q : P/D ≤ (2*K)^m) :
    u/G*(P/D) ≤ (2*K)^(m+1) := by
  rw [pow_succ',Nat.mul_comm _ ((2*K)^m),mul_comm]
  exact Nat.mul_le_mul q ((Nat.div_le_self _ _).trans h)

theorem parameter_range {K P N n r : ℕ} (a : 0 < K) (b : 0 < P) (c : r < P)
    (h : 40000000 * K * P ≤ N)
    (lo : 1.000000025 * N / ((K:ℝ)*P) < n)
    (hi : (n:ℝ) ≤ 1.00000005 * N / ((K:ℝ)*P)) :
    N < K*(P*n+r) ∧ (K:ℝ)*(↑(P*n+r):ℝ) ≤ 1.000000075*N := by
  have p : (0:ℝ) < K*P := by positivity
  have l := (div_lt_iff₀ p).mp lo
  have u := (le_div_iff₀ p).mp hi
  have t : (40000000:ℝ) * K * P ≤ N := by exact_mod_cast h
  have v : (K:ℝ)*r ≤ K*P := by exact_mod_cast Nat.mul_le_mul_left K c.le
  constructor
  · have f : (N:ℝ) < K*(P*n+r:ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) N,show (0:ℝ) ≤ K*r by positivity]
    exact_mod_cast f
  · push_cast
    linarith
end Explicit.Geometry
