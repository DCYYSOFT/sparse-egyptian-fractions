import Explicit.Window
namespace Explicit.Geometry
open LargeGaps

theorem image_window {k l U A B K N : ℕ} {x y : Vertex} (p : 0 < K)
    (e : linked x y) (lt : x.val < y.val) (hx : near x ((k:ℝ)/K)) (hy : near y ((l:ℝ)/K))
    (hN : 120000000 ≤ N) (lo : N < K*U) (hi : (K:ℝ)*U ≤ 1.000000075*N)
    (a : A*(k-l) = l*(k*U+1)) (b : B*(k-l) = k*(l*U+1)) :
    N ≤ A ∧ B = A+1 ∧ (B:ℝ) ≤ 2.716 * N := by
  obtain ⟨pl,r,c,d,f⟩ := gap_bounds p e lt hx hy
  have g := adjacent_values r a b
  have t := scaled_value (K := K) pl r b
  have m : (120000000:ℝ) ≤ N := by exact_mod_cast hN
  have n : (N:ℝ) < K*U := by exact_mod_cast lo
  have u : (N:ℝ) < B := by
    linarith [mul_le_mul_of_nonneg_left d.le (Nat.cast_nonneg (α := ℝ) B),
      show 0 ≤ (K:ℝ)/l by positivity]
  refine ⟨by have v : N < B := by exact_mod_cast u
             omega,g,?_⟩
  linarith [mul_le_mul_of_nonneg_left c.le (Nat.cast_nonneg (α := ℝ) B)]

theorem factor {N C t p : ℕ} (hc : 0 < C) (m : t ≤ C) (q : p.Prime)
    (h : N ≤ t*p) : HasFactor N C (t*p) := by
  refine ⟨p,q,dvd_mul_left _ _,?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast h.trans ((Nat.mul_le_mul_right p m).trans_eq (mul_comm C p))

theorem pair {k l U t s p q K N C : ℕ} {x y : Vertex} (pk : 0 < K)
    (e : linked x y) (lt : x.val < y.val) (hx : near x ((k:ℝ)/K)) (hy : near y ((l:ℝ)/K))
    (hN : 120000000 ≤ N) (lo : N < K*U) (hi : (K:ℝ)*U ≤ 1.000000075*N)
    (a : t*p*(k-l) = l*(k*U+1)) (b : s*q*(k-l) = k*(l*U+1))
    (hc : 0 < C) (mt : t ≤ C) (ms : s ≤ C) (hp : p.Prime) (hq : q.Prime) :
    Adjacent N C := by
  obtain ⟨h,g,w⟩ := image_window pk e lt hx hy hN lo hi a b
  refine ⟨t*p,h,?_,factor hc mt hp h,?_⟩
  · rw [g,Nat.cast_add,Nat.cast_one] at w
    exact w
  · rw [← g]
    exact factor hc ms hq (by omega)
end Explicit.Geometry
