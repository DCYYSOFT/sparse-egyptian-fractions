import Explicit.Curvature
namespace Explicit.Lattice.Rays
open Finset Mark
noncomputable section
variable {j m : ℕ} {s : ℝ}

theorem knot_nat (i k : ℕ) : knot i k = ((i-k:ℕ):ℝ) := by
  rw [knot,hinge,show ((i:ℤ)-1+1-k).toNat = i-k by omega]

theorem weighted_partial (j m : ℕ) (s : ℝ) (k n : ℕ) :
    ∑ i ∈ range n, curvature j m s i*knot (↑(i+1:ℕ)) k =
      m*(profile j m s k-profile j m s (max n k))-slope j m s n*knot n k := by
  induction n with
  | zero => simp [knot,hinge]
  | succ n ih =>
    rw [sum_range_succ,ih,curvature,knot_nat,knot_nat]
    by_cases e : n < k
    · rw [max_eq_right e.le,max_eq_right e,Nat.sub_eq_zero_of_le e.le,
        Nat.sub_eq_zero_of_le e]
      simp
    · rw [max_eq_left (by omega : k ≤ n),max_eq_left (by omega : k ≤ n+1),
        Nat.cast_sub (by omega : k ≤ n+1),Nat.cast_sub (by omega : k ≤ n),Nat.cast_add_one]
      unfold slope
      ring

theorem weighted_profile (q : 0 < m) (h : eps < s) (u : s ≤ 1) (j k : ℕ) :
    ∑ i ∈ range m, curvature j m s i*knot (↑(i+1:ℕ)) k = m*profile j m s k := by
  have e : s*m ≤ (m:ℝ) := by simpa using mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) m)
  have v : profile j m s (max m k) = 0 :=
    ramp_empty h ((le_div_iff₀ (Nat.cast_pos.mpr q)).mpr
      (e.trans (Nat.cast_le.mpr (le_max_left m k))))
  rw [weighted_partial,v,slope_zero q h e,zero_mul,sub_zero,sub_zero]

end
end Explicit.Lattice.Rays
