import Explicit.Geometry
namespace Explicit.Geometry
open LargeGaps

theorem gap_bounds {K k l : ℕ} {x y : Vertex} (p : 0 < K)
    (e : linked x y) (lt : x.val < y.val)
    (hx : near x ((k:ℝ)/K)) (hy : near y ((l:ℝ)/K)) :
    0 < l ∧ l < k ∧ 1.0000001/2.716 < (K:ℝ)/l - (K:ℝ)/k ∧
      (K:ℝ)/l - (K:ℝ)/k < 1 ∧ (K:ℝ)/l ≤ 3 := by
  have pk : (0:ℝ) < K := by positivity

  have b := (le_div_iff₀ pk).mp (near_bounds hy).1
  have c := (le_div_iff₀ pk).mp (near_bounds hx).1
  have pl : (0:ℝ) < l := by linarith
  have pm : (0:ℝ) < k := by linarith
  have d := reciprocal_edge e lt hx hy
  rw [inv_div,inv_div] at d
  have t : (K:ℝ)/k < (K:ℝ)/l := by linarith [d.1]
  have v : (l:ℝ) < k := (div_lt_div_iff_of_pos_left pk pm pl).mp t
  exact ⟨by exact_mod_cast pl,by exact_mod_cast v,d.1,d.2,(div_le_iff₀ pl).mpr (by linarith)⟩

theorem adjacent_values {k l U A B : ℕ}
    (lt : l < k) (a : A*(k-l) = l*(k*U+1)) (b : B*(k-l) = k*(l*U+1)) :
    B = A + 1 := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt lt)
  rw [b,add_mul,a,one_mul]
  have t : l*(k*U) = k*(l*U) := by ring
  rw [mul_add,mul_add,mul_one,mul_one,t]
  omega

theorem scaled_value {k l U B K : ℕ} (pl : 0 < l) (lt : l < k)
    (b : B*(k-l) = k*(l*U+1)) :
    (B:ℝ)*((K:ℝ)/l - (K:ℝ)/k) = K*U + (K:ℝ)/l := by
  have h : (B:ℝ)*(k-l:ℝ) = (k:ℝ)*(l*U+1) := by
    rw [← Nat.cast_sub lt.le]; exact (show (B:ℝ)*(↑(k-l:ℕ):ℝ) = (k:ℝ)*(l*U+1) by exact_mod_cast b)
  have pk := lt_trans pl lt
  field_simp
  linarith [congrArg (fun x : ℝ => x*K) h]
end Explicit.Geometry
