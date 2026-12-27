import Explicit.RayCone
namespace Explicit.Lattice.Rays
open Finset
noncomputable section
variable {x v : Point}

theorem sorted_value (h : margin x ≤ 0) (k : imbalance x ≤ 0) :
    value stationary x =
      value (middle a b c*along (b-a)*along (c-a)*along (a+d)) x+
      value (along a^2*along b^2*along c^2*along d) x := by
  rw [expansion,value_add,value_add,value_add,value_add,
    off_tip h,off_b k,off_c k,zero_add,add_zero,add_zero]

theorem value_one (x : Point) : value 1 x = if x = 0 then 1 else 0 := rfl
theorem value_ray (v : Point) (P : Op) (x : Point) :
    value (ray v*P) x = value P (x-v) := rfl

theorem value_sum (p : 0 < grade v) (P : Op) (n : ℕ) (x : Point)
    (h : ∀ k : ℕ, n ≤ k → value P (x-k • v) = 0) :
    value (along v*P) x = ∑ k ∈ range n, value P (x-k • v) := by
  induction n generalizing x with
  | zero =>
    rw [sum_range_zero]
    exact along_induction p (act P atom) _ (fun k => h _ (Nat.zero_le k))
  | succ n ih =>
    have u : value (along v*P) x = value P x+value (along v*P) (x-v) :=
      along_step p (act P atom) x
    rw [u,ih,sum_range_succ',zero_smul,sub_zero,add_comm]
    · simp only [succ_nsmul',sub_sub]
    · intro k t
      rw [sub_sub,← succ_nsmul']
      exact h _ (by omega)

theorem value_single (p : 0 < grade v) (P : Op) (n : ℕ) (x : Point)
    (h : ∀ k : ℕ, k ≠ n → value P (x-k • v) = 0) :
    value (along v*P) x = value P (x-n • v) := by
  rw [value_sum p P (n+1) x (fun k l => h k (by omega))]
  exact sum_eq_single_of_mem n (mem_range.mpr (by omega)) (fun k _ => h k)

theorem value_unique {P : Op} (p : 0 < grade v) (x : Point) (j : ℤ)
    (h : ∀ k : ℕ, (k:ℤ) ≠ j → value P (x-k • v) = 0) :
    value (along v*P) x = if 0 ≤ j then value P (x-j.toNat • v) else 0 := by
  split
  · exact value_single p P _ x (fun k t => h k (by omega))
  · exact along_induction p (act P atom) _ (fun k => h k (by omega))
end
end Explicit.Lattice.Rays
