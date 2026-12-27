import Explicit.BoxRay
namespace Explicit.Lattice.Rays
open Finset
noncomputable section
variable {v : Point}

theorem value_double (p : 0 < grade v) (P : Op) (n : ℕ) (x : Point)
    (h : ∀ k : ℕ, n ≤ k → value P (x-k • v) = 0) :
    value (along v^2*P) x = ∑ k ∈ range n, ((k:ℝ)+1)*value P (x-k • v) := by
  induction n generalizing x with
  | zero =>
    rw [sum_range_zero,pow_two,mul_assoc]
    apply along_induction p
    intro k
    apply along_induction p
    intro l
    rw [sub_sub,← add_smul]
    exact h _ (Nat.zero_le _)
  | succ n ih =>
    have t : value (along v^2*P) x = value (along v*P) x+value (along v^2*P) (x-v) := by
      rw [pow_two,mul_assoc]
      exact along_step p (act (along v*P) atom) x
    rw [t,ih (x-v) (by
      intro k u
      rw [sub_sub,← succ_nsmul']
      exact h _ (by omega)),value_sum p P (n+1) x h,sum_range_succ',sum_range_succ']
    simp only [Nat.cast_zero,zero_add,one_mul,Nat.cast_succ,succ_nsmul',sub_sub]
    rw [add_right_comm,← sum_add_distrib]
    exact congrArg (· + value P (x-0 • v)) (sum_congr rfl fun _ _ => by ring)

def spike (t : ℤ) : ℝ := if t = 0 then 1 else 0
def positive (t : ℤ) := (t.toNat:ℝ)
theorem axial_one : axial 1 spike := by
  intro A B C D
  rw [value_one]
  by_cases h : A = 0 <;> simp [Prod.mk_eq_zero,spike,h]

theorem axial_positive : axial (ray a*along a^2) positive := by
  intro A B C D
  rw [value_ray]
  change value (along a^2) (A-1,B-0,C-0,D-0) = _
  simp only [axis_a,sub_zero,sub_add_cancel,positive]
end
end Explicit.Lattice.Rays
