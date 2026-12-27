import Explicit.SnapOrder
namespace Explicit.Lattice
open Real Finset
noncomputable section

def cycle (f : ℕ → ℝ) (d r : ℕ) :=
  ordered d r (fun y => ∏ i, f (y i))

theorem cycle_step (f : ℕ → ℝ) (d r : ℕ) :
    cycle f (d+1) r = ∑ i ∈ Ioc 0 r, (f i*cycle f d (r-i))/i := by
  unfold cycle
  rw [ordered]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [ordered_mul]

theorem triangle_swap (r : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ i ∈ Ioc 0 r, ∑ j ∈ Ioc 0 (r-i), F i j =
      ∑ j ∈ Ioc 0 r, ∑ i ∈ Ioc 0 (r-j), F i j := by
  have e (i : ℕ) : Ioc 0 (r-i) = (Ioc 0 r).filter fun j => i+j ≤ r := by
    ext j
    simp only [mem_filter,mem_Ioc]
    omega
  simp_rw [e,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Nat.add_comm]

theorem cycle_recur (f : ℕ → ℝ) (d r : ℕ) :
    r*cycle f (d+1) r = (d+1:ℝ) * ∑ i ∈ Ioc 0 r, f i*cycle f d (r-i) := by
  induction d generalizing r with
  | zero =>
    rw [cycle_step,mul_sum,Nat.cast_zero,zero_add,one_mul]
    refine sum_congr rfl fun i t => ?_
    by_cases a : i = r
    · subst i
      exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (mem_Ioc.mp t).1).ne'
    · have z := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (mem_Ioc.mp t).2 a)
      simp [cycle,ordered,z]
  | succ d ih =>
    let A := fun i => f i*cycle f (d+1) (r-i)
    let F := fun i j => f i*(f j*cycle f d (r-i-j))/i
    have e (i : ℕ) (t : i ∈ Ioc 0 r) : (r:ℝ)*(A i/i) =
        A i + (d+1:ℝ)*∑ j ∈ Ioc 0 (r-i), F i j := by
      unfold F
      rw [← sum_div,← mul_sum,← mul_div_assoc (d+1:ℝ),mul_left_comm (d+1:ℝ),← ih]
      have p : (0:ℝ) < i := Nat.cast_pos.mpr (mem_Ioc.mp t).1
      unfold A
      rw [Nat.cast_sub (mem_Ioc.mp t).2]
      field_simp
      ring
    rw [cycle_step f (d+1),mul_sum,sum_congr rfl e,sum_add_distrib,← mul_sum,triangle_swap r F]
    have u (j : ℕ) : ∑ i ∈ Ioc 0 (r-j), F i j = A j := by
      unfold A F
      rw [cycle_step,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.sub_right_comm,mul_left_comm,mul_div_assoc]
    simp_rw [u,Nat.cast_succ]
    unfold A
    ring
end
end Explicit.Lattice
