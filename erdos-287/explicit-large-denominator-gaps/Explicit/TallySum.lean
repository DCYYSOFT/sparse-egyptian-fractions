import Explicit.SymmetricStat
namespace Explicit.Lattice
open Finset
noncomputable section
variable {d : ℕ}

theorem ordered_add (d r : ℕ) (f g : (Fin d → ℕ) → ℝ) :
    ordered d r (fun y => f y+g y) = ordered d r f+ordered d r g := by
  induction d generalizing r with
  | zero => by_cases a : r = 0 <;> simp [ordered,a]
  | succ d ih =>
    rw [ordered,ordered,ordered,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ih (r-i) (fun y => f (Fin.cons i y)) (fun y => g (Fin.cons i y)),add_div]

theorem tally_step (u : SeqR) (r : ℕ) {f : (Fin (d+1) → ℕ) → ℝ} (h : symmFn f) :
    ordered (d+1) r (fun y => tally u (d+1) y*f y) =
    (d+1:ℝ)*∑ i ∈ Ioc 0 r, (u i*ordered d (r-i) (fun y => f (Fin.cons i y)))/i := by
  induction d generalizing r with
  | zero =>
    simp only [ordered,tally,
      Nat.cast_zero,zero_add,one_mul]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  | succ d ih =>
    let A := fun i => u i*ordered (d+1) (r-i) (fun y => f (Fin.cons i y))/i
    let F := fun i j => (u j*ordered d (r-i-j)
      (fun y => f (Fin.cons i (Fin.cons j y))))/j/i
    have a (i : ℕ) :
        ordered (d+1) (r-i) (fun y => tally u (d+2) (Fin.cons i y)*f (Fin.cons i y))/i =
        A i+(d+1:ℝ)*∑ j ∈ Ioc 0 (r-i), F i j := by
      simp_rw [tally_cons,add_mul]
      rw [ordered_add _ _ (fun y => u i*f (Fin.cons i y))
        (fun y => tally u (d+1) y*f (Fin.cons i y)),ordered_mul,ih _ (symm_tail h i),add_div]
      unfold A F
      rw [← sum_div,mul_div_assoc]
      ring
    have e (j : ℕ) : ∑ i ∈ Ioc 0 (r-j), F i j = A j := by
      unfold A F
      rw [ordered,mul_sum,sum_div]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [symm_exchange h i j,Nat.sub_right_comm r i j]
      ring
    rw [ordered]
    simp_rw [a]
    rw [sum_add_distrib,← mul_sum,triangle_swap r F]
    simp_rw [e,Nat.cast_succ]
    unfold A
    ring
end
end Explicit.Lattice
