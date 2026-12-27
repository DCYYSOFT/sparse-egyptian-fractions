import Explicit.StairCount
namespace Explicit.Lattice.Rays
open Finset
noncomputable section

theorem tetra_sum (n : ℕ) :
    ∑ k ∈ range n, ((k:ℝ)+1)*((n:ℝ)-k) = n*((n:ℝ)+1)*(n+2)/6 := by
  have e (m : ℕ) : ∑ k ∈ range m, ((k:ℝ)+1) = m*((m:ℝ)+1)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ];ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    simp_rw [show ∀ k : ℕ, (n:ℝ)+1-k = (n:ℝ)-k+1 from fun k => by ring,mul_add,mul_one]
    rw [sum_add_distrib,ih,e]
    ring

def bonus (C x : ℤ) : ℝ :=
  let t := ((min C (x/2)).toNat:ℝ)
  if x%2 = 0 then t*(t+1)*(t+2)/6 else 0

theorem bonus_eq {A B C : ℤ} (u : A ≤ 0) (v : C ≤ B) :
    correction A B C = bonus C (A+B+C) := by
  let n := (min C ((A+B+C)/2)).toNat
  have e (k : ℕ) (p : k ∈ range C.toNat) := spike_count u v k
    (by rw [mem_range] at p;omega)
  unfold correction bonus
  rw [sum_congr rfl (fun (k : ℕ) p => congrArg (((k:ℝ)+1)*·) (e k p))]
  by_cases h : (A+B+C)%2 = 0
  · simp only [ite_eq_left h]
    refine Eq.trans ?_ (tetra_sum n)
    rw [← sum_subset (range_mono (show n ≤ C.toNat by unfold n;omega)) (by
      intro k _ t
      rw [mem_range] at t
      unfold n at t
      rw [show (min C ((A+B+C)/2)-k).toNat = 0 by omega,Nat.cast_zero,mul_zero])]
    refine sum_congr rfl fun k t => ?_
    rw [mem_range] at t
    rw [show (min C ((A+B+C)/2)-k).toNat = n-k by unfold n;omega,Nat.cast_sub t.le]
  · simp [h]

theorem closed_count (A B C D : ℤ) (h : 0 ≤ C) (i : C ≤ B) (j : B ≤ A) (k : A ≤ D) :
    value stationary (A,B,C,D) =
      -(cubic (A-D+B+C)-cubic (A-D+B-C-2)) + bonus C (A-D+B+C) +
      ((A+1).toNat:ℝ)*(B+1).toNat*(C+1).toNat := by
  rw [exact_count A B C D (by omega) k (by omega),
    sorted_line positive_primitive (fun t l => by rw [cubic,ite_eq_left l]) (by omega) i h,
    bonus_eq (by omega) i]
end
end Explicit.Lattice.Rays
