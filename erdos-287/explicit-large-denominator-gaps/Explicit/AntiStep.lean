import Explicit.BoxCount
namespace Explicit.Lattice.Rays
open Finset
noncomputable section

def back (f : ℤ → ℝ) (t : ℤ) := f t-f (t-2)
def primitive (f g : ℤ → ℝ) := ∀ t, back (back g) t = f t

theorem one_line (f : ℤ → ℝ) (A B : ℤ) (p : 0 ≤ B) :
    lineSum B (back f) A = f (A+B)-f (A-B-2) := by
  let g (k : ℕ) := f (A+B-2*k)
  have e (k : ℕ) : back f (A+B-2*k) = g k-g (k+1) := by
    simp only [back,g,Nat.cast_add,Nat.cast_one]
    ring_nf
  rw [lineSum]
  simp_rw [e]
  rw [sum_range_sub',show g 0 = f (A+B) by simp [g]]
  unfold g
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ B+1),show A+B-2*(B+1) = A-B-2 by ring]

theorem two_line {f g : ℤ → ℝ} (h : primitive f g) (A B C : ℤ)
    (p : 0 ≤ B) (q : 0 ≤ C) :
    lineSum C (lineSum B f) A =
      g (A+B+C)-g (A+B-C-2)-(g (A-B-2+C)-g (A-B-2-C-2)) := by
  have u (x : ℤ) : lineSum B f x = back g (x+B)-back g (x-B-2) := by
    rw [← funext h,one_line _ _ _ p]
  calc
    _ = lineSum C (back g) (A+B)-lineSum C (back g) (A-B-2) := by
      unfold lineSum
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      change lineSum B f _ = _
      rw [u,show A+C-2*k+B = A+B+C-2*k by ring,show A+C-2*k-B-2 = A-B-2+C-2*k by ring]
    _ = _ := by rw [one_line _ _ _ q,one_line _ _ _ q]
end
end Explicit.Lattice.Rays
