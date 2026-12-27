import Explicit.KnotError
namespace Explicit.Lattice.Rays
noncomputable section
def knot (i : ℤ) := hinge (i-1)
def moment (r : ℕ) (i j k l : ℤ) := quad r (knot i) (knot j) (knot k) (knot l)
variable {r : ℕ} {i j k l : ℤ} {M : ℝ}

theorem sorted_knot (p : 1 ≤ i) (u : i ≤ j) (v : j ≤ k) (w : k ≤ l)
    (h : (l:ℝ) ≤ M) (t : i+j+k+l ≤ 2*(r:ℤ)) :
    |moment r i j k l-shape (phase (i+j+k+l)) i j k l| ≤ 3*M := by
  have a : (1:ℝ) ≤ i := by exact_mod_cast p
  have b : (i:ℝ) ≤ j := by exact_mod_cast u
  have c : (j:ℝ) ≤ k := by exact_mod_cast v
  have d : (k:ℝ) ≤ l := by exact_mod_cast w
  have e : moment r i j k l = quad r (hinge (k-1)) (hinge (j-1)) (hinge (i-1)) (hinge (l-1)) := by
    unfold moment knot quad
    congr 1
    funext _ _
    ring
  rw [e,hinge_count _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
    show k-1-(l-1)+(j-1)+(i-1) = k-l+j+i-2 by ring,
    show k-1-(l-1)+(j-1)-(i-1)-2 = k-l+j-i-2 by ring]
  have m : 0 ≤ M := by linarith
  have f := abs_le.mp (cubic_error (x := k-l+j+i) m (by push_cast;linarith))
  have g := abs_le.mp (cubic_error (x := k-l+j-i) m (by push_cast;linarith))
  have z := abs_le.mp (bonus_error (x := k-l+j+i) p (by linarith : (i:ℝ) ≤ M))
  have y : phase (i+j+k+l) = phase (k-l+j+i) := by
    unfold phase
    rw [show (i+j+k+l)%2 = (k-l+j+i)%2 by omega]
  simp only [plus_eq] at f g z
  push_cast at f g z
  simp only [shape,sub_add_cancel,y,abs_le]
  rw [show (i.toNat:ℝ) = i by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ i),
      show (j.toNat:ℝ) = j by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j),
      show (k.toNat:ℝ) = k by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k)]
  constructor <;> linarith only [f,g,z]
end
end Explicit.Lattice.Rays
