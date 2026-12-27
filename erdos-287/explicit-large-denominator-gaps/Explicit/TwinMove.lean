import Explicit.KnotMove
namespace Explicit.Lattice.Rays
open Mark
noncomputable section
variable {m r n : ℕ} {i j k l I : ℤ} {x y z w X : ℝ}

theorem twin_move (q : Fine m) (h : room m r x y z w) (a : node m x i ∧ node m x (i-1))
    (b : node m y j) (c : node m z k) (d : node m w l)
    (v : 0 < n) (u : i ≤ I) (t : I ≤ i+n) (p : node m X I) :
    |scaled m r (twin i) (knot j) (knot k) (knot l)-
      model (I/m) (j/m) (k/m) (l/m)| ≤ 49*((n:ℝ)/m) := by
  have e := knot_move q h a.1 b c d v (by rw [abs_le];omega : |i-I| ≤ 2*(n:ℤ)) p
  have f := knot_move q h a.2 b c d v (by rw [abs_le];omega : |i-1-I| ≤ 2*(n:ℤ)) p
  rw [show i-1+j+k+l = i+j+k+l-1 by omega] at f
  rw [sampled_twin ((multi_scaled m r).1 _ _ _),model,← phase_mean (i+j+k+l),abs_le]
  constructor <;> linarith only [abs_le.mp e,abs_le.mp f]

theorem room.lower (h : room m r x y z w) (u : X ≤ x) : room m r X y z w := by
  unfold room at *
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : X+y+z+w+12*eps ≤ x+y+z+w+12*eps)
    (Nat.cast_nonneg _)) h

theorem forward_twin (n : ℕ) (i : ℤ) : forward n (twin i) = twin (i-n) := by
  funext t
  unfold forward twin knot hinge
  push_cast
  ring_nf

theorem twin_gap (q : Fine m) (h : room m r x y z w) (a : node m x i ∧ node m x (i-1))
    (b : node m y j) (c : node m z k) (d : node m w l)
    (v : 0 < n) (t : X ≤ x) (p : node m X (i-n) ∧ node m X (i-n-1)) :
    |scaled m r (twin i) (knot j) (knot k) (knot l)-
      scaled m r (forward n (twin i)) (knot j) (knot k) (knot l)| ≤ 98*((n:ℝ)/m) := by
  have e := twin_move q h a b c d v le_rfl (by omega) a.1
  have f := twin_move q (room.lower h t) p b c d v (by omega : i-n ≤ i) (by omega) a.1
  rw [forward_twin,abs_le]
  constructor <;> linarith only [abs_le.mp e,abs_le.mp f]
end
end Explicit.Lattice.Rays
