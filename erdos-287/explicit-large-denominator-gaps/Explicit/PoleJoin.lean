import Explicit.PoleEnds
namespace Explicit.Lattice.Rays
noncomputable section
open Form
variable {R : Type*} [CommRing R] {a b c : R}

structure Separated (a b c : R) : Prop where
  x : IsUnit a
  y : IsUnit b
  z : IsUnit c
  p : IsUnit (1-a)
  q : IsUnit (1-b)
  r : IsUnit (1-c)
  u : IsUnit (1-a*b)
  v : IsUnit (1-a*c)
  w : IsUnit (1-b*c)
  t : IsUnit (1-a*b*c)
  ab : IsUnit (b-a)
  ac : IsUnit (c-a)
  bc : IsUnit (c-b)

theorem flip_unit (h : IsUnit (a-b)) : IsUnit (b-a) := by simpa using h.neg

theorem pole_join (h : Separated a b c) (d : R) :
    kernel3 a b c*(1-a*b*c)*block 0 (a*b) (a*c) (b*c) 1 d =
      tip3 a b c*block a b c 1 1 d+mid a b c*block (a*b*c) b c 1 1 d+
      mid b a c*block (a*b*c) a c 1 1 d+mid c a b*block (a*b*c) a b 1 1 d+
      base3 a b c*block (a*b*c) a b c 1 d := by
  have e : IsUnit (a-a*b*c) := by rw [show a-a*b*c = a*(1-b*c) by ring];exact h.x.mul h.w
  have f : IsUnit (b-a*b*c) := by rw [show b-a*b*c = b*(1-a*c) by ring];exact h.y.mul h.v
  have g : IsUnit (c-a*b*c) := by rw [show c-a*b*c = c*(1-a*b) by ring];exact h.z.mul h.u
  refine poles e f g h.t h.ab h.ac h.p h.bc h.q h.r _
    ((block_form 0 (a*b) (a*c) (b*c)).scale (kernel3 a b c*(1-a*b*c))) _ _ _ _ _
    (pole_tip h.p h.q h.r h.u h.v h.w)
    (pole_mid h.p h.q h.r h.w (flip_unit h.ab) (flip_unit h.ac)) ?_ ?_
    (pole_base h.p h.q h.r h.u h.v h.w) 1 d
  · simpa only [kernel3,block,mul_comm,mul_left_comm,mul_assoc] using
      pole_mid h.q h.p h.r h.v h.ab (flip_unit h.bc)
  · simpa only [kernel3,block,mul_comm,mul_left_comm,mul_assoc] using
      pole_mid h.r h.p h.q h.u h.ac h.bc
end
end Explicit.Lattice.Rays
