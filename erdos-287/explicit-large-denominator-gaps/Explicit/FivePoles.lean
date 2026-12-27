import Explicit.Interpolate
namespace Explicit.Lattice.Rays.Form
noncomputable section
variable {R : Type*} [CommRing R]

theorem poles {a b c d e : R}
    (ab : IsUnit (b-a)) (ac : IsUnit (c-a)) (ad : IsUnit (d-a)) (ae : IsUnit (e-a))
    (bc : IsUnit (c-b)) (bd : IsUnit (d-b)) (be : IsUnit (e-b))
    (cd : IsUnit (d-c)) (ce : IsUnit (e-c)) (de : IsUnit (e-d))
    (f : R → R → R) (t : Form 4 f) (A B C D E : R)
    (p : f a 1 = A*block b c d e a 1)
    (q : f b 1 = B*block a c d e b 1)
    (r : f c 1 = C*block a b d e c 1)
    (s : f d 1 = D*block a b c e d 1)
    (u : f e 1 = E*block a b c d e 1) (x y : R) :
    f x y = A*block b c d e x y+B*block a c d e x y+C*block a b d e x y+
      D*block a b c e x y+E*block a b c d x y := by
  have v := (((((block_form b c d e).scale A).add ((block_form a c d e).scale B)).add
    ((block_form a b d e).scale C)).add ((block_form a b c e).scale D)).add
    ((block_form a b c d).scale E)
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg,← neg_one_mul]
  refine five (t.add (v.scale (-1))) ab ac ad ae bc bd be cd ce de ?_ ?_ ?_ ?_ ?_ x y
  all_goals simp [p,q,r,s,u,block]
end
end Explicit.Lattice.Rays.Form
