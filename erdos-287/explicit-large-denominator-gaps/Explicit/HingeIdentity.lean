import Explicit.HingeParts
namespace Explicit.Lattice.Rays
noncomputable section

theorem cancelled : topOp =
    (1-ray (a+b+c))*(1-ray (a+b+d))*(1-ray (a+c+d))*(1-ray (b+c+d))*
      (along a*along b*along c*along d) := by
  let T := (1-ray (a+b+c))*(1-ray (a+b+d))*(1-ray (a+c+d))*(1-ray (b+c+d))
  have e : topOp = T*(along a*along b*along c*along d)*
      ((1-ray a)*along a)*((1-ray b)*along b)*((1-ray c)*along c)*((1-ray d)*along d) := by
    unfold topOp factorsAt odds initial T
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_two]
    ac_rfl
  rw [e,along_eq (v := a) (by decide),along_eq (v := b) (by decide),
    along_eq (v := c) (by decide),along_eq (v := d) (by decide),mul_one,mul_one,mul_one,mul_one]

theorem parts_eq : raysAt evens*topOp = stationary := by
  rw [cancelled,stationary,rational4,kernel3]
  simp only [raysAt,evens,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← ray_add]
  simp (disch := decide) only [geometric]
  ac_rfl

theorem hinge_identity (r : ℕ) (A B C D : ℤ) (e : A+B+C+D < 2*((r:ℤ)+1)-4) :
    quad r (hinge A) (hinge B) (hinge C) (hinge D) = value stationary (A,B,C,D) := by
  rw [quad_full,← parts_eq]
  refine (full_total parts r (A,B,C,D)).trans (parts_stable _ _ ?_)
  rw [Nat.cast_succ]
  exact e

theorem hinge_count (r : ℕ) (A B C D : ℤ) (e : A+B+C+D < 2*((r:ℤ)+1)-4)
    (h : 0 ≤ C) (i : C ≤ B) (j : B ≤ A) (k : A ≤ D) :
    quad r (hinge A) (hinge B) (hinge C) (hinge D) =
      -(cubic (A-D+B+C)-cubic (A-D+B-C-2)) + bonus C (A-D+B+C) +
      ((A+1).toNat:ℝ)*(B+1).toNat*(C+1).toNat :=
  (hinge_identity r A B C D e).trans (closed_count A B C D h i j k)
end
end Explicit.Lattice.Rays
