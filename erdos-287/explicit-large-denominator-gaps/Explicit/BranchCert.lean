import Explicit.CubeCert
namespace Explicit.Lattice.Rays.Cert
noncomputable section
def formula (A B : ℤ) (i j k l : Line) : Poly :=
  let t := (k.sub l).add j
  let X := Line.high A B (t.add i) Line.zero
  let Y := Line.high A B (t.sub i) Line.zero
  let U := Line.low A B (i.add i) X
  (((Poly.tri k j i).times 96).sub (((Poly.cube X).sub (Poly.cube Y)).times 4)).add (Poly.cube U)

def branch (A B : ℤ) (i j k l : Line) : Poly :=
  let lo := Line.low A B
  let hi := Line.high A B
  let u := lo i j
  let v := hi i j
  let w := lo k l
  let z := hi k l
  let clip (f : Line) := hi f Line.zero
  formula A B (clip (lo u w)) (clip (lo (hi u w) (lo v z)))
    (clip (hi (hi u w) (lo v z))) (clip (hi v z))

variable {A B : ℤ} {i j k l : Line} {x I J K L : ℝ}
theorem fits_zero (x : ℝ) : Line.fits x Line.zero 0 := by
  intro; simp [Line.val,Line.zero]

theorem fits_formula (p : (A:ℝ) ≤ x) (q : x ≤ B) (a : i.fits x I) (b : j.fits x J)
    (c : k.fits x K) (d : l.fits x L) :
    Poly.fits x (formula A B i j k l) (96*shape (1/96) I J K L) := by
  have t := (c.sub d).add b
  have u := (t.add a).high (fits_zero _) p q
  have v := (t.sub a).high (fits_zero _) p q
  have w := (a.add a).low u p q
  have h := (((Poly.fits_tri c b a).times 96).sub
    (((Poly.fits_cube u).sub (Poly.fits_cube v)).times 4)).add (Poly.fits_cube w)
  intro e
  refine (h e).trans ?_
  simp only [shape,Int.cast_ofNat,← two_mul]
  ring

theorem fits_branch (p : (A:ℝ) ≤ x) (q : x ≤ B) (a : i.fits x I) (b : j.fits x J)
    (c : k.fits x K) (d : l.fits x L) :
    Poly.fits x (branch A B i j k l) (96*model I J K L) := by
  have u := a.low b p q
  have v := a.high b p q
  have w := c.low d p q
  have z := c.high d p q
  have e := u.high w p q
  have f := v.low z p q
  exact fits_formula p q ((u.low w p q).high (fits_zero _) p q)
    ((e.low f p q).high (fits_zero _) p q) ((e.high f p q).high (fits_zero _) p q)
    ((v.high z p q).high (fits_zero _) p q)
end
end Explicit.Lattice.Rays.Cert
