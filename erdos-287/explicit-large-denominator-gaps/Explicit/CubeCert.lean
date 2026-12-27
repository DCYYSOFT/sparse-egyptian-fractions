import Explicit.AffineCert
namespace Explicit.Lattice.Rays.Cert
noncomputable section
structure Poly where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  ok : Bool
namespace Poly
def val (f : Poly) (x : ℝ) := f.a+f.b*x+f.c*x^2+f.d*x^3
def add (f g : Poly) : Poly := ⟨f.a+g.a,f.b+g.b,f.c+g.c,f.d+g.d,f.ok && g.ok⟩
def times (n : ℤ) (f : Poly) : Poly := ⟨n*f.a,n*f.b,n*f.c,n*f.d,f.ok⟩
def sub (f g : Poly) := f.add (g.times (-1))
def tri (f g h : Line) : Poly :=
  ⟨f.a*g.a*h.a,f.b*g.a*h.a+f.a*g.b*h.a+f.a*g.a*h.b,
   f.a*g.b*h.b+f.b*g.a*h.b+f.b*g.b*h.a,f.b*g.b*h.b,f.ok && g.ok && h.ok⟩
def cube (f : Line) := tri f f f
def fits (x : ℝ) (f : Poly) (y : ℝ) := f.ok = true → f.val x = y
variable {x y z w : ℝ} {f g : Poly}

theorem fits.add (p : fits x f y) (q : fits x g z) : fits x (f.add g) (y+z) := by
  intro t
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp t
  rw [← p a,← q b]
  simp only [val,Poly.add,Int.cast_add]
  ring

theorem fits.times (p : fits x f y) (n : ℤ) : fits x (f.times n) (n*y) := by
  intro h
  rw [← p h]
  simp only [val,Poly.times,Int.cast_mul]
  ring

theorem fits.sub (p : fits x f y) (q : fits x g z) : fits x (f.sub g) (y-z) := by
  simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] using! p.add (q.times (-1))

theorem fits_tri {i j k : Line} (p : i.fits x y) (q : j.fits x z) (r : k.fits x w) :
    fits x (tri i j k) (y*z*w) := by
  intro h
  simp only [tri,Bool.and_eq_true] at h
  rw [← p h.1.1,← q h.1.2,← r h.2]
  simp only [val,tri,Line.val,Int.cast_add,Int.cast_mul]
  ring

theorem fits_cube {i : Line} (p : i.fits x y) : fits x (cube i) (y^3) := by
  rw [show y^3 = y*y*y by ring]
  exact fits_tri p p p
end Poly
end
end Explicit.Lattice.Rays.Cert
