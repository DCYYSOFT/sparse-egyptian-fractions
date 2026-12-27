import Explicit.FivePoles
namespace Explicit.Lattice.Rays
noncomputable section
open Form
variable {R : Type*} [CommRing R]
def G (a : R) := Ring.inverse (1-a)
def kernel3 (a b c : R) := G a*G b*G c*G (a*b)*G (a*c)*G (b*c)
def edge (a b : R) := a*Ring.inverse (a-b)
def mid (a b c : R) :=
  (-a*G a^2+b*c*G (b*c)^2)*G (a*b)*G (a*c)*edge a b*edge a c

theorem g_mul {x : R} (p : IsUnit (1-x)) : G x*(1-x) = 1 :=
  Ring.inverse_mul_cancel _ p

theorem edge_mul {a b : R} (p : IsUnit (a-b)) : edge a b*(a-b) = a := by
  rw [edge,mul_assoc,Ring.inverse_mul_cancel _ p,mul_one]

theorem two_pole {a z : R} (p : IsUnit (1-a)) (q : IsUnit (1-z)) :
    (-a*G a^2+z*G z^2)*(1-z)*(a-1) = G a*G z*(1-a*z)*(a-z) := by
  have e : -a*G a^2+z*G z^2 =
      (-(a-z)*(1-a*z))*G a^2*G z^2 := by
    rw [show -(a-z)*(1-a*z) = -a*(1-z)^2+z*(1-a)^2 by ring]
    conv => rhs; rw [add_mul,add_mul]
    rw [show -a*(1-z)^2*G a^2*G z^2 = -a*G a^2*(G z*(1-z))^2 by ring,
      show z*(1-a)^2*G a^2*G z^2 = z*G z^2*(G a*(1-a))^2 by ring,
      g_mul p,g_mul q,one_pow,mul_one,mul_one]
  rw [e]
  calc
    _ = G a*G z*(1-a*z)*(a-z)*(G a*(1-a))*(G z*(1-z)) := by ring
    _ = _ := by rw [g_mul p,g_mul q,mul_one,mul_one]

theorem pole_mid {a b c : R} (p : IsUnit (1-a)) (q : IsUnit (1-b))
    (r : IsUnit (1-c)) (t : IsUnit (1-b*c)) (u : IsUnit (a-b)) (v : IsUnit (a-c)) :
    kernel3 a b c*(1-a*b*c)*block 0 (a*b) (a*c) (b*c) a 1 =
      mid a b c*block (a*b*c) b c 1 a 1 := by
  have l : block 0 (a*b) (a*c) (b*c) a 1 = a^3*(1-b)*(1-c)*(a-b*c) := by
    unfold block;ring
  have h : block (a*b*c) b c 1 a 1 = a*(1-b*c)*(a-b)*(a-c)*(a-1) := by
    unfold block;ring
  rw [l,h,kernel3,mid]
  calc
    _ = G (a*b)*G (a*c)*a^3*(G b*(1-b))*(G c*(1-c))*
        (G a*G (b*c)*(1-a*(b*c))*(a-b*c)) := by ring
    _ = G (a*b)*G (a*c)*(a*(edge a b*(a-b))*(edge a c*(a-c)))*
        ((-a*G a^2+b*c*G (b*c)^2)*(1-b*c)*(a-1)) := by
          rw [edge_mul u,edge_mul v,g_mul q,g_mul r,two_pole p t];ring
    _ = _ := by ring
end
end Explicit.Lattice.Rays
