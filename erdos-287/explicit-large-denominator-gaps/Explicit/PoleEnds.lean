import Explicit.PoleCore
namespace Explicit.Lattice.Rays
noncomputable section
open Form
variable {R : Type*} [CommRing R] {a b c : R}

def base3 (a b c : R) := G a^2*G b^2*G c^2
def tip3 (a b c : R) := -(a*b*c)^2*base3 (a*b) (a*c) (b*c)

theorem pole_base (p : IsUnit (1-a)) (q : IsUnit (1-b)) (r : IsUnit (1-c))
    (u : IsUnit (1-a*b)) (v : IsUnit (1-a*c)) (w : IsUnit (1-b*c)) :
    kernel3 a b c*(1-a*b*c)*block 0 (a*b) (a*c) (b*c) 1 1 =
      base3 a b c*block (a*b*c) a b c 1 1 := by
  simp only [block,sub_zero,mul_one,one_mul,kernel3,base3]
  calc
    _ = G a*G b*G c*(1-a*b*c)*(G (a*b)*(1-a*b))*(G (a*c)*(1-a*c))*
        (G (b*c)*(1-b*c)) := by ac_rfl
    _ = G a*G b*G c*(1-a*b*c)*(G a*(1-a))*(G b*(1-b))*(G c*(1-c)) := by
      rw [g_mul p,g_mul q,g_mul r,g_mul u,g_mul v,g_mul w]
    _ = _ := by simp only [sq];ac_rfl

theorem pole_tip (p : IsUnit (1-a)) (q : IsUnit (1-b)) (r : IsUnit (1-c))
    (u : IsUnit (1-a*b)) (v : IsUnit (1-a*c)) (w : IsUnit (1-b*c)) :
    kernel3 a b c*(1-a*b*c)*block 0 (a*b) (a*c) (b*c) (a*b*c) 1 =
      tip3 a b c*block a b c 1 (a*b*c) 1 := by
  have l : block 0 (a*b) (a*c) (b*c) (a*b*c) 1 =
      -(a*b*c)^3*(1-a)*(1-b)*(1-c) := by unfold block;ring
  have h : block a b c 1 (a*b*c) 1 =
      a*b*c*(1-a*b)*(1-a*c)*(1-b*c)*(1-a*b*c) := by unfold block;ring
  rw [l,h,kernel3,tip3,base3]
  calc
    _ = -(a*b*c)^3*G (a*b)*G (a*c)*G (b*c)*(1-a*b*c)*
        (G a*(1-a))*(G b*(1-b))*(G c*(1-c)) := by ring
    _ = -(a*b*c)^3*G (a*b)*G (a*c)*G (b*c)*(1-a*b*c)*
        (G (a*b)*(1-a*b))*(G (a*c)*(1-a*c))*(G (b*c)*(1-b*c)) := by
      rw [g_mul p,g_mul q,g_mul r,g_mul u,g_mul v,g_mul w]
    _ = _ := by ring
end
end Explicit.Lattice.Rays
