import Explicit.PoleJoin
namespace Explicit.Lattice.Rays
noncomputable section
open Form
variable {R : Type*} [CommRing R] {a b c d : R}

def rational4 (a b c d : R) :=
  kernel3 a b c*(1-a*b*c)*(1-a*b*d)*(1-a*c*d)*(1-b*c*d)*
    G (a*b*c*d)*G (a*d)*G (b*d)*G (c*d)*G d

theorem fraction (h : Separated a b c) (e : IsUnit (1-a*b*c*d))
    (f : IsUnit (1-a*d)) (g : IsUnit (1-b*d)) (k : IsUnit (1-c*d)) (l : IsUnit (1-d)) :
    rational4 a b c d =
      tip3 a b c*G (a*b*c*d)+mid a b c*G (a*d)+mid b a c*G (b*d)+
      mid c a b*G (c*d)+base3 a b c*G d := by
  apply ((((e.mul f).mul g).mul k).mul l).mul_right_cancel
  have j := pole_join h d
  simp only [block,zero_mul,sub_zero,one_mul] at j
  refine Eq.trans ?_ (j.trans ?_)
  · unfold rational4
    calc
      _ = kernel3 a b c*(1-a*b*c)*((1-a*b*d)*((1-a*c*d)*(1-b*c*d)))*
          (G (a*b*c*d)*(1-a*b*c*d))*(G (a*d)*(1-a*d))*(G (b*d)*(1-b*d))*
          (G (c*d)*(1-c*d))*(G d*(1-d)) := by ac_rfl
      _ = _ := by rw [g_mul e,g_mul f,g_mul g,g_mul k,g_mul l];simp
  · symm
    simp only [add_mul]
    have z (x y t : R) (u : IsUnit (1-t)) : x*G t*(1-t)*y = x*y := by
      rw [mul_assoc x (G t),g_mul u,mul_one]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · refine Eq.trans ?_ (z _ _ _ e);ac_rfl
          · refine Eq.trans ?_ (z _ _ _ f);ac_rfl
        · refine Eq.trans ?_ (z _ _ _ g);ac_rfl
      · refine Eq.trans ?_ (z _ _ _ k);ac_rfl
    · refine Eq.trans ?_ (z _ _ _ l);ac_rfl
end
end Explicit.Lattice.Rays
