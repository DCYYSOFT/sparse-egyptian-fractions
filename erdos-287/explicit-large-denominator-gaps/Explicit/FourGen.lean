import Explicit.FreeFirst
namespace Explicit.Lattice
open PowerSeries
noncomputable section

def quad (r : ℕ) (v w x y : SeqR) :=
  expect r (fun d t => delta v d t*delta w d t*delta x d t*delta y d t)

def factors (a b c d : ℝ) : SeqR := fun i =>
  (1-a^i)*(1-b^i)*(1-c^i)*(1-d^i)

theorem quad_geom (r : ℕ) (a b c d : ℝ) :
    quad r (fun i => a^i) (fun i => b^i) (fun i => c^i) (fun i => d^i) =
      coeff r (gen (factors a b c d)) := by
  simp only [quad,expect,delta_geom,gen,coeff_mk,series,cycle,factors,Finset.prod_mul_distrib]

theorem quad_gen (a b c d : ℝ) :
    gen (factors a b c d) =
      (lin a*lin b*lin c*lin d*(lin (a*b*c)*lin (a*b*d)*lin (a*c*d)*lin (b*c*d))) *
      (geo 1*geo (a*b)*geo (a*c)*geo (a*d)*geo (b*c)*geo (b*d)*geo (c*d)*geo (a*b*c*d)) := by
  have e : factors a b c d = fun i =>
      (-a^i + -b^i + -c^i + -d^i +
       (-(a*b*c)^i + -(a*b*d)^i + -(a*c*d)^i + -(b*c*d)^i)) +
      ((1:ℝ)^i+(a*b)^i+(a*c)^i+(a*d)^i+(b*c)^i+(b*d)^i+(c*d)^i+(a*b*c*d)^i) := by
    funext i
    simp only [factors,mul_pow,one_pow]
    ring
  rw [e]
  simp only [gen_add,gen_neg]
  rfl
end
end Explicit.Lattice
