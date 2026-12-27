import Explicit.RayUnits
namespace Explicit.Lattice.Rays
noncomputable section
def a : Point := (1,0,0,0)
def b : Point := (0,1,0,0)
def c : Point := (0,0,1,0)
def d : Point := (0,0,0,1)
theorem axes_sep : Separated (ray a) (ray b) (ray c) := by
  refine ⟨ray_unit _,ray_unit _,ray_unit _,ray_diff (by decide),ray_diff (by decide),
    ray_diff (by decide),?_,?_,?_,?_,ray_sep (by decide),ray_sep (by decide),ray_sep (by decide)⟩
  all_goals simp only [← ray_add];exact ray_diff (by decide)

def stationary := rational4 (ray a) (ray b) (ray c) (ray d)

def middle (x y z : Point) :=
  (-ray x*along x^2+ray (y+z)*along (y+z)^2)*along (x+y)*along (x+z)

theorem expansion :
    stationary =
    -(ray (a+b+c))^2*(along (a+b)^2*along (a+c)^2*along (b+c)^2)*along (a+b+c+d)
    + middle a b c*along (b-a)*along (c-a)*along (a+d)
    + middle b a c*(-ray (b-a)*along (b-a))*along (c-b)*along (b+d)
    + middle c a b*(-ray (c-a)*along (c-a))*(-ray (c-b)*along (c-b))*along (c+d)
    + along a^2*along b^2*along c^2*along d := by
  have h := fraction (d := ray d) axes_sep (by simp only [← ray_add];exact ray_diff (by decide))
    (by rw [← ray_add];exact ray_diff (by decide)) (by rw [← ray_add];exact ray_diff (by decide))
    (by rw [← ray_add];exact ray_diff (by decide)) (ray_diff (by decide))
  unfold stationary
  refine h.trans ?_
  simp only [mid,tip3,base3,middle,← ray_add,
    edge_up (x := a) (y := b) (by decide),edge_up (x := a) (y := c) (by decide),
    edge_up (x := b) (y := c) (by decide),edge_down (x := a) (y := b) (by decide),
    edge_down (x := a) (y := c) (by decide),edge_down (x := b) (y := c) (by decide)]
  simp (disch := decide) only [geometric]
end
end Explicit.Lattice.Rays
