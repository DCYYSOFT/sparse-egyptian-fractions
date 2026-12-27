import Explicit.Family
namespace Explicit.Lattice.Rays
open PowerSeries
noncomputable section

def odds : List Point := [a,b,c,d,a+b+c,a+b+d,a+c+d,b+c+d]
def evens : List Point := [a+b,a+c,a+d,b+c,b+d,c+d,a+b+c+d]
def numerator := odds.foldr cut seed
def parts := evens.foldr grow numerator
def full := grow 0 parts

theorem cuts_sound (s : List Point) : sound (s.foldr cut seed) := by
  induction s with
  | nil => exact sound_seed
  | cons v s ih => exact ih.cut v

theorem grows_sound (s : List Point) : sound (s.foldr grow numerator) := by
  induction s with
  | nil => exact cuts_sound odds
  | cons v s ih => exact ih.grow v

theorem cuts_view (x y z w : ℝ) (s : List Point) :
    view (s.foldr cut seed) x y z w =
      (s.map fun v => lin (weight v x y z w)).prod := by
  induction s with
  | nil => exact view_seed x y z w
  | cons v s ih => rw [List.foldr_cons,view_cut (cuts_sound s),ih];rfl

theorem grows_view (x y z w : ℝ) (s : List Point) :
    view (s.foldr grow numerator) x y z w =
      (s.map fun v => geo (weight v x y z w)).prod * view numerator x y z w := by
  induction s with
  | nil => simp
  | cons v s ih =>
    rw [List.foldr_cons,view_grow (grows_sound s),ih,← mul_assoc]
    rfl

theorem full_view (x y z w : ℝ) : view full x y z w = gen (factors x y z w) := by
  rw [full,parts,view_grow (grows_sound evens),grows_view,numerator,cuts_view,quad_gen]
  simp [odds,evens,weight,a,b,c,d]
  ac_rfl

theorem quad_full : quad = full := by
  funext r
  apply (multi_quad r).ext (((grows_sound evens).grow 0) r)
  intro x y z w
  have h := congrArg (coeff r) (full_view x y z w)
  rw [view,coeff_mk] at h
  exact (quad_geom r x y z w).trans h.symm
end
end Explicit.Lattice.Rays
