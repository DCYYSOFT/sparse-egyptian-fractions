import Explicit.RaySupport
namespace Explicit.Lattice.Rays
noncomputable section
def imbalance : Point →+ ℤ where
  toFun x := x.2.1+x.2.2.1-x.1-x.2.2.2
  map_zero' := by decide
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add];ring

def margin : Point →+ ℤ where
  toFun x := x.1-x.2.2.2
  map_zero' := by decide
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add];ring

def value (P : Op) (x : Point) := (act P atom).val x

theorem value_add (P Q : Op) (x : Point) : value (P+Q) x = value P x+value Q x := rfl
theorem value_neg (P : Op) (x : Point) : value (-P) x = -value P x := rfl

theorem off_cone {u : Point →+ ℤ} {x v : Point} {P : Op} (h : u x < u v)
    (e : keeps u P) : value (ray v*P) x = 0 := by
  rw [value,map_mul,mul_apply_eq_comp,ray_apply]
  apply e 0 atom _ _ (by rw [map_sub];omega)
  intro t y
  exact ite_eq_right (show t ≠ 0 by intro a;rw [a,map_zero] at y;omega)

theorem off_tip {x : Point} (t : margin x ≤ 0) :
    value (-(ray (a+b+c))^2*(along (a+b)^2*along (a+c)^2*along (b+c)^2)*
      along (a+b+c+d)) x = 0 := by
  rw [neg_mul,neg_mul,value_neg,pow_two,← ray_add,mul_assoc]
  have r : margin x < margin (a+b+c+(a+b+c)) := t.trans_lt (by decide)
  rw [off_cone r,neg_zero]
  refine keeps.mul (keeps.mul (keeps.mul (keeps.sq ?_) (keeps.sq ?_)) (keeps.sq ?_)) ?_
  all_goals exact keeps.along (by decide) (by decide)

theorem off_b {x : Point} (t : imbalance x ≤ 0) :
    value (middle b a c*(-ray (b-a)*along (b-a))*along (c-b)*along (b+d)) x = 0 := by
  rw [neg_mul,mul_neg,neg_mul,neg_mul,value_neg,mul_left_comm (middle b a c),
    mul_assoc (ray _),mul_assoc (ray _)]
  have r : imbalance x < imbalance (b-a) := t.trans_lt (by decide)
  rw [off_cone r,neg_zero]
  refine keeps.mul (keeps.mul (keeps.mul ?_ ?_) ?_) ?_
  · unfold middle
    refine keeps.mul (keeps.mul (keeps.add
      (keeps.mul (keeps.neg (keeps.ray (by decide))) (keeps.sq ?_))
      (keeps.mul (keeps.ray (by decide)) (keeps.sq ?_))) ?_) ?_
    all_goals exact keeps.along (by decide) (by decide)
  all_goals exact keeps.along (by decide) (by decide)

theorem off_c {x : Point} (t : imbalance x ≤ 0) :
    value (middle c a b*(-ray (c-a)*along (c-a))*(-ray (c-b)*along (c-b))*along (c+d)) x = 0 := by
  rw [neg_mul,neg_mul,mul_neg,neg_mul,mul_neg,neg_mul,neg_mul,neg_neg,mul_left_comm (middle c a b),
    mul_assoc (ray _),mul_assoc (ray _)]
  have r : imbalance x < imbalance (c-a) := t.trans_lt (by decide)
  rw [off_cone r]
  refine keeps.mul (keeps.mul (keeps.mul ?_ ?_) (keeps.mul (keeps.ray (by decide)) ?_)) ?_
  · unfold middle
    refine keeps.mul (keeps.mul (keeps.add
      (keeps.mul (keeps.neg (keeps.ray (by decide))) (keeps.sq ?_))
      (keeps.mul (keeps.ray (by decide)) (keeps.sq ?_))) ?_) ?_
    all_goals exact keeps.along (by decide) (by decide)
  all_goals exact keeps.along (by decide) (by decide)
end
end Explicit.Lattice.Rays
