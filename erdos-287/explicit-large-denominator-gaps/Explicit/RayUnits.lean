import Explicit.Fraction
namespace Explicit.Lattice.Rays
noncomputable section
theorem unit_of_inverse {R : Type*} [CommRing R] {a : R} (b : R) (e : a*b = 1) : IsUnit a :=
  ⟨⟨a,b,e,(mul_comm _ _).trans e⟩,rfl⟩
variable {x y : Point}
theorem ray_zero : ray 0 = 1 := by
  apply act_inj
  rw [map_one]
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext t
  rw [ray_apply,sub_zero]
  rfl

theorem ray_unit (x : Point) : IsUnit (ray x) :=
  unit_of_inverse (ray (-x)) (by rw [← ray_add,add_neg_cancel,ray_zero])

theorem ray_diff (p : 0 < grade x) : IsUnit (1-ray x) :=
  unit_of_inverse _ (along_eq p)

theorem ray_sep (p : grade x < grade y) : IsUnit (ray y-ray x) := by
  have e : ray y-ray x = -(ray x*(1-ray (y-x))) := by
    rw [mul_sub,mul_one,← ray_add,add_sub_cancel,neg_sub]
  rw [e]
  exact ((ray_unit _).mul (ray_diff (by rw [grade_sub];omega))).neg

theorem geometric (p : 0 < grade x) : G (ray x) = along x := by
  apply (ray_diff p).mul_right_cancel
  rw [g_mul (ray_diff p),mul_comm,along_eq p]

theorem edge_up (p : grade x < grade y) :
    edge (ray x) (ray y) = along (y-x) := by
  apply (flip_unit (ray_sep p)).mul_right_cancel
  rw [edge_mul (flip_unit (ray_sep p))]
  have u : 0 < grade (y-x) := by rw [grade_sub];omega
  conv => rhs; rhs; rw [show ray x-ray y = (1-ray (y-x))*ray x by
    rw [sub_mul,one_mul,← ray_add,sub_add_cancel]]
  rw [← mul_assoc,mul_comm (along _),along_eq u,one_mul]

theorem edge_down (p : grade x < grade y) :
    edge (ray y) (ray x) = -ray (y-x)*along (y-x) := by
  apply (ray_sep p).mul_right_cancel
  rw [edge_mul (ray_sep p),← edge_up p,mul_assoc,← neg_sub (ray x) (ray y),
    mul_neg,edge_mul (flip_unit (ray_sep p)),neg_mul_neg,← ray_add,sub_add_cancel]
end
end Explicit.Lattice.Rays
