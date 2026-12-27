import Explicit.Profile
namespace Explicit
noncomputable section
def Concentrated (x : ℝ) := 0.999999999999999999 ≤ x ∧ x ≤ 1
namespace Concentrated
variable {x y z : ℝ}
theorem pos (h : Concentrated x) : 0 < x := by linarith [h.1]

theorem pair (h : Concentrated x) (g : Concentrated y) :
    0.999999999999999998 ≤ x*y ∧ x*y ≤ 1 := by
  constructor
  · exact le_trans (by norm_num) (mul_le_mul h.1 g.1 (by norm_num) h.pos.le)
  · exact (mul_le_mul h.2 g.2 g.pos.le (by norm_num)).trans (by norm_num)

theorem corr (a : Concentrated x) (b : Concentrated y) (c : Concentrated z) :
    |z*x/y^2-1| ≤ 0.000000000000000003 := by
  have a' := c.pair a
  have b' := b.pair b
  rw [sq,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (mul_pos b.pos b.pos),
    div_le_iff₀ (mul_pos b.pos b.pos)]
  constructor <;> linarith

theorem beta (a : Concentrated x) (b : Concentrated y) {d : ℝ} (p : 0 ≤ d)
    (q : d ≤ 0.00000000000001) :
    0.999999999999999999*d ≤ y*d/x ∧ y*d/x ≤ 0.000000000001 := by
  rw [le_div_iff₀ a.pos,div_le_iff₀ a.pos]
  constructor
  · exact (mul_le_of_le_one_right (by positivity) a.2).trans (mul_le_mul_of_nonneg_right b.1 p)
  · linarith [mul_le_of_le_one_left p b.2,a.1]
end Concentrated
end
end Explicit
