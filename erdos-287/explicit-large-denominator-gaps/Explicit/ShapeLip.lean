import Explicit.ClosePair
namespace Explicit.Lattice.Rays
noncomputable section
variable {e β i j k l i' j' k' l' : ℝ}

theorem Close.cube (p : Close 4 (4*e) i j) : Close 64 (192*e) (i^3) (j^3) := by
  simp only [pow_succ,pow_zero,one_mul]
  exact ((p.mul p).mul p).widen (by norm_num) (by linarith)

theorem shape_lip (p : 0 ≤ β) (q : β ≤ 1/48)
    (a : Close 1 e i i') (b : Close 1 e j j') (c : Close 1 e k k') (d : Close 1 e l l') :
    Close 8 (23*e) (shape β i j k l) (shape β i' j' k' l') := by
  have t := (abs_nonneg _).trans a.gap
  have x := ((((c.sub d).add b).add a).clamp).widen
    (by norm_num : (1:ℝ)+1+1+1 ≤ 4) (by linarith : e+e+e+e ≤ 4*e)
  have y := ((((c.sub d).add b).sub a).clamp).widen
    (by norm_num : (1:ℝ)+1+1+1 ≤ 4) (by linarith : e+e+e+e ≤ 4*e)
  have z : Close 4 (4*e) (2*i) (2*i') := by
    rw [two_mul,two_mul]
    exact (a.add a).widen (by norm_num) (by linarith)
  have u : Close ((24:ℝ)⁻¹) 0 ((24:ℝ)⁻¹) ((24:ℝ)⁻¹) := by constructor <;> norm_num
  have v : Close (1/48) 0 β β := ⟨by rwa [abs_of_nonneg p],by rwa [abs_of_nonneg p],by simp⟩
  unfold shape
  simp only [div_eq_inv_mul]
  exact ((((c.mul b).mul a).sub (u.mul (x.cube.sub y.cube))).add
    (v.mul (z.lower x).cube)).widen (N := 8) (f := 23*e) (by norm_num) (by linarith)

theorem density_lip (p : 0 ≤ β) (q : β ≤ 1/48)
    (a : Close 1 e i i') (b : Close 1 e j j') (c : Close 1 e k k') (d : Close 1 e l l') :
    Close 8 (23*e) (density β i j k l) (density β i' j' k' l') := by
  have u := a.lower b
  have v := a.upper b
  have w := c.lower d
  have z := c.upper d
  exact shape_lip p q (u.lower w).clamp ((u.upper w).lower (v.lower z)).clamp
    ((u.upper w).upper (v.lower z)).clamp (v.upper z).clamp
end
end Explicit.Lattice.Rays
