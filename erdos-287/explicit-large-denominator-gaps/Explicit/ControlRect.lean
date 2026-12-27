import Explicit.ControlBox
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps Distribution Products
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable {a b : Label k} (h : a ≠ b) (w : ShortChoice) (g : Mesh)
theorem control_rect (m : onset H ≤ M) (c : Clear (scale M) p) :
    D.Rectangles l m h w g (D.controlCommon l (D.twoOrder h) w m) := by
  intro d x lo hi
  let N := scale M
  let ws := g.box N x
  have t := D.log_pos_scale m
  have y : ws.length = d := by simp [ws,Mesh.box]
  have u : ∀ z ∈ ws, valid N z := by
    intro z i
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp i
    exact (g.cell (x j)).valid (scale_pos D.large m) t
  have v := D.control_scaled l h w m c (fun _ => err_nn _ _ _ _ _ _ _)
    (D.control_box_ap m a ws u (by omega)) _ (D.control_algebra m a ws)
  have r := D.control_box_cost m c a ws u (by omega) (by omega)
  have k : 0 < (D.energy m l).K := (D.actual l m).S.kp
  have s : 0 < √(log (scale M)) := sqrt_pos.mpr t
  have b := relative_box D.large m (D.relative_all m l (D.energy m l).K (by simp))
  have f := (mul_le_mul_of_nonneg_right r s.le).trans b
  have z := mul_le_mul (D.control_bound l (D.twoOrder h) w m c)
    (g.box_section D l m a x lo hi) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,mul_sub] at z
  refine (abs_sub_le _ _ _).trans ((add_le_add v z).trans ?_)
  refine le_trans (b := 1/√(log (scale M)) + 101*(1/√(log (scale M))))
    (add_le_add ?_ le_rfl) ?_
  · rw [div_le_div_iff₀ k s,one_mul]; exact f
  · field_simp; norm_num
end
end Explicit.Design
