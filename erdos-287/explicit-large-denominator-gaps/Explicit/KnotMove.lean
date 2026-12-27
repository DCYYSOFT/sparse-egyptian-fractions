import Explicit.SmoothMain
namespace Explicit.Lattice.Rays
open Mark
noncomputable section
variable {m r n : ℕ} {i j k l I : ℤ} {x y z w X : ℝ}

theorem room.nodes (q : Fine m) (h : room m r x y z w) (a : node m x i)
    (b : node m y j) (c : node m z k) (d : node m w l) : i+j+k+l ≤ 2*(r:ℤ) := by
  unfold room at h
  exact_mod_cast (show (i:ℝ)+j+k+l ≤ 2*r by
    linarith only [a.size q,b.size q,c.size q,d.size q,h])

theorem node.absolute (a : node m x i) : |(i:ℝ)/m| ≤ 1 := a.left

theorem knot_move (q : Fine m) (h : room m r x y z w) (a : node m x i)
    (b : node m y j) (c : node m z k) (d : node m w l)
    (v : 0 < n) (u : |i-I| ≤ 2*(n:ℤ)) (p : node m X I) :
    |scaled m r (knot i) (knot j) (knot k) (knot l)-
      density (phase (i+j+k+l)) (I/m) (j/m) (k/m) (l/m)| ≤ 49*((n:ℝ)/m) := by
  have e := scaled_moment q.pos (a.upper q) (b.upper q) (c.upper q) (d.upper q)
    (room.nodes q h a b c d)
  have f : (0:ℝ) < m := Nat.cast_pos.mpr q.pos
  have t : Close 1 (2*((n:ℝ)/m)) (i/m) (I/m) := by
    refine ⟨a.left,p.left,?_⟩
    rw [← sub_div,abs_div,abs_of_pos f,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast u) f.le
  have g (s : ℝ) (r : |s| ≤ 1) : Close 1 (2*((n:ℝ)/m)) s s :=
    ⟨r,r,by rw [sub_self,abs_zero];positivity⟩
  obtain ⟨o,d'⟩ := phase_range (i+j+k+l)
  have y' := (density_lip o d' t (g _ b.left) (g _ c.left) (g _ d.left)).gap
  have y1 : (1:ℝ) ≤ n*m := by exact_mod_cast Nat.mul_pos v q.pos
  have s : 3/(m:ℝ)^2 ≤ 3*((n:ℝ)/m) := by
    field_simp
    linarith
  exact (abs_sub_le _ _ _).trans ((add_le_add e y').trans (by linarith only [s]))
end
end Explicit.Lattice.Rays
