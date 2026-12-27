import Explicit.ShapeLip
namespace Explicit.Lattice.Rays
noncomputable section

theorem density_div (β i j k l : ℝ) {m : ℝ} (p : 0 ≤ m) :
    density β (i/m) (j/m) (k/m) (l/m) = density β i j k l/m^3 := by
  have z (x : ℝ) : max (x/m) 0 = max x 0/m := by
    simpa only [zero_div] using max_div_div_right p x 0
  unfold density network clamped shape
  simp only [min_div_div_right p,max_div_div_right p,z,← add_div,← sub_div,
    ← mul_div_assoc,div_pow]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem phase_mean (s : ℤ) (i j k l : ℝ) :
    (density (phase s) i j k l+density (phase (s-1)) i j k l)/2 =
      density (1/96) i j k l := by
  have e (x y : ℝ) : (x+phase s*y+(x+phase (s-1)*y))/2 = x+1/96*y := by
    linear_combination y/2*phase_step s
  exact e _ _

theorem scaled_moment {m r : ℕ} (p : 0 < m) {i j k l : ℤ}
    (a : i ≤ m) (b : j ≤ m) (c : k ≤ m) (d : l ≤ m) (t : i+j+k+l ≤ 2*(r:ℤ)) :
    |moment r i j k l/(m:ℝ)^3-density (phase (i+j+k+l)) (i/m) (j/m) (k/m) (l/m)| ≤
      3/(m:ℝ)^2 := by
  have h := knot_order r i j k l m (by omega) a b c d t
  push_cast at h
  rw [density_div _ _ _ _ _ (by positivity),← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < m^3)]
  exact (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ m^3)).trans_eq (by
    have : (m:ℝ) ≠ 0 := by positivity
    field_simp)
end
end Explicit.Lattice.Rays
