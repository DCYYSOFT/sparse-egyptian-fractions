import Explicit.SectionScales
namespace Explicit.Design
open Geometry Finset LargeGaps Real
noncomputable section
variable {k H d p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem section_floor (h : d ≤ 2) :
    (1/(H:ℝ)^3)^H/2 * (1/H)^2 ≤ D.sectionCore l d := by
  let s : Slice (unitLength H) (cutoff H) := D.slice l
  have a := s.d_floor D.large l
  have g := D.large
  have c : 1 ≤ (H:ℝ) := by exact_mod_cast D.dim_pos
  have b : 1/(H:ℝ) ≤ s.A^2/s.D := s.profile_floor D.size D.k_pos l
  have z := core_algebra (D := s.D) (A := s.A) (Z := 1) (t := s.retainedPart D.cut d)
    s.d_pos (show d ≤ H by omega)
  rw [one_mul,one_mul] at z
  refine le_trans ?_ z.le
  apply mul_le_mul _ _ (sq_nonneg _) (mul_nonneg (pow_nonneg s.d_pos.le _)
    (s.retained_bounds D.cut D.dim_pos l h).pos.le)
  · rw [div_eq_mul_one_div]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) a _)
      (by linarith [(s.retained_bounds D.cut D.dim_pos l h).1]) (by norm_num) (pow_nonneg s.d_pos.le _)
  · exact (pow_le_pow_of_le_one (by positivity : 0 ≤ 1/(H:ℝ))
      (one_div_le_one_div_of_le zero_lt_one c |>.trans (by norm_num)) h).trans
      (pow_le_pow_left₀ (by positivity) b _)
end
end Explicit.Design
