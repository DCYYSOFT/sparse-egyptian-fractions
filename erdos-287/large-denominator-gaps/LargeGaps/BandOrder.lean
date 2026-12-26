import LargeGaps.BandCompare
namespace LargeGaps.Design
open Filter
open scoped Topology
noncomputable section
variable {h R : ℕ} {L : Lines (Fin h)} {a b δ l u v r : ℝ} (D : Design L a b δ)

theorem outer_order (i : Fin h) (F : LogBand l u v r) (lp : 0 < l) (lu : l < u)
    (uv : u < v) (vr : v < r) (br : b ≤ R) (rr : r ≤ R)
    (left : u < L.A i*a) (right : L.A i*b < v) :
    ∀ᶠ N : ℕ in atTop, D.scaledLog i N ≤ D.compareLog i F.ψ R l r r (L.A i*a) N := by
  have cp := (lp.trans lu).trans left
  have sp := D.line_pos i
  filter_upwards [D.outer_sharp i F br left right,D.factor_limit.eventually (lt_mem_nhds D.factor_pos),
    (log_rel cp).eventually (lt_mem_nhds zero_lt_one),eventually_gt_atTop 1] with N g p q n
  have np : 0 < N := by omega
  have m := (F.mass lp lu uv vr rr np).2
  have lN := Real.log_pos (show (1:ℝ) < N by exact_mod_cast n)
  rw [compareLog,le_div_iff₀ q,← sub_le_iff_le_add',D.scaled_identity]
  apply le_trans (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g) (by positivity)))
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right m (by positivity)) p.le

theorem inner_order (i : Fin h) (F : LogBand l u v r) (lp : 0 < l) (lu : l < u)
    (uv : u < v) (vr : v < r) (br : b ≤ R) (rr : r ≤ R)
    (left : L.A i*a < l) (right : r < L.A i*b) :
    ∀ᶠ N : ℕ in atTop, D.compareLog i F.ψ R u v u (L.A i*b) N ≤ D.scaledLog i N := by
  have cp := (((lp.trans lu).trans uv).trans vr).trans right
  have sp := D.line_pos i
  filter_upwards [D.inner_sharp i F br left right,D.factor_limit.eventually (lt_mem_nhds D.factor_pos),
    (log_rel cp).eventually (lt_mem_nhds zero_lt_one),eventually_gt_atTop 1] with N g p q n
  have np : 0 < N := by omega
  have m := (F.mass lp lu uv vr rr np).1
  have lN := Real.log_pos (show (1:ℝ) < N by exact_mod_cast n)
  rw [compareLog,div_le_iff₀ q,← le_sub_iff_add_le',D.scaled_identity]
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr g) (by positivity)))
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right m (by positivity)) p.le
end
end LargeGaps.Design
