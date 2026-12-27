import Explicit.RelativeCost
namespace Explicit.Design
open Geometry Real Distribution
noncomputable section
variable {H M k p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem low_test (m : onset H ≤ M) (d : Clear (scale M) p) (a : Label k) :
    |(D.actual l m).W.raw (indicator D a)/(D.actual l m).S.J-1| ≤ 0.000000000000001 := by
  refine D.low_of_progressions l m a _ (fun _ => ap_nn _ _ _ _ _) (actual_discrepancy D m a) ?_
  have v := ap_cost D.large m d (design_span D m a) (D.base_pos a) (levels (scale M))
    (fun _ t => low_level D m a t)
  have e := relative_cost D.large m (D.relative_all m l (D.energy m l).J (by simp))
  exact (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 10^18)).trans
    (e.trans (le_mul_of_one_le_left (D.actual l m).S.jp.le (by linarith [log_ten D.large m])))

theorem low_uniform (h : 10000 ≤ H) (l : 1940400 ≤ log H) (m : onset H ≤ M) :
    ∃ p : ℕ, (p ≠ 1 → p.Prime ∧ H^2 < p) ∧ Clear (scale M) p ∧
      ∀ k : ℕ, ∀ D : Design k H p, ∀ a : Label k,
        |(D.actual l m).W.raw (indicator D a)/(D.actual l m).S.J-1| ≤ 0.000000000000001 := by
  obtain ⟨p,v,d⟩ := uniform_prime h m
  exact ⟨p,v,d,fun _ D => D.low_test l m d⟩
end
end Explicit.Design
