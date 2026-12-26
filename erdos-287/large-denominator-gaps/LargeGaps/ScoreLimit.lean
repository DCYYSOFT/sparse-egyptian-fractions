import LargeGaps.ScoreOn
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Topology
noncomputable section
variable {h g m : ℕ} {L : Lines (Fin h)} {a b δ r u : ℝ} (D : Design L a b δ)

theorem ratio_limit (z : ℕ → ℝ) (C : ℝ)
    (lim : Tendsto (fun N : ℕ => z N * Real.log N ^ h / N) atTop (𝓝 (D.base*C))) :
    Tendsto (fun N => z N / D.total N) atTop (𝓝 (C/fullI δ h)) := by
  have l := lim.div D.total_limit (mul_pos D.base_pos D.shape_ok.ipos).ne'
  rw [mul_div_mul_left _ _ D.base_pos.ne'] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 1] with N hn
  have p := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (show (N:ℝ) ≠ 0 by positivity),
    mul_div_mul_right _ _ (by positivity)]

def rawMean (i : Fin h) (u : ℝ) (v : SmoothLine) (N : ℕ) :=
  mean (D.points N) (D.prob N) (fun n => score N u v (L.eval n i))

def upperMean (i : Fin h) (v : SmoothLine) (N : ℕ) :=
  L.sumSquare D.w D.c a b (D.augment (single i) v) N / D.total N

theorem upper_limit (i : Fin h) (v : ShortWeight m g r) (hr : 0 < r)
    (room : 2*(δ+r)<1) :
    Tendsto (D.upperMean i v.v) atTop (𝓝 (betaWeight δ h * lineEnergy v.v)) := by
  have l := D.aug_limit (single i) v.v hr v.cut (by simpa)
  rw [pow_one] at l
  unfold betaWeight upperMean oneJ
  rw [div_mul_eq_mul_div]
  exact D.ratio_limit _ _ l

theorem raw_le_upper (i : Fin h) (v : SmoothLine) (hu : 0 < u)
    (cut : spacing δ h * 2^scaleCount h ≤ u) :
    ∀ᶠ N : ℕ in atTop, D.rawMean i u v N ≤ D.upperMean i v N := by
  simpa only [rawMean,upperMean,term_one] using D.expected_le (single i) v hu cut

theorem diag_mean (i : Fin h) (v : ShortWeight m g r) (hu : 0 < u)
    (cut : spacing δ h * 2^scaleCount h ≤ u) :
    ∀ᶠ N : ℕ in atTop,
      mean (D.points N) (D.prob N) (fun n => score N u v.v (L.eval n i) ^ 2) ≤
        4^((2:ℝ)/u) * D.upperMean i v.v N := by
  filter_upwards [D.probability,D.raw_le_upper i v.v hu cut,eventually_gt_atTop 1,
    L.value_size D.left (D.left.trans D.room)] with N hp h1 hn sz
  apply le_trans _ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [rawMean,mean,mean,mul_sum]
  apply sum_le_sum
  intro n m
  have b := sz n (mem_filter.mp m).1 i
  rw [sq,mul_left_comm (4^((2:ℝ)/u))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (score_bound v hn hu b.1 b.2) (score_nonneg _ _ _ _)) (hp.2.1 n m)
end
end LargeGaps.Design
