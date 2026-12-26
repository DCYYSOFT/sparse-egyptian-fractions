import LargeGaps.LocalMeans
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Topology
noncomputable section
variable {h g m k : ℕ} {L : Lines (Fin h)} {a b δ r u : ℝ} (D : Design L a b δ)

theorem diag_high (v : ShortWeight m g r) (hr : 0 < r) (room : 2*(δ+r)<1)
    (hu : 0 < u) (cut : spacing δ h * 2^scaleCount h ≤ u) (hk : 0 < k)
    (i : Fin h) (η : ℝ) (he : 0 < η) :
    ∀ᶠ N in atTop, (k:ℝ) * (mean (D.points N) (D.prob N)
      (fun n => score N u v.v (L.eval n i)^2) / (k * betaWeight δ h)^2) ≤
        4^((2:ℝ)/u) * lineEnergy v.v / (k * betaWeight δ h) + η := by
  have p := D.beta_pos
  have t := (((D.upper_limit i v hr room).const_mul (4^((2:ℝ)/u))).div_const
    ((k * betaWeight δ h)^2)).const_mul (k:ℝ)
  have eq : (k:ℝ)*(4^((2:ℝ)/u)*(betaWeight δ h * lineEnergy v.v)/(k*betaWeight δ h)^2) =
      4^((2:ℝ)/u)*lineEnergy v.v/(k*betaWeight δ h) := by field_simp
  rw [eq] at t
  filter_upwards [D.diag_mean i v hu cut,t.eventually (gt_mem_nhds
    (lt_add_of_pos_right _ he))] with N h1 h2
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (sq_nonneg _))
    (Nat.cast_nonneg k)).trans h2.le
end
end LargeGaps.Design
