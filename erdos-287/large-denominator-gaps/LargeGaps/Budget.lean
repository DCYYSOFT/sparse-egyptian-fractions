import LargeGaps.Coordinates
namespace LargeGaps
open Filter
open scoped Topology

/-- Enough room for the roughness cut, the diagonal and the two-coordinate
error. In particular the diagonal constant can be fixed after u is chosen. -/
theorem choose_cut {D Cv t δ r : ℝ}
    (_hD : 0 < D) (_hv : 0 ≤ Cv) (ht : 0 < t)
    (support : 2*δ+2*r < 1) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ 2*δ+2*r+u < 1 ∧ 2*D*Cv*u^2 < t^2/4 := by
  have lim : Tendsto (fun x : ℝ => 2*D*Cv*x^2) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun x : ℝ => 2*D*Cv*x^2) := by fun_prop
    simpa [ContinuousWithinAt] using (hh.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact (show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u ∧ u < 1 ∧ 2*δ+2*r+u < 1 ∧
      2*D*Cv*u^2 < t^2/4 from by
    filter_upwards [self_mem_nhdsWithin, h0.eventually (gt_mem_nhds zero_lt_one),
      h0.eventually (gt_mem_nhds (sub_pos.mpr support)),
      lim.eventually (gt_mem_nhds (by positivity : 0 < t^2/4))] with u hp a b c
    exact ⟨hp,a,by change u < 1-(2*δ+2*r) at b;linarith,c⟩).exists

theorem large_k {D Cv t u A : ℝ} {scale corr : ℕ → ℝ}
    (ht : 0 < t) (cut : 2*D*Cv*u^2 < t^2/4)
    (grow : Tendsto scale atTop atTop)
    (factor : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, corr k ≤ 1+η) :
    ∀ᶠ k in atTop, A / scale k + D^2*corr k - 2*D*(D-Cv*u^2) + D^2 < t^2 := by
  have lim : Tendsto (fun k => A / scale k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow
  have q : 0 < t^2/(4*(D^2+1)) := by positivity
  filter_upwards [lim.eventually (gt_mem_nhds (by positivity : 0 < t^2/4)),
    factor _ q] with k h1 h2
  change A / scale k < t^2/4 at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg D)
  have h4 := (div_mul_cancel₀ (t^2) (by positivity : 4*(D^2+1) ≠ 0))
  linarith [sq_nonneg t]

theorem large_N {D t d l b : ℝ} {P A L B : ℕ → ℝ} (k : ℕ)
    (ht : 0 < t) (hD : 0 < D)
    (room : d + b - 2*D*l + D^2 < t^2)
    (first : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, 1-η ≤ k * P n)
    (lower : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, l-η ≤ k * L n)
    (diag : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, k * A n ≤ d+η)
    (off : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (k : ℝ)^2 * B n ≤ b+η) :
    ∀ᶠ n in atTop, 1-t ≤ k * P n ∧
      k * A n + (k : ℝ)^2 * B n - 2*D*(k * L n) + D^2 ≤ t^2 := by
  let e := (t^2-(d+b-2*D*l+D^2))/(2+2*D)
  have he : 0 < e := div_pos (sub_pos.mpr room) (by positivity)
  have eq : e*(2+2*D) = t^2-(d+b-2*D*l+D^2) := div_mul_cancel₀ _ (by positivity)
  filter_upwards [first _ ht,lower _ he,diag _ he,off _ he] with n p h a x
  exact ⟨p,by linarith [mul_le_mul_of_nonneg_left h hD.le]⟩
end LargeGaps
