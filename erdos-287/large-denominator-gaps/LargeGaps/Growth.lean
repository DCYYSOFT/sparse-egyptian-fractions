import LargeGaps.Shape
namespace LargeGaps
open Filter
open scoped Topology
noncomputable section
variable {g k h : ℕ} {δ : ℝ}

def weightScale (g : ℕ) (δ : ℝ) (k : ℕ) : ℝ := k * betaWeight δ (g*k)

theorem scale_bound (hg : 0 < g) (hk : 0 < k) (hd : 0 < δ) (hl : 0 < depth (g*k)) :
    δ/(32*g*baseEnergy) * depth (g*k) ≤ weightScale g δ k := by
  have hp := Nat.mul_pos hg hk
  have s := shape hd hp hl
  have a := spacing_pos hd hp hl
  have b := baseEnergy_pos
  have p := s.dpos
  apply le_trans _ (mul_le_mul_of_nonneg_left (beta_lower hp hl s) (Nat.cast_nonneg k))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have u : perIndex δ (g*k) ≤ baseEnergy/spacing δ (g*k)*2 :=
    mul_le_mul_of_nonneg_left (total_two _) (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ δ/(32*g*baseEnergy) * depth (g*k))).trans
  unfold spacing scaleCount
  rw [Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by field_simp; ring)

theorem scale_grows (hg : 0 < g) (hd : 0 < δ) :
    Tendsto (weightScale g δ) atTop atTop := by
  have b := baseEnergy_pos
  apply tendsto_atTop_mono' atTop _ ((depth_real hg).const_mul_atTop
    (show 0 < δ/(32*g*baseEnergy) by positivity))
  filter_upwards [eventually_gt_atTop 0,(depth_grows hg).eventually (eventually_gt_atTop 0)]
    with k hk hl
  exact scale_bound hg hk hd hl

theorem correlation_eventually (hg : 0 < g) (hd : 0 < δ) (η : ℝ) (he : 0 < η) :
    ∀ᶠ k in atTop, correlation δ (g*k) ≤ 1+η := by
  have q : Tendsto (fun k => 1/(1-loss (g*k))^2) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).div
      (((tendsto_const_nhds (x := (1:ℝ))).sub (loss_limit hg)).pow 2) (by norm_num)
    rw [sub_zero,one_pow,div_one] at h
    exact h
  filter_upwards [q.eventually (gt_mem_nhds (by linarith : (1:ℝ) < 1+η)),
    eventually_ge_atTop 2,(depth_grows hg).eventually (eventually_gt_atTop 0)] with k hk h hl
  have hp := h.trans (Nat.le_mul_of_pos_left k hg)
  exact (correlation_upper hp hl (shape hd (by omega) hl)).trans (le_of_lt hk)

theorem coord_small (hg : 0 < g) (hd : 0 < δ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ k in atTop, spacing δ (g*k)*2^scaleCount (g*k) < u := by
  have q : Tendsto (fun k => δ/(8*(depth (g*k):ℝ)^3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp (depth_real hg))).const_mul_atTop
      (by norm_num : (0:ℝ)<8))
  filter_upwards [q.eventually (gt_mem_nhds hu),eventually_gt_atTop 0,
    (depth_grows hg).eventually (eventually_gt_atTop 0)] with k hk hp hl
  exact lt_of_le_of_lt (spacing_width hd (Nat.mul_pos hg hp) hl) hk
end
end LargeGaps
