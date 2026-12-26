import LargeGaps.Response
namespace LargeGaps
open Filter Finset
noncomputable section

theorem route_scale {η δ r : ℝ} (he : 0 < η) (room : 2*δ+4*r < 2)
    {A : ℕ} (ha : 0 < A) (B W : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q:ℝ) ≤ (N:ℝ)^(2*δ) →
      |(-2*Real.pi)*((B:ℤ)/((A:ℝ)*N))| ≤ 1 ∧
      W*q*⌊(N:ℝ)^r⌋₊^4 ≤ N^2 ∧
      2*((A*(W*q):ℕ):ℝ) ≤ (N:ℝ)^(2*δ+2*η) ∧
      2*((A*(W*q):ℕ):ℝ)*N ≤ (N:ℝ)^(1+2*η)*(W*q:ℕ) := by
  have lim := tendsto_natCast_atTop_atTop (R := ℝ)
  have u := (tendsto_rpow_atTop (by positivity : 0 < 2*η)).comp lim
  have t := (tendsto_rpow_atTop (sub_pos.mpr room)).comp lim
  filter_upwards [lim.eventually (eventually_ge_atTop (2*Real.pi*B)),
    u.eventually (eventually_ge_atTop (2*(A:ℝ)*W)),u.eventually (eventually_ge_atTop (2*(A:ℝ))),
    t.eventually (eventually_ge_atTop (W:ℝ)),eventually_gt_atTop 0] with N h k j y hn q hq
  change 2*Real.pi*B ≤ N at h
  change 2*(A:ℝ)*W ≤ (N:ℝ)^(2*η) at k
  change 2*(A:ℝ) ≤ (N:ℝ)^(2*η) at j
  change (W:ℝ) ≤ (N:ℝ)^(2-(2*δ+4*r)) at y
  have np : (0:ℝ) < N := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · push_cast
    rw [abs_mul,abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_pos Real.pi_pos,abs_of_nonneg (Nat.cast_nonneg B),abs_of_pos (by positivity : (0:ℝ)<A*N),
      ← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact h.trans (le_mul_of_one_le_left np.le (by exact_mod_cast ha))
  · have z : (W:ℝ)*q*⌊(N:ℝ)^r⌋₊^4 ≤ (N:ℝ)^2 := by
      calc
        _ ≤ (N:ℝ)^(2-(2*δ+4*r)) * (N:ℝ)^(2*δ) * ((N:ℝ)^r)^4 := by
          have hf := Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^r)
          gcongr
        _ = _ := by
          rw [← Real.rpow_mul_natCast np.le,← Real.rpow_add np,← Real.rpow_add np]
          norm_num
          ring_nf
          simp
    exact_mod_cast z
  · push_cast
    rw [Real.rpow_add np,mul_comm ((N:ℝ)^(2*δ))]
    calc
      _ = 2*(A:ℝ)*W*q := by ring
      _ ≤ _ := mul_le_mul k hq (by positivity) (by positivity)
  · push_cast
    rw [Real.rpow_add np,Real.rpow_one]
    calc
      _ = N*(2*(A:ℝ))*(W*q) := by ring
      _ ≤ _ := by gcongr
end
end LargeGaps
