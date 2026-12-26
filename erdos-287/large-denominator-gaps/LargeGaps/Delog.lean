import LargeGaps.SmallError
namespace LargeGaps
open Filter
open scoped Topology
variable {a b M : ℝ} {h : ℕ}

theorem log_rel (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log (a*N) / Real.log N) atTop (𝓝 1) := by
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have t := ((tendsto_const_nhds (x := Real.log a)).div_atTop l).add
    (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 1] with N hn
  have p := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  simp only [Function.comp_apply,Real.log_mul ha.ne' (show (N:ℝ) ≠ 0 by positivity),
    add_div,div_self p.ne']

theorem remove_log (x y : ℕ → ℝ) (ha : 0 < a) (hb : 0 < b) (hh : 1 ≤ h)
    (sand : ∀ᶠ N : ℕ in atTop, x N * Real.log (a*N) ≤ y N ∧ y N ≤ x N * Real.log (b*N))
    (lim : Tendsto (fun N : ℕ => y N * Real.log N ^ (h-1) / N) atTop (𝓝 M)) :
    Tendsto (fun N : ℕ => x N * Real.log N ^ h / N) atTop (𝓝 M) := by
  have bound {c : ℝ} (hc : 0 < c) :
      Tendsto (fun N : ℕ => y N / Real.log (c*N) * Real.log N ^ h / N) atTop (𝓝 M) := by
    have u := lim.div (log_rel hc) one_ne_zero
    rw [div_one] at u
    apply u.congr'
    filter_upwards with N
    simp only [Pi.div_apply,div_div_eq_mul_div]
    rw [show Real.log N ^ h = Real.log N ^ (h-1) * Real.log N by rw [← pow_succ,Nat.sub_add_cancel hh]]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (bound hb) (bound ha)
  · filter_upwards [sand,(log_rel hb).eventually (lt_mem_nhds zero_lt_one),
      eventually_gt_atTop 1] with N hs hp hn
    have p := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by simpa using (lt_div_iff₀ p).mp hp)).mpr hs.2) (by positivity)) (by positivity)
  · filter_upwards [sand,(log_rel ha).eventually (lt_mem_nhds zero_lt_one),
      eventually_gt_atTop 1] with N hs hp hn
    have p := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by simpa using (lt_div_iff₀ p).mp hp)).mpr hs.1) (by positivity)) (by positivity)
end LargeGaps
