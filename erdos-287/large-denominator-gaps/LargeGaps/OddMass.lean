import LargeGaps.OddLine
namespace LargeGaps
open Finset Lines Filter
open scoped Topology
noncomputable section

theorem odd_total :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, (∑ n ∈ Ioc N (2*N), oddWeight N n)*Real.log N ≤ C*N := by
  have h := odd_screen.ordinary (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2)
    (by simp) univ softLine (by norm_num) (by norm_num) soft_narrow
  obtain ⟨C,b⟩ := h.isBoundedUnder_le

  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [b,eventually_gt_atTop 0] with N hn np
  have eq : window 1 2 N = Ioc N (2*N) := by
    rw [window,one_mul,Nat.floor_natCast,← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,Nat.floor_natCast]
  change straight.sumSquare 2 1 1 2 soft N * Real.log N ^ Fintype.card Unit / N ≤ C at hn
  simp only [sumSquare,sample,eq,sum_filter,Fintype.card_unit,pow_one] at hn
  unfold oddWeight selected
  exact (div_le_iff₀ (by positivity : (0:ℝ)<N)).mp (hn.trans (show C ≤ |C|+1 by linarith [le_abs_self C]))

theorem odd_coeff :
    ∀ᶠ N : ℕ in atTop, ∑ f : cutoff 2 (N^2) → Pick Unit,
      |pairedCoeff soft (Real.log N)⁻¹ f| ≤ (N:ℝ)^(1/2:ℝ) := by
  obtain ⟨K,hk,bound⟩ := tensor_bound _ _ soft_narrow
  let d := multBase Unit+1
  have lim := ((isLittleO_log_rpow_rpow_atTop (d:ℝ) (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have t := lim.const_mul (K^2*2^d)
  rw [mul_zero] at t
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    l.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with N u hl hn
  change 1 ≤ Real.log N at hl
  simp only [Function.comp_apply,Real.rpow_natCast,← mul_div_assoc] at u
  have np : (0:ℝ) < N := by positivity
  have v := (div_lt_one (by positivity : 0 < (N:ℝ)^(1/4:ℝ))).mp u
  apply (paired_total (cutoff 2 (N^2)) bound soft_narrow hn).trans
  apply (mul_le_mul_of_nonneg_left (floor_power_bound (by norm_num : (0:ℝ) ≤ 2*(1/8))
    (by norm_num) hn.le hl d) (sq_nonneg K)).trans
  rw [show (1/2:ℝ)=2*(1/8)+1/4 by norm_num,Real.rpow_add np,mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left v.le (Real.rpow_nonneg np.le (2*(1/8))))
end
end LargeGaps
