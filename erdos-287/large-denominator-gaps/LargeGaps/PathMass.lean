import LargeGaps.Response
namespace LargeGaps.Design
open Finset Filter
open scoped Topology
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ η : ℝ} (D : Design L a b δ)

def pathMass (N : ℕ) := ∑ f : D.Paths N, |D.mass N f|

theorem path_mass (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, D.pathMass N ≤ (N:ℝ)^(2*δ+η) := by
  obtain ⟨K,hk,bound⟩ := tensor_bound _ _ (D.narrow_part 2)
  let d := multBase (Fin (h-2))+1
  have lim := ((isLittleO_log_rpow_rpow_atTop (d:ℝ) he).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have t := lim.const_mul (K^2*2^d)
  rw [mul_zero] at t
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    l.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with N u hl hn
  change 1 ≤ Real.log N at hl
  simp only [Function.comp_apply,Real.rpow_natCast,← mul_div_assoc] at u
  have np : (0:ℝ) < N := by positivity
  have v := (div_lt_one (by positivity : 0 < (N:ℝ)^η)).mp u
  apply (paired_total (cutoff D.w (N^2)) bound (D.narrow_part 2) hn).trans
  apply (mul_le_mul_of_nonneg_left (floor_power_bound (by linarith [D.pos] : 0 ≤ 2*δ)
    (by linarith [D.upper]) hn.le hl d) (sq_nonneg K)).trans
  rw [Real.rpow_add np,mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left v.le (Real.rpow_nonneg np.le (2*δ)))
end
end LargeGaps.Design
