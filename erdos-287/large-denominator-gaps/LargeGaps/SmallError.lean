import LargeGaps.LogScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace LargeGaps
open Filter
open scoped Topology
noncomputable section

theorem polylog_zero {r : ℝ} (hr : r < 1) (d : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^r * (Real.log N)^d / N) atTop (𝓝 0) := by
  have lim := ((isLittleO_log_rpow_rpow_atTop (d:ℝ) (sub_pos.mpr hr)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with N h
  simp only [Function.comp_apply,Real.rpow_natCast,Real.rpow_sub (by positivity : (0:ℝ)<N),
    Real.rpow_one,div_div_eq_mul_div,mul_comm]

theorem floor_power_bound {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) {N : ℕ}
    (hn : 1 ≤ N) (hl : 1 ≤ Real.log N) (d : ℕ) :
    let Q := ⌊(N:ℝ)^r⌋₊
    Q*(1+Real.log Q)^d ≤ (N:ℝ)^r * (2*Real.log N)^d := by
  intro Q
  have n : (1:ℝ) ≤ N := by exact_mod_cast hn
  have low : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow n hr)
  have up : (Q:ℝ) ≤ (N:ℝ)^r := Nat.floor_le (by positivity)
  have q : (1:ℝ) ≤ Q := by exact_mod_cast low
  have z := Real.log_le_log (by linarith : 0 < (Q:ℝ))
    (up.trans (by simpa using Real.rpow_le_rpow_of_exponent_le n hu : (N:ℝ)^r ≤ N))
  exact mul_le_mul up (pow_le_pow_left₀ (by linarith [Real.log_nonneg q]) (by linarith) _)
    (pow_nonneg (by linarith [Real.log_nonneg q]) _) (by positivity)

theorem normalized_error {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (d m : ℕ)
    (K : ℝ) (hk : 0 ≤ K) (E : ℕ → ℝ)
    (h : ∀ᶠ N : ℕ in atTop, let Q := ⌊(N:ℝ)^r⌋₊
      |E N| ≤ K * (Q*(1+Real.log Q)^d)) :
    Tendsto (fun N => E N * Real.log N ^ m / N) atTop (𝓝 0) := by
  have u := (polylog_zero hu (d+m)).const_mul (K*2^d)
  rw [mul_zero] at u
  apply squeeze_zero_norm' _ u
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,l.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with N hN hl hn
  change 1 ≤ Real.log N at hl
  have p : 0 ≤ Real.log N := by linarith
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (pow_nonneg p m),abs_of_nonneg (show 0 ≤ (N:ℝ) by positivity)]
  have b := hN.trans (mul_le_mul_of_nonneg_left (floor_power_bound hr hu.le hn hl d) hk)
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b (pow_nonneg p m))
    (Nat.cast_nonneg N)).trans
  rw [pow_add,mul_pow]
  exact le_of_eq (by ring)
end
end LargeGaps
