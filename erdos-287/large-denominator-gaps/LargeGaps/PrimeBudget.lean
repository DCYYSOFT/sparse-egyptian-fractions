import LargeGaps.PrimeHarmonic
namespace LargeGaps
open Finset Filter
noncomputable section
variable {w h N : ℕ} {u : ℝ}

theorem prime_budget (hw : 2*h ≤ w) (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop, ∑ p ∈ cutoff w ⌊(N:ℝ)^u⌋₊,
      (Real.log p.val/Real.log N)^2 / ((p.val:ℝ)-h) ≤ 8*u^2 := by
  have t := (tendsto_rpow_atTop hu).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [t.eventually (eventually_ge_atTop 2),eventually_gt_atTop 1] with N hn np
  have l := Real.log_pos (show (1:ℝ)<N by exact_mod_cast np)
  let B := ⌊(N:ℝ)^u⌋₊
  have b : 2 ≤ B := Nat.le_floor (by simpa using hn)
  have upper : Real.log B ≤ u * Real.log N := by
    rw [← Real.log_rpow (by positivity : 0 < (N:ℝ))]
    exact Real.log_le_log (by positivity) (Nat.floor_le (by positivity))
  have a := (prime_harmonic w b).trans (mul_le_mul_of_nonneg_left upper (by norm_num))
  apply le_trans _ (show 2*u/Real.log N * (4*(u*Real.log N)) ≤ 8*u^2 by
    exact le_of_eq (by field_simp; ring))
  apply le_trans _ (mul_le_mul_of_nonneg_left a (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have le : p.val ≤ B := Nat.le_of_lt_succ (mem_range.mp (mem_subtype.mp hp))
  have pp := p.property.1.pos
  have big : 2*(h:ℝ) < p.val := by exact_mod_cast hw.trans_lt p.property.2
  have c : 0 < (p.val:ℝ)-h := by linarith
  have lp := Real.log_nonneg (show (1:ℝ) ≤ p.val by exact_mod_cast pp)
  have ll := (Real.log_le_log (by positivity : (0:ℝ)<p.val) (Nat.cast_le.mpr le)).trans upper
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ll (Nat.cast_nonneg p.val),
    mul_le_mul_of_nonneg_left big.le (show 0 ≤ u*Real.log N by positivity)]
end
end LargeGaps
