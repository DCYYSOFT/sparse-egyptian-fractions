import LargeGaps.SmallError
import LargeGaps.Rounding
namespace LargeGaps
open Finset Filter
open scoped Topology
noncomputable section
variable {w : ℕ} {r u K : ℝ}

theorem cutoff_card (w B : ℕ) : (cutoff w B).card ≤ B := by
  apply le_trans _ (show (Icc 1 B).card ≤ B by simp)
  apply card_le_card_of_injOn Subtype.val
  · exact fun p hp => mem_Icc.mpr ⟨p.property.1.pos,Nat.le_of_lt_succ (mem_range.mp (mem_subtype.mp hp))⟩
  · exact Subtype.val_injective.injOn

theorem pool_error (hr : 0 ≤ r) (hu : 0 < u) (room : r+u < 1)
    (d h : ℕ) (hk : 0 ≤ K) (F : ℕ → Above w → ℝ)
    (est : ∀ᶠ N : ℕ in atTop, ∀ p, let Q := ⌊(N:ℝ)^r⌋₊
      |F N p| ≤ K * (Q*(1+Real.log Q)^d)) :
    Tendsto (fun N : ℕ => (∑ p ∈ cutoff w ⌊(N:ℝ)^u⌋₊, F N p) * Real.log N ^ h / N)
      atTop (𝓝 0) := by
  apply normalized_error (by positivity) room d h K hk
  filter_upwards [est,eventually_ge_atTop 1] with N he hn
  let Q := ⌊(N:ℝ)^r⌋₊
  let R := ⌊(N:ℝ)^(r+u)⌋₊
  let P := cutoff w ⌊(N:ℝ)^u⌋₊
  have np : (1:ℝ) ≤ N := by exact_mod_cast hn
  have qp : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow np hr)
  have le : Q ≤ R := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le np (by linarith))
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast qp
  have m : P.card * Q ≤ R := by
    apply Nat.le_floor
    rw [Nat.cast_mul,add_comm r u,Real.rpow_add (by positivity)]
    exact mul_le_mul ((Nat.cast_le.mpr (cutoff_card _ _)).trans (Nat.floor_le (by positivity)))
      (Nat.floor_le (by positivity)) (by positivity) (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun p _ => he p)).trans
  rw [sum_const,nsmul_eq_mul,mul_left_comm,← mul_assoc (P.card:ℝ),← Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ hk
  have lp := Real.log_nonneg hq
  gcongr
end
end LargeGaps
