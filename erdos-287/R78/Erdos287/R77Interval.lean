import Erdos287.Extension
import Erdos287.R77Data

namespace Erdos287.R77
open Erdos287.R9
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

/-- A computable integer candidate for the final floor. -/
def endValue : ℕ := threshold lastPair * (partialExp 600).1 / (partialExp 600).2

private theorem floor_rat (t a b : ℕ) :
    ⌊(t : ℝ) * (a / (b : ℝ))⌋₊ = t*a/b := by
  rw [← mul_div_assoc, ← Nat.cast_mul, Nat.floor_div_eq_div]

/-- Both sides of the R9 exponential bracket give the same natural floor. -/
theorem endValue_floor : endValue = ⌊(threshold lastPair : ℝ) * Real.exp 1⌋₊ := by
  have same : endValue = threshold lastPair * (600*(partialExp 600).1+1) /
      (600*(partialExp 600).2) := by decide +kernel
  obtain ⟨hl,hu⟩ := exp_bracket 600 (by decide)
  apply Nat.le_antisymm
  · simpa only [floor_rat, endValue] using
      Nat.floor_mono (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (threshold lastPair)))
  · rw [same]
    simpa only [floor_rat] using
      Nat.floor_mono (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (threshold lastPair)))

theorem endValue_eq : endValue = ⌊2 * (455308901 : ℝ)^127 * Real.exp 1⌋₊ := by
  rw [endValue_floor]
  change ⌊((2 * 455308901^127 : ℕ) : ℝ) * Real.exp 1⌋₊ = _
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- The first join uses the exact R72 floor. All subsequent joins use
    the smaller rational lower bound for the preceding row. -/
theorem linked : joins R72.rowLimit chain := by decide +kernel

theorem chain_last : lastEnd R72.rowLimit chain = lowerEnd lastPair := by decide +kernel

theorem chain_valid : chain.all (fun r =>
    decide (137 < r.1 ∧ 0 < r.2 ∧ 137 < threshold r ∧ r ≠ finalRow)) := by
  decide +kernel

theorem last_mem : lastPair ∈ chain := by decide +kernel

/-- Include every natural number after the R72 endpoint, even the short
    final portion between the rational lower bound and the exact floor. -/
theorem cover {M : ℕ} (lo : R72.rowLimit < M) (hi : M ≤ endValue) :
    ∃ r ∈ chain, threshold r < M ∧ (M : ℝ) ≤ (threshold r : ℝ) * Real.exp 1 := by
  by_cases small : M ≤ lowerEnd lastPair
  · obtain ⟨r,hr,hlo,hhi⟩ := covers chain linked lo (chain_last.symm ▸ small)
    have valid := of_decide_eq_true (List.all_eq_true.mp chain_valid r hr)
    have ne : r ≠ finalRow := valid.2.2.2
    have hlim : (lowerEnd r : ℝ) ≤ (threshold r : ℝ) * Real.exp 1 := by
      simpa only [rowEnd, ite_eq_right ne] using rowEnd_le_exp r
    exact ⟨r,hr,hlo,(Nat.cast_le.mpr hhi).trans hlim⟩
  · have hle : threshold lastPair ≤ lowerEnd lastPair := by decide +kernel
    rw [endValue_floor] at hi
    exact ⟨lastPair,last_mem,hle.trans_lt (lt_of_not_ge small),
      (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))⟩

#print axioms endValue_eq
#print axioms linked
#print axioms cover
end Erdos287.R77
