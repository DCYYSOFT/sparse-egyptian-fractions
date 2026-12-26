import LargeGaps.MeanLimit
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*}

def cutoff (w B : ℕ) : Finset (Above w) :=
  (range (B+1)).subtype (fun p => p.Prime ∧ w < p)

theorem cutoff_covers (w B : ℕ) : Covers (cutoff w B) B :=
  fun _ h => mem_subtype.mpr (mem_range.mpr (Nat.lt_succ_of_le h))

def upperSupport (F : (ι → ℝ) → ℂ) (s : ℝ) :=
  ∀ r, (∀ i, 0 ≤ r i) → F r ≠ 0 → ∀ i, r i ≤ s

theorem log_bound {F : (ι → ℝ) → ℂ} {s t : ℝ} (hf : upperSupport F s)
    (ht : 0 < t) (r : ι → ℕ) (h : F (fun i => t*Real.log (r i)) ≠ 0) (i : ι) :
    r i ≤ ⌈Real.exp (s/t)⌉₊ := by
  have a (j : ι) : 0 ≤ t*Real.log (r j) := by
    by_cases e : r j = 0
    · simp [e]
    exact mul_nonneg ht.le (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e))
  have b : Real.log (r i) ≤ s/t := (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact hf _ a h i)
  by_cases e : r i = 0
  · simp [e]
  have bound := Real.exp_le_exp.mpr b
  rw [Real.exp_log (by positivity)] at bound
  exact_mod_cast bound.trans (Nat.le_ceil _)
end
end LargeGaps
