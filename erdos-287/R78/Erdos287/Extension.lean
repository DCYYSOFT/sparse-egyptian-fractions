import Erdos287.FiniteR9
import Erdos287.ExtensionEndpoint

/- The only imported prefix theorem used for the join is the original
   finite_R9. The incremental proof uses no prefix or analytic hypothesis. -/
namespace Erdos287.R72
open Finset Erdos287.R9

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

/-- The full interval available from the extra row. -/
def rowLimit : ℕ := W * (partialExp 600).1 / (partialExp 600).2

private theorem floor_rat (t a b : ℕ) :
    ⌊(t : ℝ) * (a / (b : ℝ))⌋₊ = t*a/b := by
  rw [← mul_div_assoc, ← Nat.cast_mul, Nat.floor_div_eq_div]

theorem rowLimit_eq : rowLimit = ⌊2 * (117348821 : ℝ)^127 * Real.exp 1⌋₊ := by
  have same : rowLimit = W * (600*(partialExp 600).1+1)/(600*(partialExp 600).2) := by
    decide +kernel
  obtain ⟨hl,hu⟩ := exp_bracket 600 (by decide)
  have he : rowLimit = ⌊(W : ℝ) * Real.exp 1⌋₊ := by
    apply Nat.le_antisymm
    · simpa only [floor_rat, rowLimit] using
        Nat.floor_mono (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg W))
    · rw [same]
      simpa only [floor_rat] using
        Nat.floor_mono (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg W))
  rw [he]
  change ⌊((2 * 117348821^127 : ℕ) : ℝ) * Real.exp 1⌋₊ = _
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem join_order :
    ⌊2 * Real.exp 1 * (116946569 : ℝ)^127⌋₊ <
        ⌊2 * (116946569 : ℝ)^127 * Real.exp (40157/40000)⌋₊ ∧
    ⌊2 * (116946569 : ℝ)^127 * Real.exp (40157/40000)⌋₊ <
        ⌊2 * (117348821 : ℝ)^127 * Real.exp 1⌋₊ := by
  rw [← endpoint_eq, ← extension_eq, ← rowLimit_eq]
  exact ⟨endpoint_order.2.1, by decide +kernel⟩

/-- The interval above R9, all the way to the full new row bound. -/
theorem row_increment (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hu : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (lo : ⌊2 * Real.exp 1 * (116946569 : ℝ)^127⌋₊ < s ⟨k-1, by omega⟩)
    (hi : s ⟨k-1, by omega⟩ ≤ ⌊2 * (117348821 : ℝ)^127 * Real.exp 1⌋₊) :
    3 ≤ max_gap k s := by
  classical
  by_contra hg
  let M := s ⟨k-1, by omega⟩
  obtain ⟨_,bounds,unit,cross⟩ := counterexample hk s hs h0 hu hg
  have above : W < M := endpoint_order.1.trans_lt (endpoint_eq.symm ▸ lo)
  have upper : (M : ℝ) ≤ (W : ℝ)*Real.exp 1 := by
    change (M : ℝ) ≤ ((2 * 117348821^127 : ℕ) : ℝ) * Real.exp 1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  exact extra_excludes above upper (univ.image s) bounds unit cross

/-- Exactly the requested incremental interval, lower end open and upper end closed. -/
theorem increment (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hu : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (lo : ⌊2 * Real.exp 1 * (116946569 : ℝ)^127⌋₊ < s ⟨k-1, by omega⟩)
    (hi : s ⟨k-1, by omega⟩ ≤ ⌊2 * (116946569 : ℝ)^127 * Real.exp (40157/40000)⌋₊) :
    3 ≤ max_gap k s :=
  row_increment k hk s hs h0 hu lo (hi.trans join_order.2.le)

/-- The requested inclusive composition, with the same Fin-indexed hypotheses
    and gap definition as the original theorem. -/
theorem finite_R72 (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hu : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (hi : s ⟨k-1, by omega⟩ ≤ ⌊2 * (116946569 : ℝ)^127 * Real.exp (40157/40000)⌋₊) :
    3 ≤ max_gap k s := by
  rcases le_or_gt (s ⟨k-1, by omega⟩) ⌊2 * Real.exp 1 * (116946569 : ℝ)^127⌋₊ with h | h
  · exact finite_R9 k hk s hs h0 hu h
  · exact increment k hk s hs h0 hu h hi

/-- The same direct certificate gives this stronger inclusive corollary. -/
theorem finite_extra_row (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hu : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (hi : s ⟨k-1, by omega⟩ ≤ ⌊2 * (117348821 : ℝ)^127 * Real.exp 1⌋₊) :
    3 ≤ max_gap k s := by
  rcases le_or_gt (s ⟨k-1, by omega⟩) ⌊2 * Real.exp 1 * (116946569 : ℝ)^127⌋₊ with h | h
  · exact finite_R9 k hk s hs h0 hu h
  · exact row_increment k hk s hs h0 hu h hi

#print axioms rowLimit_eq
#print axioms join_order
#print axioms row_increment
#print axioms increment
#print axioms finite_R72
#print axioms finite_extra_row
end Erdos287.R72
