import Erdos287.R77Interval
import Erdos287.R77Primes

namespace Erdos287.R77
open Finset Erdos287.R9
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

/-- Every largest denominator strictly past V through the last exact floor. -/
theorem increment (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hu : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (lo : ⌊2 * (117348821 : ℝ)^127 * Real.exp 1⌋₊ < s ⟨k-1, by omega⟩)
    (hi : s ⟨k-1, by omega⟩ ≤ ⌊2 * (455308901 : ℝ)^127 * Real.exp 1⌋₊) :
    3 ≤ max_gap k s := by
  classical
  by_contra hg
  obtain ⟨_,bounds,unit,cross⟩ := counterexample hk s hs h0 hu hg
  rw [← R72.rowLimit_eq] at lo
  rw [← endValue_eq] at hi
  obtain ⟨r,hr,hlo,hhi⟩ := cover lo hi
  have valid := of_decide_eq_true (List.all_eq_true.mp chain_valid r hr)
  obtain ⟨base,top⟩ := certified_chain r hr
  exact R72.row_interval (q := r.1) (r := r.2) base valid.2.1 valid.1 top
    valid.2.2.1 hlo hhi (univ.image s) bounds unit cross

/-- The complete contiguous range. The lower branch includes V itself. -/
theorem finite_R77 (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hu : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (hi : s ⟨k-1, by omega⟩ ≤ ⌊2 * (455308901 : ℝ)^127 * Real.exp 1⌋₊) :
    3 ≤ max_gap k s := by
  rcases le_or_gt (s ⟨k-1, by omega⟩) ⌊2 * (117348821 : ℝ)^127 * Real.exp 1⌋₊ with h | h
  · exact R72.finite_extra_row k hk s hs h0 hu h
  · exact increment k hk s hs h0 hu h hi

#print axioms increment
#print axioms finite_R77
end Erdos287.R77
