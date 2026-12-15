import Erdos287.FiniteR9

namespace Erdos287.R9
set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem row_ends_in_range : rows.all (fun r => decide (rowEnd r ≤ endpoint)) := by
  decide +kernel

theorem beyond_last (r : Row) (hr : r ∈ rows) : ¬ endpoint+1 ≤ rowEnd r := by
  have := of_decide_eq_true (List.all_eq_true.mp row_ends_in_range r hr)
  omega

/-- Instantiate the final theorem with the literal frozen definition. -/
example :
    let max_gap (k : ℕ) (s : Fin k → ℕ) : ℕ := Finset.sup Finset.univ
      (fun i : Fin (k-1) => s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩)
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s →
      1 < s ⟨0, by omega⟩ → ∑ i : Fin k, 1/(s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ ⌊2 * Real.exp 1 * (116946569 : ℝ)^127⌋₊ →
      3 ≤ max_gap k s := finite_R9

/-- info: 'Erdos287.R9.finite_R9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_R9
#print axioms beyond_last
end Erdos287.R9
