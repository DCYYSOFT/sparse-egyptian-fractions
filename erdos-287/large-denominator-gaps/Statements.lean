import LargeGaps.Conclusion
open LargeGaps

example : ∀ c : ℝ, 8/3 < c → ∃ C : ℝ, 1 < C ∧ ∀ ε : ℝ, 0 < ε →
  ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N → ∃ X : Finset ℕ,
    (N : ℝ) ^ (1 - ε) ≤ X.card ∧
    ∀ x ∈ X, N ≤ x ∧ (x : ℝ) + 1 ≤ c*N ∧ HasFactor N C x ∧ HasFactor N C (x+1) := consecutive_large_factors

example : ∃ M₀ : ℕ,
  let max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ  := Finset.sup Finset.univ (fun i : Fin (k - 1) =>
        s  ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩);
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1/ (s i : ℝ) = 1 →
      M₀ ≤ s ⟨k - 1, by omega⟩ → 3 ≤ max_gap k s := large_denominator_gaps

#print axioms consecutive_large_factors
#print axioms large_denominator_gaps
