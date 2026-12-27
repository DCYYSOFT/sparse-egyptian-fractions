import Explicit.Conclusion

namespace Verification

def h : ℕ := 26 * 2^2800000
noncomputable def bound : ℕ := ⌈Real.exp ((h:ℝ)^(10000*h^2))⌉₊

theorem exact_statement :
  let max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ  := Finset.sup Finset.univ (fun i : Fin (k - 1) =>
        s  ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩);
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1/ (s i : ℝ) = 1 →
      bound ≤ s ⟨k - 1, by omega⟩ → 3 ≤ max_gap k s :=
  by
    have he : h = Explicit.dimension := by unfold h Explicit.dimension Explicit.labels; rfl
    have be : bound = Explicit.M₀ := by unfold bound Explicit.M₀ Explicit.onset Explicit.height; rw [he]
    rw [be]
    exact Explicit.explicit_gap

#print Explicit.explicit_gap
#print exact_statement
#print axioms Explicit.explicit_gap
#print axioms exact_statement
end Verification
