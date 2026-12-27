import LargeGaps.Reduction
namespace Explicit
open LargeGaps
noncomputable section

def labels : ℕ := 2 ^ 2800000
def dimension : ℕ := 26 * labels
def height (h : ℕ) : ℝ := (h:ℝ) ^ (10000 * h ^ 2)
def onset (h : ℕ) : ℕ := ⌈Real.exp (height h)⌉₊
def M₀ : ℕ := onset dimension
def scale (M : ℕ) : ℕ := ⌈0.368 * (M : ℝ)⌉₊
def multiplier (h k : ℕ) : ℕ := (2 * h ^ (54*h)) ^ (8*k)

def Adjacent (N C : ℕ) : Prop :=
  ∃ x : ℕ, N ≤ x ∧ (x:ℝ)+1 ≤ 2.716 * N ∧
    HasFactor N C x ∧ HasFactor N C (x+1)

def Goal : Prop :=
  let max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ  := Finset.sup Finset.univ (fun i : Fin (k - 1) =>
        s  ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩);
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1/ (s i : ℝ) = 1 →
      M₀ ≤ s ⟨k - 1, by omega⟩ → 3 ≤ max_gap k s

end
end Explicit
