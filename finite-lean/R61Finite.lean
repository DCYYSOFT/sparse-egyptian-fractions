/- DCYYSOFT · 2026 -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false
universe v

namespace R61Finite
noncomputable section
open scoped BigOperators

def Root (u : ℝ) : Prop := 1 < u ∧ u ^ 5 = u + 1
def base (u : ℝ) : ℝ := u + 1 / u ^ 2
def penalty (u : ℝ) : ℝ := (1 - 1 / u) ^ 2
def gap (q a : ℕ) : ℝ :=
  ((a : ℝ) / (q : ℝ) - 1) * (2 - (a : ℝ) / (q : ℝ))

def RootsExist : Prop :=
  (∃! u : ℝ, Root u) ∧
  (∀ (q : ℕ) (u : ℝ), 0 < q → Root u → ∃ ξ : ℝ, 1 < ξ ∧ ξ ^ q = u)

variable {ι : Type v} [DecidableEq ι]

def Admissible (s : Finset ι) (a : ι → ℕ) (q : ℕ)
    (F : Finset (Finset ι)) : Prop :=
  0 < q ∧
  (∀ i ∈ s, q ≤ a i ∧ a i ≤ 2 * q) ∧
  (∀ S ∈ F, S ⊆ s ∧ 3 * (∑ i ∈ S, a i) ≤ (∑ i ∈ s, a i) + 3 * q)

def Basic (s : Finset ι) (a : ι → ℕ) (q : ℕ)
    (F : Finset (Finset ι)) (u ξ : ℝ) : Prop :=
  Admissible s a q F → Root u → 1 < ξ → ξ ^ q = u →
    let P := ∏ i ∈ s, (ξ ^ (a i) + 1 / (ξ ^ (a i)) ^ 2)
    (F.card : ℝ) ≤ u ^ 3 * P ∧ u ^ 3 * P ≤ u ^ 3 * (base u) ^ s.card

def Refined (s : Finset ι) (a : ι → ℕ) (q : ℕ)
    (F : Finset (Finset ι)) (u : ℝ) : Prop :=
  Admissible s a q F → Root u → 0 < s.card →
    let m := base u - penalty u * (∑ i ∈ s, gap q (a i)) / (s.card : ℝ)
    0 < m ∧ m ≤ base u ∧ (F.card : ℝ) ≤ u ^ 3 * m ^ s.card


def Mass (H : Finset ℕ) : ℚ := ∑ n ∈ H, (1 : ℚ) / (n : ℚ)

def Covers (H : Finset ℕ) (L : ℕ) : Prop :=
  ∀ k : ℕ, (L : ℚ) * Mass H ≤ 3 * (k : ℚ) →
    3 * (k : ℚ) ≤ 2 * (L : ℚ) * Mass H →
    ∃ J : Finset ℕ, J ⊆ H ∧ (L : ℚ) * Mass J = (k : ℚ)

def Dyadic (H : Finset ℕ) (M : ℕ) : Prop :=
  ∀ n ∈ H, 0 < n ∧ M ≤ 2 * n ∧ n ≤ M

def Cleared (s : Finset ι) (a : ι → ℕ) (M L q : ℕ) : Prop :=
  ∀ k : ℕ, L * (∑ i ∈ s, a i) ≤ 3 * k * M * q →
    3 * k * M * q ≤ 2 * L * (∑ i ∈ s, a i) →
    ∃ J : Finset ι, J ⊆ s ∧ L * (∑ i ∈ J, a i) = k * M * q

def Bridge (H : Finset ℕ) (M L q : ℕ) : Prop :=
  0 < M → M ≤ L → Dyadic H M → 0 < q → (∀ n ∈ H, n ∣ q) →
    Covers H L →
    let a := fun n : ℕ => M * (q / n)
    (∀ n ∈ H, q ≤ a n ∧ a n ≤ 2 * q) ∧ Cleared H a M L q

def Strip (s : Finset ι) (a : ι → ℕ) (M L q : ℕ) : Prop :=
  0 < M → M ≤ L → 0 < q → 3 ≤ s.card →
    (∀ i ∈ s, q ≤ a i ∧ a i ≤ 2 * q) → Cleared s a M L q →
    ∃ F : Finset (Finset ι), F.card = L / M ∧ Admissible s a q F

def CoverageBound (H : Finset ℕ) (M L : ℕ) (u : ℝ) : Prop :=
  0 < M → M ≤ L → 3 ≤ H.card → Dyadic H M → Covers H L → Root u →
    let d := ∑ n ∈ H, (((M : ℝ) / (n : ℝ)) - 1) * (2 - (M : ℝ) / (n : ℝ))
    let m := base u - penalty u * d / (H.card : ℝ)
    0 < m ∧ m ≤ base u ∧
      ((L / M : ℕ) : ℝ) ≤ u ^ 3 * m ^ H.card ∧
      u ^ 3 * m ^ H.card ≤ u ^ 3 * (base u) ^ H.card

end
end R61Finite

/- Statements for the implementation stages. -/
namespace R61Finite
noncomputable section
open scoped BigOperators

def ExpansionGoal : Prop :=
  ∀ {ι : Type v} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ) (ξ : ℝ), 0 < ξ →
    (∏ i ∈ s, (ξ ^ (a i) + 1 / (ξ ^ (a i)) ^ 2)) =
      ∑ S ∈ s.powerset, ξ ^ (∑ i ∈ s, a i) / ξ ^ (3 * (∑ i ∈ S, a i))

def EndpointGoal : Prop :=
  ∀ (u x : ℝ), Root u → u ≤ x → x ≤ u ^ 2 →
    x ^ 2 * (base u - x - 1 / x ^ 2) =
        (x - u) * (u ^ 2 - x) * (x + 1 / u ^ 3) ∧
    x + 1 / x ^ 2 ≤ base u

def PointGapGoal : Prop :=
  ∀ (q a : ℕ) (u ξ : ℝ), 0 < q → q ≤ a → a ≤ 2 * q →
    Root u → 1 < ξ → ξ ^ q = u →
      0 ≤ gap q a ∧
      ξ ^ a + 1 / (ξ ^ a) ^ 2 ≤ base u - penalty u * gap q a

def BasicGoal : Prop :=
  ∀ {ι : Type v} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ)
    (q : ℕ) (F : Finset (Finset ι)) (u ξ : ℝ), Basic s a q F u ξ

def RefinedGoal : Prop :=
  ∀ {ι : Type v} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ)
    (q : ℕ) (F : Finset (Finset ι)) (u : ℝ), Refined s a q F u

def StripArithmeticGoal : Prop :=
  ∀ M L q T i : ℕ, 0 < M → M ≤ L → 0 < q → 3 * q ≤ T → i < L / M →
    let d := 3 * M * q
    let b := L * T
    let k := (b + d - 1) / d + i
    b ≤ k * d ∧ k * d < b + 3 * L * q ∧ b + 3 * L * q ≤ 2 * b

def StripGoal : Prop :=
  ∀ {ι : Type v} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ)
    (M L q : ℕ), Strip s a M L q

def BridgeGoal : Prop :=
  ∀ (H : Finset ℕ) (M L q : ℕ), Bridge H M L q

def GridGoal : Prop :=
  ∀ (H : Finset ℕ) (M L : ℕ) (u : ℝ), CoverageBound H M L u

def ClosedGridGoal : Prop :=
  ∃ u : ℝ, Root u ∧ ∀ (H : Finset ℕ) (M L : ℕ),
    CoverageBound H M L u

end
end R61Finite
