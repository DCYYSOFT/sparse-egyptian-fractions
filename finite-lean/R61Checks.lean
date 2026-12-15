/- DCYYSOFT · 2026 -/
import R61
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
namespace R61Finite.Checks
open scoped BigOperators

-- Declaration lookup, including names produced by to_additive.
#check Finset.prod_one_add
#check Finset.sum_powerset_insert
#check Finset.prod_pow_eq_pow_sum
#check Finset.prod_div_distrib
#check Finset.sum_le_sum_of_subset_of_nonneg
#check Finset.prod_le_prod₀
#check Finset.prod_pos
#check Finset.dvd_prod_of_mem
#check Finset.card_image_of_injective
#check Finset.card_fin
#check Nat.cast_sum
#check Nat.cast_div_charZero
#check Nat.cast_mul
#check Nat.mul_div_cancel'
#check Nat.mod_add_div
#check Nat.mod_lt
#check Nat.div_mul_le_self
#check Nat.mul_right_cancel
#check intermediate_value_Icc
#check continuous_pow
#check geom_sum_mul
#check pow_le_pow_right₀
#check pow_le_pow_left₀
#check Real.log_le_sub_one_of_pos
#check Real.log_prod
#check R61Finite.BasicGoal
#check R61Finite.RefinedGoal
#check R61Finite.StripGoal
#check R61Finite.GridGoal
#check R61Finite.ClosedGridGoal

-- Empty and repeated labels. Distinct subsets with equal sums must both survive.
example : Admissible (∅ : Finset ℕ) (fun _ => 1) 1 {∅} := by
  unfold Admissible
  decide

example : Admissible ({0, 1, 2} : Finset ℕ) (fun _ => 1) 1
    {∅, {0}, {1}, {0, 1}} := by
  unfold Admissible
  decide

example : ¬ Admissible ({0, 1, 2} : Finset ℕ) (fun _ => 1) 1
    {{0, 1, 2}} := by
  unfold Admissible
  decide

example : gap 1 1 = 0 ∧ gap 1 2 = 0 ∧ gap 2 3 = 1 / 4 := by
  norm_num [gap]

-- A left endpoint on the grid, then one strictly between two grid points.
private def start (M L q T : ℕ) : ℕ := (L * T + 3 * M * q - 1) / (3 * M * q)

example : start 6 6 1 3 = 1 ∧ 6 / 6 = (1 : ℕ) := by decide
example : start 6 7 1 3 = 2 ∧ 7 / 6 = (1 : ℕ) := by decide
example : ((7 / 6 : ℕ) : ℝ) ≠ (7 : ℝ) / 6 := by norm_num

-- H has a member not dividing L. The common multiple q is 12, whereas L is 6.
private def sample : Finset ℕ := {3, 4, 6}

example : Dyadic sample 6 ∧ ¬ (∀ n ∈ sample, n ∣ 6) ∧ (∀ n ∈ sample, n ∣ 12) := by
  unfold Dyadic sample
  decide

example : Mass sample = 3 / 4 := by
  norm_num [sample, Mass, Finset.sum_insert]

private theorem sampleCovers : Covers sample 6 := by
  intro k hlo hhi
  have hm : Mass sample = 3 / 4 := by norm_num [sample, Mass, Finset.sum_insert]
  rw [hm] at hlo hhi
  have hkl : 2 ≤ k := by
    by_cases hk : 2 ≤ k
    · exact hk
    · have h1 : (k : ℚ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      exfalso
      linarith
  have hu : (k : ℚ) ≤ 3 := by linarith
  have hku : k ≤ 3 := by exact_mod_cast hu
  rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
  · refine ⟨{3}, by unfold sample; decide, ?_⟩
    norm_num [Mass]
  · refine ⟨{3, 6}, by unfold sample; decide, ?_⟩
    norm_num [Mass, Finset.sum_insert]

-- Agreement with the common denominator normalization and half-open count.
example : (∑ n ∈ sample, 6 * (12 / n)) = 54 ∧ start 6 6 12 54 = 2 := by
  norm_num [sample, start, Finset.sum_insert]

-- Check the core can be specialized at universe zero without a global Fintype ℕ.
example (s : Finset ℕ) (a : ℕ → ℕ)
    (q : ℕ) (F : Finset (Finset ℕ)) (u ξ : ℝ) : Basic s a q F u ξ :=
  basic s a q F u ξ

-- Use the proved result directly, including the case 4 ∤ 6.
example : ∃ u : ℝ, 1 < u ∧ u ^ 5 = u + 1 ∧
    (1 : ℝ) ≤ u ^ 3 * adjustedBase u sample 6 ^ sample.card := by
  obtain ⟨u, hu, he, h⟩ := finiteCertificate
  have hd : Dyadic sample 6 := by unfold Dyadic sample; decide
  have hs : 3 ≤ sample.card := by unfold sample; decide
  exact ⟨u, hu, he, (h sample 6 6 (by decide) le_rfl hs hd sampleCovers).2.2.1⟩

end R61Finite.Checks
