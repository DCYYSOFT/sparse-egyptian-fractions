/- DCYYSOFT · 2026 -/
import R61Finite
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace R61Finite
open scoped BigOperators

-- I. Clear any positive common multiple. There is no divisibility assumption on L.
theorem bridge : BridgeGoal := by
  intro H M L q hM _ hd hq hdvd hc
  let a := fun n : ℕ => M * (q / n)
  have scaled (J : Finset ℕ) (hJ : J ⊆ H) :
      ((∑ n ∈ J, a n : ℕ) : ℚ) = Mass J * ((M : ℚ) * q) := by
    rw [Nat.cast_sum, Mass, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro n hn
    dsimp only [a]
    rw [Nat.cast_mul, Nat.cast_div_charZero (hdvd n (hJ hn))]
    simp only [div_eq_mul_inv, one_mul]
    ring
  constructor
  · intro n hn
    obtain ⟨_, hlo, hhi⟩ := hd n hn
    have he := Nat.mul_div_cancel' (hdvd n hn)
    constructor
    · exact he.symm.le.trans (Nat.mul_le_mul_right _ hhi)
    · calc
        _ ≤ (2 * n) * (q / n) := Nat.mul_le_mul_right _ hlo
        _ = 2 * q := by rw [Nat.mul_assoc, he]
  · intro k hlo hhi
    have pos : 0 < (M : ℚ) * q := by positivity
    have left : (L : ℚ) * Mass H ≤ 3 * (k : ℚ) := by
      apply (mul_le_mul_iff_left₀ pos).mp
      rw [mul_assoc (L : ℚ), ← scaled H (Finset.Subset.refl H),
        ← mul_assoc (3 * (k : ℚ)) (M : ℚ)]
      exact_mod_cast hlo
    have right : 3 * (k : ℚ) ≤ 2 * (L : ℚ) * Mass H := by
      apply (mul_le_mul_iff_left₀ pos).mp
      rw [mul_assoc (2 * (L : ℚ)), ← scaled H (Finset.Subset.refl H),
        ← mul_assoc (3 * (k : ℚ)) (M : ℚ)]
      exact_mod_cast hhi
    obtain ⟨J, hJ, he⟩ := hc k left right
    refine ⟨J, hJ, ?_⟩
    have eq : (L : ℚ) * ((∑ n ∈ J, a n : ℕ) : ℚ) = (k : ℚ) * M * q := by
      rw [scaled J hJ, ← mul_assoc, he, mul_assoc]
    exact_mod_cast eq

end R61Finite
