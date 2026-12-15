import Erdos287.Coverage
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.Order.Floor.Semifield

namespace Erdos287.R9

open Finset

theorem partial_den (n : ℕ) : (partialExp n).2 = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [partialExp, Nat.factorial_succ, ih]

theorem partial_sum (n : ℕ) :
    ∑ k ∈ range (n+1), (1 : ℝ)^k / k.factorial =
      ((partialExp n).1 : ℝ) / (partialExp n).2 := by
  induction n with
  | zero => simp [partialExp]
  | succ n ih =>
    rw [sum_range_succ, ih, partial_den, Nat.factorial_succ]
    simp only [partialExp, partial_den, Nat.cast_add, Nat.cast_mul, Nat.cast_one, one_pow]
    have h : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp

theorem exp_bracket (n : ℕ) (hn : 0 < n) :
    ((partialExp n).1 : ℝ) / (partialExp n).2 ≤ Real.exp 1 ∧
    Real.exp 1 ≤ ((n * (partialExp n).1 + 1 : ℕ) : ℝ) / (n * (partialExp n).2 : ℕ) := by
  refine ⟨partial_sum n ▸ Real.sum_le_exp_of_nonneg (by norm_num) _, ?_⟩
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := n+1) (by omega)
  rw [partial_sum, Nat.factorial_succ, ← partial_den] at h
  have hb : 0 < ((partialExp n).2 : ℝ) := by rw [partial_den]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply h.trans
  push_cast
  rw [one_pow, one_mul]
  field_simp
  nlinarith

private theorem floor_scaled (t a b : ℕ) :
    ⌊(t : ℝ) * (a / (b : ℝ))⌋₊ = t*a/b := by
  rw [← mul_div_assoc, ← Nat.cast_mul, Nat.floor_div_eq_div]

theorem endpoint_eq : endpoint = ⌊2 * Real.exp 1 * (116946569 : ℝ)^127⌋₊ := by
  obtain ⟨hl,hu⟩ := exp_bracket 600 (by decide)
  have goal : endpoint = ⌊(threshold finalRow : ℝ) * Real.exp 1⌋₊ := by
    apply Nat.le_antisymm
    · simpa only [floor_scaled, endpoint] using
        Nat.floor_mono (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (threshold finalRow)))
    · rw [endpoint_bracket]
      simpa only [floor_scaled] using
        Nat.floor_mono (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (threshold finalRow)))
  exact goal.trans (congrArg Nat.floor (by
    change ((2 * 116946569^127 : ℕ) : ℝ) * Real.exp 1 = _
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_right_comm _ _ _))

#print axioms endpoint_eq
end Erdos287.R9
