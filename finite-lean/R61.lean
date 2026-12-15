/- DCYYSOFT · 2026
   Finite cardinality bounds for reciprocal subset sums. -/
import R61Bridge
import R61Grid
import R61Refined

set_option autoImplicit false
universe v
namespace R61Finite
open scoped BigOperators

theorem strip : StripGoal.{v} := stripFrom stripArithmetic

theorem grid : GridGoal := gridFrom bridge strip refined

theorem closedGrid : ClosedGridGoal := closeGrid rootsExist grid

noncomputable def totalGap (H : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ n ∈ H, (((M : ℝ) / (n : ℝ)) - 1) * (2 - (M : ℝ) / (n : ℝ))

noncomputable def adjustedBase (u : ℝ) (H : Finset ℕ) (M : ℕ) : ℝ :=
  base u - penalty u * totalGap H M / (H.card : ℝ)

/-- A single algebraic root works simultaneously for every input.
The division L / M inside the cast is natural division. -/
theorem finiteCertificate :
    ∃ u : ℝ, 1 < u ∧ u ^ 5 = u + 1 ∧
    ∀ (H : Finset ℕ) (M L : ℕ), 0 < M → M ≤ L → 3 ≤ H.card →
      Dyadic H M → Covers H L →
      0 < adjustedBase u H M ∧ adjustedBase u H M ≤ base u ∧
      ((L / M : ℕ) : ℝ) ≤ u ^ 3 * adjustedBase u H M ^ H.card ∧
      u ^ 3 * adjustedBase u H M ^ H.card ≤ u ^ 3 * base u ^ H.card := by
  obtain ⟨u, hu, h⟩ := closedGrid
  exact ⟨u, hu.1, hu.2, fun H M L hM hML hr hd hc => h H M L hM hML hr hd hc hu⟩

/-- The additive form, including the penalty for interior weights. -/
theorem logBound {H : Finset ℕ} {M L : ℕ} {u : ℝ}
    (hM : 0 < M) (hML : M ≤ L) (hr : 3 ≤ H.card)
    (hd : Dyadic H M) (hc : Covers H L) (hu : Root u) :
    Real.log ((L / M : ℕ) : ℝ) ≤
      3 * Real.log u + (H.card : ℝ) * Real.log (base u) -
        penalty u / base u * totalGap H M := by
  let m := adjustedBase u H M
  have h0 : 0 < u := lt_trans zero_lt_one hu.1
  have h := grid H M L u hM hML hr hd hc hu
  have hm : 0 < m := h.1
  have hb : 0 < base u := hm.trans_le h.2.1
  have hK : 0 < ((L / M : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hML hM
  have hcard : 0 < (H.card : ℝ) := by exact_mod_cast (show 0 < H.card by omega)
  have hlog : Real.log ((L / M : ℕ) : ℝ) ≤ Real.log (u ^ 3 * m ^ H.card) :=
    Real.log_le_log hK h.2.2.1
  rw [Real.log_mul (pow_ne_zero 3 h0.ne') (pow_ne_zero H.card hm.ne'),
    Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  have hdif := Real.log_le_sub_one_of_pos (div_pos hm hb)
  rw [Real.log_div hm.ne' hb.ne'] at hdif
  have hpen := mul_le_mul_of_nonneg_left hdif hcard.le
  have hid : (H.card : ℝ) * (m / base u - 1) = -(penalty u / base u * totalGap H M) := by
    unfold m adjustedBase
    field_simp
    ring
  rw [hid] at hpen
  linarith

end R61Finite
