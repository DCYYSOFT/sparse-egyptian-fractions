import LargeGaps.Mask
namespace LargeGaps.Lines
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w c N : ℕ} {L : Lines ι} {a b s K : ℝ}
  {S : Finset (Above w)} {H : (ι → ℝ) → ℝ}

theorem masked_bound (sc : L.Screen w c) (hw : Fintype.card ι ≤ w)
    (ha : 0 ≤ a) (hab : a ≤ b) (hn : 1 < N) (i : ι) (p : Above w)
    (hi : ∀ n ∈ sample w c a b N, isolated (L.eval n) S)
    (hk : 0 ≤ K) (h : ∀ r, (∀ i, 0 ≤ r i) → |H r| ≤ K) (hs : narrow H s) :
    let Q := ⌊(N:ℝ)^(2*s)⌋₊
    |L.testSquare w c a b (dropPrime N p.val H) N (L.centered p.val i)| ≤
      (4+2*Fintype.card ι) * (K^2 * (Q*(1+Real.log Q)^(multBase ι+1))) := by
  intro Q
  rw [test_expand hi]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (paired_total S (mask_bound N p.val hk h) (mask_narrow N p.val hs) hn) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro f _
  rw [abs_mul,mul_comm]
  by_cases z : pairedCoeff (dropPrime N p.val H) (Real.log N)⁻¹ f = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_right
    (center_count sc hw ha hab N f p (mask_coprime hn p.property.1 f z) i) (abs_nonneg _)
end
end LargeGaps.Lines
