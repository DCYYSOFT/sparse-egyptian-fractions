import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Real.Sqrt
namespace LargeGaps
open Finset

theorem harmonic_sum {P B : ℝ} (pp : 1 ≤ P) (bp : 0 ≤ B) (z : ℕ → ℕ → ℝ)
    (h : ∀ g ∈ Icc 1 ⌊P⌋₊, ∀ t ∈ Icc 1 ⌊P⌋₊, (z g t)^4 ≤ B / ((g:ℝ)*t)^4) :
    (∑ g ∈ Icc 1 ⌊P⌋₊, ∑ t ∈ Icc 1 ⌊P⌋₊, z g t) ≤
    Real.sqrt (Real.sqrt B) * (1+Real.log P)^2 := by
  let S := Icc 1 ⌊P⌋₊
  let K := Real.sqrt (Real.sqrt B)
  have hk : 0 ≤ K := by unfold K; positivity
  have eq : K^4 = B := by
    unfold K
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt bp]
  have u : ∑ i ∈ S, (i:ℝ)⁻¹ ≤ 1+Real.log P := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_floor_le_one_add_log P pp
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg (fun i _ => by positivity)) u 2) hk)
  rw [sq,sum_mul_sum,mul_sum]
  apply sum_le_sum
  intro g hg
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [← mul_inv,← div_eq_mul_inv]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [div_pow,eq]
  exact h _ hg _ ht
end LargeGaps
