/- DCYYSOFT · 2026 -/
import R61Gap
import R61Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
universe v
namespace R61Finite
open scoped BigOperators

-- A finite positive-factor version of AM–GM, using log(t) ≤ t - 1.
theorem productBound {ι : Type v} (s : Finset ι) (z : ι → ℝ) (m : ℝ)
    (hz : ∀ i ∈ s, 0 < z i) (hm : 0 < m)
    (hs : (∑ i ∈ s, z i) ≤ (s.card : ℝ) * m) :
    (∏ i ∈ s, z i) ≤ m ^ s.card := by
  have hlog (i : ι) (hi : i ∈ s) :
      Real.log (z i) - Real.log m ≤ z i * m⁻¹ - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hz i hi) hm)
    rw [Real.log_div (hz i hi).ne' hm.ne', div_eq_mul_inv] at h
    exact h
  have hsum := Finset.sum_le_sum hlog
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_one] at hsum
  have hmul : (∑ i ∈ s, z i) * m⁻¹ ≤ (s.card : ℝ) := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hm).mpr hs
  apply (Real.log_le_log_iff (Finset.prod_pos hz) (pow_pos hm s.card)).mp
  rw [Real.log_prod (fun i hi => (hz i hi).ne'), Real.log_pow]
  linarith

-- F. Retain the penalty for every coefficient in the common support.
theorem refined : RefinedGoal.{v} := by
  intro ι _ s a q F u hF hu hs
  obtain ⟨ξ, hξ, he⟩ := rootsExist.2 q u hF.1 hu
  let z := fun i => ξ ^ (a i) + 1 / (ξ ^ (a i)) ^ 2
  let d := ∑ i ∈ s, gap q (a i)
  let m := base u - penalty u * d / (s.card : ℝ)
  have hξ0 : 0 < ξ := lt_trans zero_lt_one hξ
  have hu0 : 0 < u := lt_trans zero_lt_one hu.1
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have hz (i) (_ : i ∈ s) : 0 < z i := by unfold z; positivity
  have hi (i) (h : i ∈ s) : 0 ≤ gap q (a i) ∧ z i ≤ base u - penalty u * gap q (a i) :=
    pointGap q (a i) u ξ hF.1 (hF.2.1 i h).1 (hF.2.1 i h).2 hu hξ he
  have hd : 0 ≤ d := Finset.sum_nonneg (fun i h => (hi i h).1)
  have hsum : (∑ i ∈ s, z i) ≤ (s.card : ℝ) * m := by
    calc
      _ ≤ ∑ i ∈ s, (base u - penalty u * gap q (a i)) :=
        Finset.sum_le_sum (fun i h => (hi i h).2)
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        unfold m d
        field_simp
  have hm : 0 < m := by
    have hp := (Finset.sum_pos hz (Finset.card_pos.mp hs)).trans_le hsum
    exact pos_of_mul_pos_right hp hc.le
  have hm' : m ≤ base u := by
    have hp : 0 ≤ penalty u := sq_nonneg _
    exact sub_le_self _ (div_nonneg (mul_nonneg hp hd) hc.le)
  refine ⟨hm, hm', ?_⟩
  exact (basic s a q F u ξ hF hu hξ he).1.trans
    (mul_le_mul_of_nonneg_left (productBound s z m hz hm hsum) (pow_nonneg hu0.le 3))

end R61Finite
