import LargeGaps.Base
namespace LargeGaps
open Finset

theorem obstruction {p B : ℕ} (hp : p.Prime) (big : B * B.factorial < p)
    (A : Finset ℕ) (ha : ∀ i ∈ A, 0 < i ∧ i ≤ p * B)
    (unit : ∑ i ∈ A, (1 : ℝ)/i = 1) (hit : ∃ i ∈ A, p ∣ i) : False := by
  let H := A.filter (p ∣ ·)
  let D := B.factorial
  have spec (i) (hi : i ∈ H) : 0 < i ∧ p * (i / p) = i ∧ i / p ∈ Icc 1 B := by
    obtain ⟨h,d⟩ := mem_filter.mp hi
    obtain ⟨pos,ub⟩ := ha i h
    have e := Nat.mul_div_cancel' d
    refine ⟨pos,e,mem_Icc.mpr ⟨?_,Nat.le_of_mul_le_mul_left (e.le.trans ub) hp.pos⟩⟩
    by_contra! h
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h), mul_zero] at e
    omega
  have divides (i) (hi : i ∈ H) : i ∣ p * D := by
    obtain ⟨_,e,h⟩ := spec i hi
    exact e ▸ (mul_dvd_mul_left p (Nat.dvd_factorial (mem_Icc.mp h).1 (mem_Icc.mp h).2))
  have size : H.card ≤ B := by
    have z : H.card ≤ (Icc 1 B).card := by
      apply card_le_card_of_injOn (fun i => i / p) (fun i h => (spec i h).2.2)
      intro i hi j hj e
      exact (spec i hi).2.1.symm.trans ((congrArg (p * ·) e).trans (spec j hj).2.1)
    simpa using z
  let W := ∑ i ∈ H, p * D / i
  have dw : p ∣ W := by
    apply layer_divides (r := 1) (C := D) hp (by decide) A (fun i h => (ha i h).1.ne') unit
    simp only [pow_one, W, Nat.cast_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i h
    rw [Nat.cast_div (divides i h) (by exact_mod_cast (spec i h).1.ne')]
    ring
  have pos : 0 < W := by
    obtain ⟨i,h,d⟩ := hit
    apply sum_pos _ ⟨i,mem_filter.mpr ⟨h,d⟩⟩
    intro j hj
    exact Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hp.pos (Nat.factorial_pos _)) (divides j hj))
      (spec j hj).1
  have bound : W ≤ ∑ _i ∈ H, D := by
    apply sum_le_sum
    intro i hi
    have l := Nat.le_of_dvd (spec i hi).1 (mem_filter.mp hi).2
    apply Nat.le_of_mul_le_mul_left _ (spec i hi).1
    rw [Nat.mul_div_cancel' (divides i hi)]
    exact Nat.mul_le_mul_right D l
  rw [sum_const, smul_eq_mul] at bound
  exact big.not_ge ((Nat.le_of_dvd pos dw).trans (bound.trans (Nat.mul_le_mul_right D size)))
end LargeGaps
