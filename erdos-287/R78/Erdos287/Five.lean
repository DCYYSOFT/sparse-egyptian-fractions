import Erdos287.Layers

namespace Erdos287.R9
open Finset

theorem scaled_layer (B : ℕ) (hB : 0 < B) (A : Finset ℕ)
    (apos : ∀ i ∈ A, 0 < i) (amax : ∀ i ∈ A, i < B*6) :
    ((B*60 : ℕ) : ℝ) * (∑ i ∈ A.filter (B ∣ ·), (1 : ℝ)/i) =
    (scaledFive (decide (B*1 ∈ A)) (decide (B*2 ∈ A)) (decide (B*3 ∈ A))
      (decide (B*4 ∈ A)) (decide (B*5 ∈ A)) : ℝ) := by
  let J := (range 5).filter (fun j => B*(j+1) ∈ A)
  have hset : A.filter (B ∣ ·) = J.image (fun j => B*(j+1)) := by
    ext i
    simp only [mem_filter, mem_image, J, mem_range]
    constructor
    · rintro ⟨hi, j, rfl⟩
      have ub := (Nat.mul_lt_mul_left hB).mp (amax _ hi)
      have pos := apos _ hi
      cases j with
      | zero => simp at pos
      | succ j => exact ⟨j, ⟨by omega,hi⟩,rfl⟩
    · rintro ⟨j, ⟨_, hi⟩, rfl⟩
      exact ⟨hi, dvd_mul_right _ _⟩
  have inj : Function.Injective (fun j : ℕ => B*(j+1)) := by
    intro i j h; exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hB h)
  rw [hset, sum_image (fun _ _ _ _ e => inj e), mul_sum]
  have term : ∀ j ∈ J, ((B*60 : ℕ) : ℝ) * (1 / (B*(j+1) : ℕ)) = ((60/(j+1) : ℕ) : ℝ) := by
    intro j hj
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have nz : (B : ℝ) ≠ 0 := by positivity
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> norm_num [Nat.cast_mul] <;> field_simp <;> ring
  rw [sum_congr rfl term]
  unfold J
  rw [Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, scaledFive,
    decide_eq_true_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]

theorem omit_multiple {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (allowed : 137 < p ∨ p = 53 ∨ p = 131) (A : Finset ℕ)
    (apos : ∀ i ∈ A, 0 < i) (amax : ∀ i ∈ A, i < p^r*6)
    (unit : ∑ i ∈ A, (1 : ℝ)/i = 1) :
    p^r*1 ∉ A ∧ p^r*2 ∉ A := by
  let B := p^r
  have h := layer_divides hp hr A (fun i hi => (apos i hi).ne') unit
    (scaled_layer B (pow_pos hp.pos _) A apos amax)
  have clear := five_clear allowed (decide (B*1 ∈ A)) (decide (B*2 ∈ A))
    (decide (B*3 ∈ A)) (decide (B*4 ∈ A)) (decide (B*5 ∈ A))
  have pos : ∀ a b c d e : Bool, a = true ∨ b = true → 0 < scaledFive a b c d e := by decide +kernel
  constructor
  · intro hx; exact clear (pos _ _ _ _ _ (Or.inl (decide_eq_true hx))) h
  · intro hx; exact clear (pos _ _ _ _ _ (Or.inr (decide_eq_true hx))) h

end Erdos287.R9
