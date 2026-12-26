import LargeGaps.Triple
namespace LargeGaps
open Finset
variable {α : Type*}

theorem separate_y (S : Finset α) (U : Finset ℕ) (Y : ℕ)
    (sub : ∀ y ∈ U, Y ≤ y ∧ y < 2*Y) (f b : α → ℕ → ℂ) :
    (∑ i ∈ S, ∑ y ∈ U, f i y * b i y) =
    (∑ i ∈ S, f i Y * ∑ y ∈ U, b i y) +
    ∑ t ∈ range Y, ∑ i ∈ S, (f i (Y+t+1) - f i (Y+t)) *
      ∑ y ∈ U with Y+t < y, b i y := by
  rw [sum_comm (s := range Y),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s := range Y),← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  obtain ⟨lo,hi⟩ := sub y hy
  rw [← sum_filter,show (range Y).filter (fun t => Y+t < y) = range (y-Y) by
    ext t; simp only [mem_filter,mem_range]; omega,← sum_mul]
  have e := sum_range_sub (fun t => f i (Y+t)) (y-Y)
  simp only [← Nat.add_assoc,Nat.add_zero,Nat.add_sub_of_le lo] at e
  rw [e]
  ring
end LargeGaps
