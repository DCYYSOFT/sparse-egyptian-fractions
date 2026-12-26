import LargeGaps.BoxEstimate
import Mathlib.Data.Nat.Log
namespace LargeGaps
open Finset

def piece (s : Finset ℕ) (j : ℕ) := s.filter fun i => Nat.log 2 i = j

theorem piece_inside {s : Finset ℕ} (p : ∀ i ∈ s, 0 < i) (j : ℕ) :
    Inside (piece s j) (2^j) := by
  intro i hi
  obtain ⟨h,rfl⟩ := mem_filter.mp hi
  exact ⟨Nat.pow_log_le_self _ (p i h).ne',by
    simpa only [pow_succ',Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self
      (by decide : 1 < 2) i⟩

theorem split_sum {α : Type*} [AddCommMonoid α] {s : Finset ℕ} {N : ℕ}
    (p : bounded s N) (f : ℕ → α) :
    (∑ i ∈ s, f i) =
      ∑ j ∈ range (Nat.log 2 N + 1), ∑ i ∈ piece s j, f i := by
  symm
  exact sum_fiberwise_of_maps_to (fun i hi => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (p i hi).2))) f

theorem nonempty_scale {s : Finset ℕ} {B : ℝ} (p : ∀ i ∈ s, 0 < i)
    (up : ∀ i ∈ s, (i:ℝ) ≤ B) {j : ℕ} (e : (piece s j).Nonempty) :
    ((2^j:ℕ):ℝ) ≤ B := by
  obtain ⟨i,hi⟩ := e
  exact (Nat.cast_le.mpr (piece_inside p j i hi).1).trans (up i (mem_filter.mp hi).1)
end LargeGaps
