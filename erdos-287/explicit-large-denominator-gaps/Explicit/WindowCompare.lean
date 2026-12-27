import Explicit.PairWindow
import Explicit.TwoOrder
namespace Explicit.Design
open Geometry Real Finset
noncomputable section
variable {k H p N : ℕ} (D : Design k H p)

def fullGrid (N : ℕ) := (Ioc 0 N).filter fun n => n ≡ D.c [MOD D.modulus]

theorem grid_sub (N : ℕ) : D.grid N ⊆ D.fullGrid N := by
  intro n hn
  obtain ⟨g,v⟩ := mem_filter.mp hn
  obtain ⟨a,b⟩ := D.domain.mp g
  have t := D.margin_room
  have s : 0 ≤ D.start := by linarith [t.1,t.2.2.1]
  have e := (mul_nonneg s (Nat.cast_nonneg N)).trans_lt a
  have y := b.trans (mul_le_of_le_one_left (Nat.cast_nonneg N) D.endpoints.2.2.2.le)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by exact_mod_cast e,by exact_mod_cast y⟩,v⟩

variable {up : Bool} (W : D.PairWindow up)

def PairWindow.total (N : ℕ) (V : ℕ → ℝ) :=
  ∑ n ∈ D.fullGrid N, V n * (W.f ((n:ℝ)/N)).re

theorem sandwich (hn : 0 < N) (V : ℕ → ℝ) (nn : ∀ n, 0 ≤ V n) :
    (up = true → ∑ n ∈ D.grid N, V n ≤ W.total D N V) ∧
    (up = false → W.total D N V ≤ ∑ n ∈ D.grid N, V n) := by
  have np : 0 < (N:ℝ) := by positivity
  have e (n : ℕ) : n ∈ D.window N ↔ (n:ℝ)/N ∈ Set.Ioc D.start D.stop := by
    rw [D.domain,Set.mem_Ioc,lt_div_iff₀ np,div_le_iff₀ np]
  unfold PairWindow.total
  constructor
  · intro h
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (D.grid_sub N)
      (fun n _ _ => mul_nonneg (nn _) (W.range _).1))
    apply sum_le_sum
    intro n g
    rw [W.cover h _ ((e n).mp (mem_filter.mp g).1),mul_one]
  · intro h
    rw [← sum_subset (D.grid_sub N) (f := fun n => V n * (W.f ((n:ℝ)/N)).re) (by
      intro n r g
      have z : W.f ((n:ℝ)/N) = 0 := by
        by_contra u
        exact g (mem_filter.mpr ⟨(e n).mpr (W.inner h _ u),(mem_filter.mp r).2⟩)
      simp [z])]
    exact sum_le_sum fun n _ => mul_le_of_le_one_right (nn n) (W.range _).2
end
end Explicit.Design
