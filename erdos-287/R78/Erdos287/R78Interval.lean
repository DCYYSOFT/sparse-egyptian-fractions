import Erdos287.R78Core

namespace Erdos287.R78
open Erdos287.R9 Erdos287.R77
set_option maxRecDepth 32000
set_option maxHeartbeats 0

/-- The independent increment begins strictly above the exact R77 endpoint. -/
def Beyond (U : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    exactEnd lastPair < s ⟨k-1, by omega⟩ → s ⟨k-1, by omega⟩ ≤ U →
    3 ≤ max_gap k s

theorem empty_interval : Beyond (exactEnd lastPair) := by
  intro k hk s _ _ _ lo hi
  exact (not_lt_of_ge hi lo).elim

/-- Compose increments without any theorem about the prefix through R77. -/
theorem extend_interval {prev last : Row} (rs : List Row)
    (base : Beyond (exactEnd prev)) (validPrev : Valid prev)
    (cert : Certified rs) (placed : placement prev last rs) : Beyond (exactEnd last) := by
  simp only [placement, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at placed
  obtain ⟨⟨⟨⟨⟨hj,_⟩,hvalid⟩,hm⟩,he⟩,hle⟩ := placed
  have ok : ∀ r ∈ rs, Valid r := fun r hr =>
    of_decide_eq_true (List.all_eq_true.mp hvalid r hr)
  intro k hk s hs h0 hu start hi
  by_cases small : s ⟨k-1, by omega⟩ ≤ exactEnd prev
  · exact base k hk s hs h0 hu start small
  have lo := (lower_safe prev validPrev).trans_lt (lt_of_not_ge small)
  by_cases tail : s ⟨k-1, by omega⟩ ≤ lowerEnd last
  · obtain ⟨r,hr,hl,hh⟩ := covers rs hj lo (he.symm ▸ tail)
    exact exclude hk s hs h0 hu r (ok r hr) (cert r hr) hl (hh.trans (lower_safe r (ok r hr)))
  · exact exclude hk s hs h0 hu last (ok last hm) (cert last hm)
      (hle.trans_lt (lt_of_not_ge tail)) hi

theorem start_eq : exactEnd lastPair = ⌊2 * (455308901 : ℝ)^127 * Real.exp 1⌋₊ :=
  endValue_floor.symm.trans endValue_eq

#print axioms empty_interval
#print axioms extend_interval
end Erdos287.R78
