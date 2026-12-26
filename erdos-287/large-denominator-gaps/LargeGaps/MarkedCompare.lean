import LargeGaps.FreeLine
import LargeGaps.MarkLine
namespace LargeGaps.Design
open Finset Lines
noncomputable section
variable {h N : ℕ} {L : Lines (Fin h)} {a b δ : ℝ} (D : Design L a b δ)

def increment (i : Fin h) (p : Above D.w) (v : SmoothLine) (N : ℕ) :=
  D.augment (single i) (v.diff (Real.log p.val / Real.log N))

def markedMass (i : Fin h) (p : Above D.w) (v : SmoothLine) (N : ℕ) :=
  L.testSquare D.w D.c a b (D.augment (single i) v) N (L.rootFlag p.val i)

theorem marked_compare (i : Fin h) (p : Above D.w) (v : SmoothLine) (hn : 1 < N) :
    D.markedMass i p v N ≤
      L.testSquare D.w D.c a b (dropPrime N p.val (D.increment i p v N)) N (L.centered p.val i) +
      L.sumSquare D.w D.c a b (D.increment i p v N) N / ((p.val:ℝ)-h) := by
  have pp : (h:ℝ) < p.val := by
    exact_mod_cast (Nat.le_of_succ_le D.wide).trans_lt p.property.2
  rw [markedMass,testSquare,testSquare,sumSquare,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro n m
  have z := (mem_window D.left.le (D.left.trans D.room).le).mp (mem_filter.mp m).1
  have np : 0 < n := by exact_mod_cast lt_trans (by have := D.left; positivity : 0 < a*N) z.1
  have u := free_control (L := L) hn np p.property.1 (D.increment i p v N)
  have e : sieveSum (L.eval n) (D.augment (single i) v) (Real.log N)⁻¹ ^ 2 * L.rootFlag p.val i n =
      sieveSum (L.eval n) (dropPrime N p.val (D.increment i p v N)) (Real.log N)⁻¹ ^ 2 *
        L.rootFlag p.val i n := by
    rw [rootFlag]
    split
    · rename_i hit
      rw [increment,D.marked_sieve i p v hn np hit]
    · rw [mul_zero,mul_zero]
  rw [e,centered,Fintype.card_fin,mul_sub,← mul_div_assoc,sub_add]
  linarith only [div_le_div_of_nonneg_right u (sub_pos.mpr pp).le]
end
end LargeGaps.Design
