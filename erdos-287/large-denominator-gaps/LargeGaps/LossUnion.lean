import LargeGaps.MarkedCompare
import LargeGaps.ScoreLimit
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Classical
noncomputable section
variable {h N : ℕ} {L : Lines (Fin h)} {a b δ u : ℝ} (D : Design L a b δ)

theorem small_factor (i : Fin h) (n : ℕ) (hn : n ∈ D.points N)
    (bad : ¬Rough N u (L.eval n i)) :
    ∃ p ∈ cutoff D.w ⌊(N:ℝ)^u⌋₊, p.val ∣ L.eval n i := by
  unfold Rough at bad
  push Not at bad
  obtain ⟨p,hp,small⟩ := bad
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  have big : D.w < p := lt_of_not_ge (fun le =>
    D.screen.safe n (mem_filter.mp hn).2 i p pr le d)
  exact ⟨⟨p,pr,big⟩,cutoff_covers _ _ _ (Nat.le_floor small),d⟩

theorem loss_union (i : Fin h) (v : SmoothLine) (hu : 0 < u)
    (cut : spacing δ h * 2^scaleCount h ≤ u) :
    ∀ᶠ N : ℕ in atTop, D.upperMean i v N - D.rawMean i u v N ≤
      (∑ p ∈ cutoff D.w ⌊(N:ℝ)^u⌋₊, D.markedMass i p v N) / D.total N := by
  filter_upwards [D.probability,eventually_gt_atTop 1] with N hp hn
  let P := cutoff D.w ⌊(N:ℝ)^u⌋₊
  unfold upperMean rawMean mean markedMass sumSquare testSquare points
  rw [sum_comm (s := cutoff _ _),sum_div,sum_div,← sum_sub_distrib]
  apply sum_le_sum
  intro n m
  have z := (mem_window D.left.le (D.left.trans D.room).le).mp (mem_filter.mp m).1
  have np : 0 < n := by exact_mod_cast lt_trans (by have := D.left; positivity : 0 < a*N) z.1
  have e := D.score_identity (single i) v hn np hu cut
  simp only [term_one,onSet,single_eq,Fin.forall_fin_one] at e
  rw [prob,div_mul_eq_mul_div,← sub_div,e,← mul_sum]
  apply div_le_div_of_nonneg_right _ hp.1.le
  have nn : ∀ p ∈ P, 0 ≤ L.rootFlag p.val i n := by
    intro p _
    unfold rootFlag
    split <;> norm_num
  split
  · rw [sub_self]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg nn)
  · rename_i bad
    obtain ⟨p,hp,dp⟩ := D.small_factor i n m bad
    rw [sub_zero]
    exact le_mul_of_one_le_right (sq_nonneg _)
      ((show 1 ≤ L.rootFlag p.val i n by simp [rootFlag,dp]).trans (single_le_sum nn hp))
end
end LargeGaps.Design
