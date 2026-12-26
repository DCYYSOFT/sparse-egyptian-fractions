import LargeGaps.Score
import LargeGaps.Reorder
namespace LargeGaps.Design
open Finset Filter Lines
open scoped Classical Topology
noncomputable section
variable {h d g m : ℕ} {L : Lines (Fin h)} {a b δ r u : ℝ} (D : Design L a b δ)

def termScore (e : Order h d) (N n : ℕ) (u : ℝ) (v : SmoothLine) :=
  ∏ j, score N u v (onSet e (L.eval n) j)

theorem term_one (i : Fin h) (N n : ℕ) (u : ℝ) (v : SmoothLine) :
    termScore (L := L) (single i) N n u v = score N u v (L.eval n i) := by
  simp [termScore,onSet,single_eq]

theorem term_two (i j : Fin h) (ne : i ≠ j) (N n : ℕ) (u : ℝ) (v : SmoothLine) :
    termScore (L := L) (pair i j ne) N n u v =
      score N u v (L.eval n i)*score N u v (L.eval n j) := by
  simp [termScore,Fin.prod_univ_two,onSet,(pair_eq i j ne).1,(pair_eq i j ne).2]

theorem score_identity (e : Order h d) (v : SmoothLine) {N n : ℕ} (hn : 1 < N) (np : 0 < n)
    (hu : 0 < u) (cut : spacing δ h * 2^scaleCount h ≤ u) :
    sieveSum (L.eval n) D.full (Real.log N)⁻¹ ^ 2 * termScore (L := L) e N n u v =
      if ∀ j, Rough N u (onSet e (L.eval n) j) then
        sieveSum (L.eval n) (D.augment e v) (Real.log N)⁻¹ ^ 2 else 0 := by
  split
  · rename_i hR
    rw [D.pin e hn np hu cut hR,D.aug_eq,termScore,mul_pow,← prod_pow]
    simp only [score,hR,ite_true]
  · rename_i no
    push Not at no
    obtain ⟨j,hj⟩ := no
    rw [termScore,prod_eq_zero (mem_univ j) (by rw [score,ite_eq_right hj]),mul_zero]

theorem expected_le (e : Order h d) (v : SmoothLine) (hu : 0 < u)
    (cut : spacing δ h * 2^scaleCount h ≤ u) :
    ∀ᶠ N : ℕ in atTop, mean (D.points N) (D.prob N) (fun n => termScore (L := L) e N n u v) ≤
      L.sumSquare D.w D.c a b (D.augment e v) N / D.total N := by
  filter_upwards [D.probability,eventually_gt_atTop 1] with N hp hn
  rw [mean,sumSquare,sum_div]
  apply sum_le_sum
  intro n hm
  have z := (mem_window D.left.le (D.left.trans D.room).le).mp (mem_filter.mp hm).1
  have np : 0 < n := by exact_mod_cast lt_trans (by have := D.left; positivity : 0 < a*N) z.1
  rw [prob,div_mul_eq_mul_div,D.score_identity e v hn np hu cut]
  apply div_le_div_of_nonneg_right _ hp.1.le
  split
  · exact le_rfl
  · exact sq_nonneg _
end
end LargeGaps.Design
