import Explicit.TinyCount
import Explicit.GuardMean
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
set_option maxRecDepth 8192
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) {a b : Label k}

theorem guard_tiny (m : onset H ≤ M) (h : a ≠ b) (j : Entry) :
    D.pairAvg l m h (fun n => D.tinyCount (scale M) b n *
      D.guardSquare (scale M) a b (s j) n) ≤ 4/10^37 := by
  obtain ⟨u,v⟩ := short_data j (Or.inl rfl)
  let r := shortLine (s j) u (by linarith)
  have t := D.guard_sum l (D.twoOrder h) r m v rfl
  rw [← sum_div,D.forced_sum_eq l _ (D.log_pos_scale m),(D.right_two h).2] at t
  refine le_trans (le_of_eq ?_) t
  rw [pairAvg]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  change D.removed l (D.twoOrder h) (scale M) n ^ 2 * (D.tinyCount (scale M) b n * D.guardSquare (scale M) a b (s j) n) = _
  rw [pairedAt,D.sheet_split,Fin.prod_univ_two,(D.right_two h).1,(D.right_two h).2]
  have g : D.rampAt (scale M) (guardLines r 0) a n = D.guardAt (scale M) a n := rfl
  have z : D.rampAt (scale M) (guardLines r 1) b n = D.shortAt (scale M) b (s j) n :=
    D.short_ramp _ n b r rfl
  rw [g,z,guardSquare]
  ring
end
end Explicit.Design
