import Explicit.SheetSplit
import Explicit.GuardLines
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
set_option maxRecDepth 8192
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) {a b : Label k}
theorem short_ramp (N n : ℕ) (a : Label k) (r : RampData) (u : r.stretch = 1) :
    D.rampAt N r a n = D.shortAt N a r.edge n := by
  simp only [rampAt,sieveValue,RampData.shape,u,one_mul,shortAt,Mark.sieve,coord]

theorem guard_identity (N : ℕ) (h : a ≠ b) (r : RampData) (u : r.stretch = 1) :
    D.sheetSum l (D.twoOrder h) (guardLines r) (guardLines r) N =
      (D.pairWeights l N h).raw (D.guardSquare N a b r.edge) := by
  refine sum_congr rfl fun n _ => ?_
  change D.pairedAt (D.twoOrder h) _ _ N n =
    D.removed l (D.twoOrder h) N n ^ 2 * D.guardSquare N a b r.edge n
  rw [pairedAt,D.sheet_split,Fin.prod_univ_two,(D.right_two h).1,(D.right_two h).2]
  have g : D.rampAt N (guardLines r 0) a n = D.guardAt N a n := rfl
  have t : D.rampAt N (guardLines r 1) b n = D.shortAt N b r.edge n := D.short_ramp N n b r u
  rw [g,t,guardSquare]
  ring

theorem guard_mean (m : onset H ≤ M) (h : a ≠ b)
    (j : Entry) (x : ℝ) (q : x = s j ∨ x = Mark.z j) :
    D.pairAvg l m h (D.guardSquare (scale M) a b x) ≤ 10^80 := by
  obtain ⟨u,v⟩ := short_data j q
  let r := shortLine x u (by linarith)
  have t := D.sheet_mean l (D.twoOrder h) _ _ m (guard_radius r v)
  rw [D.guard_identity l _ h r rfl] at t
  exact sub_le_iff_le_add.mp (abs_le.mp t).2 |>.trans
    ((add_le_add le_rfl (guard_energy D.smooth_order r rfl)).trans (by norm_num))
end
end Explicit.Design
