import Explicit.ExceptionalGuard
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (r : RampData) (q : Above (H^2))
def guardPart (H N : ℕ) (r : RampData) (q : ℕ) :=
  pairEnergy (1000*H) guardLine guardLine * r.shiftEnergy (1000*H) (coord N q)/q +
    (1/(10^100*(log N)^(1/8:ℝ)))*(1/q)

theorem regular_guard (m : onset H ≤ M) (a : ¬q.val ∣ D.forbidden)
    (u : q.val ∈ tinyPrimes (scale M)) (v : r.edge ≤ 0.486451750) :
    D.forcedSum l e (guardLines r) 1 (scale M) q.val/(D.energy m l).K ≤
      guardPart H (scale M) r q.val + (1/(q.val:ℝ))^2/10^100 := by
  have t := guard_tight r v
  have y := D.log_pos_scale m
  have z : 0 ≤ coord (scale M) q.val :=
    div_nonneg (log_natCast_nonneg _) y.le
  have f := D.moved_limit l e (guardLines r) 1 q a
    (by have := (onset_room D.large m).1;omega) (by linarith) z
  have g := D.moved_estimate l e (guardLines r) 1 q m a z
  dsimp only at g
  have b := D.forced_scale l m u t (by positivity) f g
  rw [Fin.prod_univ_two] at b
  simpa only [guardPart,movedMass,moved,guardLines,Fin.zero_ne_one,ite_false,ite_true,
    Matrix.cons_val_zero,Matrix.cons_val_one,pairEnergy,RampData.shiftEnergy,sq] using b
end
end Explicit.Design
