import Explicit.ForcedScale
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps Filter
open scoped Topology
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R : Fin 2 → RampData) (i : Fin 2) (q : Above (H^2))

theorem exceptional_pull (a : q.val ∣ D.forbidden) (n : ℕ) :
    D.forcedPull e i q.val n = D.pulled e n := by
  funext j
  unfold forcedPull
  split
  · unfold pulled reduced
    rw [strip,permitted,strip_factors,filter_eq_self.mpr]
    · rfl
    intro w t d
    exact (mem_filter.mp t).2 (d.trans a)
  rfl

theorem exceptional_limit (m : onset H ≤ M) (a : q.val ∣ D.forbidden)
    (b : ¬q.val ∣ D.modulus) (r : radius R ≤ 1) :
    |D.forcedSum l e R i (scale M) q.val - D.width*scale M/D.modulus/q.val *
      D.pairMain l e R R false (scale M)| ≤
      2*((scale M:ℝ)^(radius R+radius R)*(1+log (scale M))^(2*H)) := by
  refine D.forced_limit l e R i q b (by have := (onset_room D.large m).1;omega) r
    (D.sheet l e R) (fun n _ => by rw [D.exceptional_pull e i q a n])
    (D.sheet_bound l e R) (D.sheet_narrow l e R) ?_
  have z (B : ℕ) : (D.poolAt B).erase q = D.poolAt B :=
    erase_eq_of_notMem (fun g => (mem_filter.mp g).2 a)
  simp_rw [z]
  exact D.attached_limit l e m R R (by simp) false
end
end Explicit.Design
