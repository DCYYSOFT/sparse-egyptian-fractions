import Explicit.SheetCycle
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps Filter
open scoped Topology
noncomputable section
variable {k H p M N : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R : Fin 2 → RampData) (i : Fin 2) (q : Above (H^2))
theorem moved_cycle (a : ¬q.val ∣ D.forbidden) (h : 1 < N)
    (r : radius R ≤ 1) (v : 0 ≤ coord N q.val) :
    D.cycleSum l e R R i N q.val =
      (D.longPeriod q.val N:ℝ)/D.modulus/q.val * D.movedMain l e R i q N v := by
  have u : 0 < log N := log_pos (by exact_mod_cast h)
  refine D.forced_cycle l e R i q (fun d => a (dvd_mul_of_dvd_right d p)) h r _
    (fun n d => D.forced_sheet l e R i q.property.1
      ((strip_prime (D.positive n _).ne' q.property.1 a).mpr d) N)
    (D.moved_narrow l e R i v) ?_
  exact D.erased_mean q a (D.movedTransform l e R i v) (by have := D.large;simp;omega)
    (D.moved_inverse l e R i v) false (inv_pos.mpr u)

theorem exceptional_cycle (m : onset H ≤ M) (a : q.val ∣ D.forbidden)
    (b : ¬q.val ∣ D.modulus) (r : radius R ≤ 1) :
    D.cycleSum l e R R i (scale M) q.val =
      (D.longPeriod q.val (scale M):ℝ)/D.modulus/q.val * D.pairMain l e R R false (scale M) := by
  refine D.forced_cycle l e R i q b (by have := (onset_room D.large m).1;omega) r
    (D.sheet l e R) (fun n _ => by rw [D.exceptional_pull e i q a n])
    (D.sheet_narrow l e R) ?_
  have z (B : ℕ) : (D.poolAt B).erase q = D.poolAt B :=
    erase_eq_of_notMem (fun g => (mem_filter.mp g).2 a)
  simp_rw [z]
  exact D.attached_limit l e m R R (by simp) false
end
end Explicit.Design
