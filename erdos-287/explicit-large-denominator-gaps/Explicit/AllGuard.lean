import Explicit.RegularGuard
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p M q : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (r : RampData)
theorem all_guard (m : onset H ≤ M) (u : q ∈ tinyPrimes (scale M))
    (v : r.edge ≤ 0.486451750) (w : r.stretch = 1) :
    D.forcedSum l e (guardLines r) 1 (scale M) q/(D.energy m l).K ≤
      guardPart H (scale M) r q + (if q = p then 1/10^40 else 0) +
      (1/(q:ℝ))^2/10^100 := by
  have a := ((tiny_mem (D.log_pos_scale m)).mp u).1
  have z : 0 ≤ guardPart H (scale M) r q := by
    have g := (guardLine.pair_range guardLine D.smooth_order).1
    have h : 0 ≤ r.shiftEnergy (1000*H) (coord (scale M) q) :=
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    unfold guardPart
    have := D.log_pos_scale m
    positivity
  have t : (0:ℝ) ≤ if q = p then 1/10^40 else 0 := by split <;> norm_num
  by_cases b : q ∣ D.modulus
  · have x : D.forcedSum l e (guardLines r) 1 (scale M) q = 0 :=
      sum_eq_zero fun n g => ite_eq_right (D.reduced_hit a b (mem_filter.mp g).2 _)
    rw [x,zero_div]
    positivity
  by_cases c : q ∣ D.forbidden
  · have d := (a.dvd_mul.mp c).resolve_right b
    have f := D.excluded (fun y => a.not_dvd_one (y ▸ d))
    have y := (Nat.prime_dvd_prime_iff_eq a f.1).mp d
    rw [ite_eq_left y]
    have s : H^2 < q := y.symm ▸ f.2
    exact (D.exceptional_guard l e r ⟨q,a,s⟩ m c b u v w).trans
      (add_le_add (le_add_of_nonneg_left z) le_rfl)
  exact (D.regular_guard l e r ⟨q,a,D.forbidden_large a c⟩ m c u v).trans
    (add_le_add (le_add_of_nonneg_right t) le_rfl)
end
end Explicit.Design
