import Explicit.LongCoeff
namespace Explicit.Design
open Geometry Mark LargeGaps Real Finset
noncomputable section
variable {k H p q N : ℕ} (D : Design k H p) (a : Label k) (r : RampData)
def longShape (N q : ℕ) :=
  if q ∣ D.forbidden then r.shape (1000*H) else difference (coord N q) (r.shape (1000*H))

include D in
theorem shape_support (h : r.edge/r.stretch ≤ Explicit.Oscillation.reach) :
    ShortSupport (r.shape (1000*H)) := by
  constructor
  · intro x hx
    have b := ramp_range D.smooth_order r.valid (mul_nonneg r.pos.le hx)
    rw [RampData.shape,abs_of_nonneg b.1]
    exact b.2
  · intro x hx
    apply ramp_empty r.valid
    rw [mul_comm]
    exact ((div_lt_iff₀ r.pos).mp (h.trans_lt hx)).le

theorem long_support (h : r.edge/r.stretch ≤ Explicit.Oscillation.reach) (N q : ℕ) :
    ShortSupport (D.longShape r N q) := by
  have t := D.shape_support r h
  unfold longShape
  split
  · exact t
  have u : 0 ≤ coord N q := div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  constructor
  · intro x hx
    have b (y : ℝ) (z : 0 ≤ y) :
        0 ≤ r.shape (1000*H) y ∧ r.shape (1000*H) y ≤ 1 :=
      ramp_range D.smooth_order r.valid (mul_nonneg r.pos.le z)
    rw [difference,abs_le]
    constructor <;> linarith [b _ hx,b _ (add_nonneg hx u)]
  · intro x hx
    rw [difference,t.zero _ hx,t.zero _ (by linarith : Explicit.Oscillation.reach < x+coord N q),sub_zero]

theorem strip_twice (E q n : ℕ) : strip (E*q) n = strip q (strip E n) := by
  unfold strip
  change _ = ∏ x ∈ permitted q (strip E n), x
  rw [permitted,permitted,strip_factors,permitted,filter_filter]
  apply prod_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro x hx
  rw [(Nat.prime_of_mem_primeFactors hx).dvd_mul,not_or]

theorem long_eval (h : 1 < N) (v : q = 1 ∨ q.Prime)
    (b : r.edge/r.stretch ≤ Explicit.Oscillation.reach) (n : ℕ) (d : q ∣ D.F n a) :
    divisorSum (longTop N) (restrictQ q (longCoeff N D.forbidden (D.longShape r N q)))
      (D.F n a) = (D.rampAt N r a n:ℂ) := by
  rw [coeff_restrict,coeff_sum h (D.long_support r b N q) (D.positive n a),strip_twice,rampAt,reduced]
  unfold longShape
  split
  · rename_i t
    have e : strip q (strip D.forbidden (D.F n a)) = strip D.forbidden (D.F n a) := by
      rw [strip,permitted,strip_factors,filter_eq_self.mpr]
      · rfl
      intro x m g
      exact (mem_filter.mp m).2 (g.trans t)
    rw [e]
  · rename_i t
    have y := v.resolve_left (fun z => t (z.symm ▸ one_dvd _))
    rw [← strip_difference (strip_positive _ _) y ((strip_prime (D.positive n a).ne' y t).mpr d)]
end
end Explicit.Design
