import Explicit.ForcedLimit
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p M q : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem tiny_round (m : onset H ≤ M) (u : q ∈ tinyPrimes (scale M))
    {r : ℝ} (b : r ≤ 0.979) :
    2*((scale M:ℝ)^r * (1+log (scale M))^(2*H)) ≤
      (D.energy m l).K * ((1/(q:ℝ))^2/10^100) := by
  have t := D.log_pos_scale m
  obtain ⟨p,a⟩ := (tiny_mem t).mp u
  have y : (0:ℝ) < q := by exact_mod_cast p.pos
  have z : (0:ℝ) < scale M := Distribution.scale_pos D.large m
  have d : (q:ℝ) ≤ (scale M:ℝ)^(1/10^70:ℝ) := by
    rw [← log_le_log_iff y (by positivity),log_rpow z]
    exact (div_le_iff₀ t).mp a
  have v := Distribution.sharp_rounding D.large m (D.relative_all m l (D.energy m l).K (by simp))
    (show r+1/10^70+1/10^70 ≤ 0.98 by linarith)
  rw [rpow_add z,rpow_add z] at v
  rw [div_pow,one_pow]
  field_simp
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y.le d 2)
    (show 0 ≤ 10^100*(2*((scale M:ℝ)^r * (1+log (scale M))^(2*H))) by positivity)
  linarith only [w,v]

theorem guard_tight (r : RampData) (v : r.edge ≤ 0.486451750) :
    radius (guardLines r) + radius (guardLines r) ≤ 0.979 := by
  have e := div_le_self r.edge_pos.le r.base
  norm_num [radius,guardLines,Fin.sum_univ_two,guardLine,delta]
  linarith
end
end Explicit.Design
