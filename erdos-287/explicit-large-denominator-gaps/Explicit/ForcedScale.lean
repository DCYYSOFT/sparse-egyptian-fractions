import Explicit.TinyRound
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p M q : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem forced_scale (m : onset H ≤ M) (u : q ∈ tinyPrimes (scale M))
    {r A V E B : ℝ} (b : r ≤ 0.979) (t : 0 < B)
    (f : |A - D.width*scale M/D.modulus/q * V| ≤
      2*((scale M:ℝ)^r * (1+log (scale M))^(2*H)))
    (g : B*|V-D.multiplierAt H (log (scale M))⁻¹*(D.sectionCore l 2*E)| ≤
      D.multiplierAt H (log (scale M))⁻¹*D.sectionCore l 2) :
    A/(D.energy m l).K ≤ E/q + (1/B)*(1/q) + (1/(q:ℝ))^2/10^100 := by
  let X := D.width*scale M/D.modulus
  have x : 0 ≤ X := div_nonneg (mul_nonneg ((exp_pos _).trans D.endpoints.1).le
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have k : 0 < (D.energy m l).K := (D.actual l m).S.kp
  have y : 0 < (q:ℝ) := by exact_mod_cast ((tiny_mem (D.log_pos_scale m)).mp u).1.pos
  have a := (abs_le.mp (f.trans (D.tiny_round l m u b))).2
  have z := mul_le_mul_of_nonneg_left ((abs_le.mp
    ((le_div_iff₀' t).mpr g)).2) (div_nonneg x y.le)
  rw [div_le_iff₀ k]
  refine le_trans (sub_le_iff_le_add.mp a) ?_
  rw [mul_sub] at z
  refine le_trans (add_le_add le_rfl (sub_le_iff_le_add.mp z)) ?_
  rw [← D.ordinary_scale l m]
  unfold X
  exact le_of_eq (by ring)
end
end Explicit.Design
