import Explicit.PowerTotal
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound
noncomputable section
variable {H M : ℕ} {l u : ℝ}

theorem long_reduction (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (I : Finset PrimitiveChar) (v : ∀ x ∈ I, x.q ≤ maxLevel (scale M))
    (ne : ∀ x ∈ I, x.χ ≠ 1)
    (a : ∑ x ∈ I, ‖probeAt ⌊l⌋₊ ⌊u⌋₊ (longMu (switch (scale M))*longLambda (switch (scale M))) x‖ /
      x.q ≤ scale M * exp (-3*Z (scale M)/4)) :
    ∑ x ∈ I, ‖primeInterval x l u‖ / x.q ≤ scale M * exp (-Z (scale M)/2) := by
  obtain ⟨p,t,r⟩ := switch_range h m s
  have b (x : PrimitiveChar) (i : x ∈ I) := (div_le_div_of_nonneg_right
    (remove_powers h m s x) (Nat.cast_nonneg x.q)).trans
    ((add_div _ _ _).le.trans (add_le_add (sharp_vaughan r p t x (ne x i)) le_rfl))
  refine (sum_le_sum b).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  refine (add_le_add (add_le_add (short_total h m s I v) a) (powers_total h m s I v)).trans ?_
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have z := Z_lower h m
  have e : 3 ≤ exp (Z (scale M)/4) := by linarith [add_one_le_exp (Z (scale M)/4)]
  have f := mul_le_mul_of_nonneg_right e (exp_pos (-3*Z (scale M)/4)).le
  rw [← exp_add,show Z (scale M)/4 + -3*Z (scale M)/4 = -Z (scale M)/2 by ring] at f
  linarith only [f,exp_le_exp.mpr (by linarith : -Z (scale M) ≤ -3*Z (scale M)/4)]
end
end Explicit.Distribution
