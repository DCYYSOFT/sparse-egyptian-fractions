import Explicit.PrimeAP
namespace Explicit.Distribution
open Real Finset LargeGaps Design
noncomputable section
variable {H M k p q : ℕ} {l u : ℝ}

theorem span_mod (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (v : q ≤ maxLevel (scale M)) : (q:ℝ) ≤ l := by
  refine (level_exp h m v).trans (le_trans ?_ s.lo)
  conv_rhs => lhs;rw [← exp_log (scale_pos h m)]
  rw [← exp_add,exp_le_exp]
  linarith [Z_lower h m,level_room h m,power_saving h m]

theorem scaled_level (D : Design k H p) (m : onset H ≤ M) (a : Geometry.Label k)
    (t : (q:ℝ) ≤ (scale M:ℝ)^(0.4999998:ℝ)) :
    D.baseMod a * q ≤ maxLevel (scale M) := by
  have h := D.large
  have g := scale_pos h m
  apply Nat.le_floor
  rw [baseMod,Nat.cast_mul,Nat.cast_mul,rpow_def_of_pos g]
  rw [rpow_def_of_pos g] at t
  obtain ⟨b,c,_⟩ := D.bounds a
  refine (mul_le_mul (mul_le_mul c.le b.le (by positivity) (exp_pos _).le) t (by positivity)
    (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have e := (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ H)
    (by decide : 5 ≤ 6)).trans (power_saving h m)
  linarith [Z_lower h m,level_room h m]

theorem low_level (D : Design k H p) (m : onset H ≤ M) (a : Geometry.Label k)
    (t : q ∈ Design.levels (scale M)) :
    D.baseMod a * q ∈ Icc 1 (maxLevel (scale M)) := by
  obtain ⟨j,v⟩ := mem_Icc.mp t
  have e := (Nat.cast_le.mpr v).trans (Nat.floor_le (by positivity :
    0 ≤ (scale M:ℝ)^(2*delta)))
  exact mem_Icc.mpr ⟨Nat.mul_pos (D.base_pos a) j,
    scaled_level D m a (e.trans (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ scale M by have := (onset_room D.large m).1;omega))
      (by norm_num [delta])))⟩
end
end Explicit.Distribution
