import Explicit.SpanExponent
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound
noncomputable section
variable {H M : ℕ} {l u : ℝ}

theorem level_range (h : 10000 ≤ H) (m : onset H ≤ M) :
    0 < maxLevel (scale M) ∧ maxLevel (scale M) ≤ scale M := by
  have e := Z_lower h m
  have p := scale_pos h m
  refine ⟨Nat.floor_pos.mpr ?_,(Nat.le_self_pow (by decide) _).trans (level_le h m le_rfl)⟩
  rw [rpow_def_of_pos p,one_le_exp_iff]
  linarith [level_room h m]

theorem powers_total (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (I : Finset PrimitiveChar) (v : ∀ x ∈ I, x.q ≤ maxLevel (scale M)) :
    ∑ x ∈ I, 4*√u*log u/x.q ≤ scale M * exp (-Z (scale M)) := by
  obtain ⟨a,b,c⟩ := span_upper h m s
  have g := level_range h m
  have f : 1+log (maxLevel (scale M)) ≤ exp (Z (scale M)/10000) :=
    (add_le_add le_rfl (log_le_log (Nat.cast_pos.mpr g.1) (Nat.cast_le.mpr g.2))).trans (log_small h m)
  have y := (harmonic_char I v).trans (mul_le_mul (level_exp h m le_rfl) f
    (by linarith [log_natCast_nonneg (maxLevel (scale M))]) (exp_pos _).le)
  have w : 4*√u*log u ≤ exp (Z (scale M)/100)*√u*exp (Z (scale M)/10000) := by
    rw [mul_right_comm,mul_right_comm (exp _)]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    refine le_trans (by linarith [log_small h m] : 4*log u ≤ 8*exp (Z (scale M)/10000)) ?_
    exact mul_le_mul_of_nonneg_right (by linarith [tiny_const h m]) (exp_pos _).le
  simp_rw [div_eq_mul_inv]
  rw [← mul_sum]
  simp only [one_div] at y
  refine (mul_le_mul w y (by positivity) (by positivity)).trans ?_
  rw [root_exp (by linarith : 0 < u)]
  conv_rhs => lhs;rw [← exp_log (scale_pos h m)]
  simp only [← exp_add,exp_le_exp]
  linarith [Z_lower h m]
end
end Explicit.Distribution
