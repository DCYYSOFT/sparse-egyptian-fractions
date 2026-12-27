import Explicit.LevelRoom
namespace Explicit.Distribution
open Real Finset LargeGaps
noncomputable section
variable {H M : ℕ} {l u : ℝ}

theorem switch_range (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u) :
    0 < switch (scale M) ∧ switch (scale M) ≤ ⌊l⌋₊ ∧ 0 < ⌊u⌋₊ := by
  have e := Z_lower h m
  have p : 0 < switch (scale M) := Nat.floor_pos.mpr (one_le_exp (by linarith))
  have t : (0:ℝ) < scale M := by linarith [exp_pos ((H:ℝ)^5),(onset_room h m).2]
  have a : exp (10*Z (scale M)) ≤ scale M * exp (-((H:ℝ)^6)) := by
    conv_rhs => lhs;rw [← exp_log t]
    rw [← exp_add,exp_le_exp]
    linarith [level_room h m,power_saving h m]
  have v : switch (scale M) ≤ ⌊l⌋₊ := Nat.floor_mono (a.trans s.lo)
  exact ⟨p,v,p.trans_le (v.trans (Nat.floor_mono s.ord))⟩

theorem span_log (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u) :
    log ⌊u⌋₊ ≤ 2*log (scale M) := by
  have t := (switch_range h m s).2.2
  obtain ⟨p,r⟩ := s.scope h m s.ord le_rfl
  exact (log_le_log (by positivity) (Nat.floor_le p.le)).trans (by simpa only [Perron.Y_cube] using r.upper)

theorem log_small (h : 10000 ≤ H) (m : onset H ≤ M) :
    1+log (scale M) ≤ exp (Z (scale M)/10000) := by
  have a := log_absorb h m (R := scale M) le_rfl (j := 1)
    (by rw [Nat.cast_one];exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ H by omega)))
  rwa [pow_one] at a

theorem short_total (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (I : Finset PrimitiveChar) (v : ∀ x ∈ I, x.q ≤ maxLevel (scale M)) :
    (I.card:ℝ) * (4*(switch (scale M):ℝ)^2*log ⌊u⌋₊) ≤ scale M * exp (-Z (scale M)) := by
  have e := Z_lower h m
  have a := (show (I.card:ℝ) ≤ (maxLevel (scale M):ℝ)^2 by exact_mod_cast PrimitiveChar.count v).trans
    (level_square h m le_rfl)
  have b : (switch (scale M):ℝ) ≤ exp (10*Z (scale M)) := Nat.floor_le (exp_pos _).le
  have c : 4*log ⌊u⌋₊ ≤ exp (Z (scale M)) := by
    have y := log_small h m
    have d : 8 ≤ exp (Z (scale M)/2) := by linarith [add_one_le_exp (Z (scale M)/2)]
    refine le_trans (by linarith [span_log h m s] : 4*log ⌊u⌋₊ ≤ 8*exp (Z (scale M)/10000)) ?_
    refine (mul_le_mul_of_nonneg_right d (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith
  rw [mul_right_comm (4:ℝ)]
  refine (mul_le_mul a (mul_le_mul c (pow_le_pow_left₀ (by positivity) b 2) (sq_nonneg _)
    (exp_pos _).le) (mul_nonneg (mul_nonneg (by norm_num) (log_natCast_nonneg _)) (sq_nonneg _))
      (by positivity)).trans ?_
  rw [mul_assoc,← exp_nat_mul,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  push_cast
  linarith
end
end Explicit.Distribution
