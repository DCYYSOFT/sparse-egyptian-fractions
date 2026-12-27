import Explicit.PowerRemoval
namespace Explicit.Distribution
open Real Finset LargeGaps
noncomputable section
variable {H M : ℕ} {l u : ℝ}

theorem scale_pos (h : 10000 ≤ H) (m : onset H ≤ M) : (0:ℝ) < scale M := by
  linarith [exp_pos ((H:ℝ)^5),(onset_room h m).2]

theorem span_upper (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u) :
    1 ≤ u ∧ log u ≤ log (scale M) + Z (scale M)/10000 ∧ log u ≤ 2*log (scale M) := by
  obtain ⟨p,g⟩ := s.scope h m s.ord le_rfl
  have a := log_le_log p s.hi
  rw [log_mul (scale_pos h m).ne' (exp_pos _).ne',log_exp] at a
  exact ⟨Nat.floor_pos.mp (switch_range h m s).2.2,by linarith [power_saving h m],
    by simpa only [Perron.Y_cube] using g.upper⟩

theorem root_exp {t : ℝ} (p : 0 < t) : √t = exp (log t/2) := by
  rw [sqrt_eq_rpow,rpow_def_of_pos p];congr 1;ring

theorem harmonic_char (I : Finset PrimitiveChar) {R : ℕ} (v : ∀ x ∈ I, x.q ≤ R) :
    ∑ x ∈ I, 1/(x.q:ℝ) ≤ R*(1+log R) := by
  simpa only [charge,Nat.cast_zero,zero_add,one_pow,pow_one] using head_weight I v 0

theorem tiny_const (h : 10000 ≤ H) (m : onset H ≤ M) :
    100 ≤ exp (Z (scale M)/100) := by linarith [Z_lower h m,add_one_le_exp (Z (scale M)/100)]
end
end Explicit.Distribution
