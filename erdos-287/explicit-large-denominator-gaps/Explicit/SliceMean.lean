import Explicit.Law
namespace Explicit.Slice
open MeasureTheory ProbabilityTheory Real
noncomputable section
variable {l r : ℝ} (s : Slice l r)
def mean := ∫ x, x ∂s.law
theorem mean_nn : 0 ≤ s.mean :=
  integral_nonneg_of_ae (s.support_ae.mono fun _ m => m.1.le)

theorem mean_cap : s.mean * s.D ≤ l*s.A := by
  rw [mean,s.expectation (fun x => x),div_mul_cancel₀ _ s.d_pos.ne',A,
    ← intervalIntegral.integral_const_mul]
  have p := s.lp
  have q := s.rp
  refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ ?_
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by positivity)]
    exact (s.continuous.pow 2).mul continuousOn_id
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by positivity)]
    exact continuousOn_const.mul s.continuous
  · intro x m
    obtain ⟨a,b⟩ := s.bounds x m
    have t := (le_div_iff₀ (add_pos_of_pos_of_nonneg p m.1)).mp b
    have u : s.g x*x ≤ l := by linarith [mul_nonneg a p.le]
    linarith [mul_le_mul_of_nonneg_left u a]

theorem var_cap : variance id s.law ≤ l*r*s.mean := by
  refine (variance_le_expectation_sq s.id_mem.aestronglyMeasurable).trans ?_
  rw [mean,← integral_const_mul]
  refine integral_mono_ae s.id_mem.integrable_sq
    ((s.id_mem.integrable (by norm_num)).const_mul _) ?_
  filter_upwards [s.support_ae] with x m
  exact (sq x).le.trans (mul_le_mul_of_nonneg_right m.2 m.1.le)

variable {H : ℕ} (u : Slice (unitLength H) (cutoff H))
theorem total_mean (p : 0 < H) (l : 1940400 ≤ log H) :
    (H:ℝ)*u.mean ≤ 0.9991*delta := by
  have a := u.lp
  have t := u.mean_cap.trans (mul_le_mul_of_nonneg_left (u.a_upper p l) a.le)
  have c := (mul_le_mul_of_nonneg_left (u.d_lower l) u.mean_nn).trans t
  have v : 0.99999*u.mean ≤ unitLength H * log H := by
    apply le_of_mul_le_mul_left _ a
    linarith
  linarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg H),unit_id p l,delta_pos]

theorem total_variance (p : 0 < H) (l : 1940400 ≤ log H) :
    (H:ℝ)*variance id u.law ≤ 1/10^84 := by
  have t := mul_le_mul (small_coordinate p l) (u.total_mean p l)
    (mul_nonneg (Nat.cast_nonneg _) u.mean_nn) (by positivity)
  unfold delta at t
  linarith [mul_le_mul_of_nonneg_left u.var_cap (Nat.cast_nonneg H)]
end
end Explicit.Slice
