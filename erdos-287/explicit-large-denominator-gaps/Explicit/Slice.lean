import Explicit.KernelIntegral
namespace Explicit
open Real MeasureTheory intervalIntegral
noncomputable section
structure Slice (l r : ℝ) where
  lp : 0 < l
  rp : 0 < r
  g : ℝ → ℝ
  continuous : ContinuousOn g (Set.Icc 0 (l*r))
  bounds : ∀ x ∈ Set.Icc 0 (l*r), 0 ≤ g x ∧ g x ≤ decay l x
  inner : ∀ x ∈ Set.Icc 0 (l*(r/2)), g x = decay l x

namespace Slice
variable {l r : ℝ} (s : Slice l r)
def A := ∫ x in (0:ℝ)..l*r, s.g x
def D := ∫ x in (0:ℝ)..l*r, s.g x^2

theorem moment (m : ℕ) :
    (∫ x in (0:ℝ)..l*(r/2), decay l x^m) ≤ (∫ x in (0:ℝ)..l*r, s.g x^m) ∧
    (∫ x in (0:ℝ)..l*r, s.g x^m) ≤ (∫ x in (0:ℝ)..l*r, decay l x^m) := by
  have p := s.lp
  have q := s.rp
  have t : IntervalIntegrable (fun x => s.g x^m) MeasureTheory.volume 0 (l*r) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by positivity)]
    exact s.continuous.pow _
  constructor
  · have eq : (∫ x in (0:ℝ)..l*(r/2), decay l x^m) = (∫ x in (0:ℝ)..l*(r/2), s.g x^m) := by
      apply integral_congr
      rw [Set.uIcc_of_le (by positivity)]
      intro x h
      simp [s.inner x h]
    rw [eq]
    refine integral_mono_interval le_rfl (by positivity) (by nlinarith) ?_ t
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x h
    exact pow_nonneg (s.bounds x ⟨h.1.le,h.2⟩).1 _
  · exact integral_mono_on (by positivity) t ((decay_continuous p q.le).pow m).intervalIntegrable
      fun x h => pow_le_pow_left₀ (s.bounds x h).1 (s.bounds x h).2 _

theorem A_bounds : l*log (1+r/2) ≤ s.A ∧ s.A ≤ l*log (1+r) := by
  have := s.rp
  simpa only [pow_one,first_integral s.lp (show 0 ≤ r/2 by positivity),
    first_integral s.lp s.rp.le,A] using s.moment 1
theorem D_bounds : l*(1-1/(1+r/2)) ≤ s.D ∧ s.D ≤ l*(1-1/(1+r)) := by
  have := s.rp
  simpa only [second_integral s.lp (show 0 ≤ r/2 by positivity),
    second_integral s.lp s.rp.le,D] using s.moment 2
end Slice
end
end Explicit
