import LargeGaps.ShelfEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace LargeGaps
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
noncomputable section

def flat (s r x : ℝ) := smoothTransition ((r-x)/(r-s))
def ramp (s r x : ℝ) := -(∫ z in r..x, flat s r z)

theorem flat_smooth (s r : ℝ) : ContDiff ℝ ∞ (flat s r) :=
  smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x => (r-x)/(r-s)))

theorem flat_range (s r x : ℝ) : 0 ≤ flat s r x ∧ flat s r x ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem flat_left {s r x : ℝ} (h : s < r) (hx : x ≤ s) : flat s r x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h)).mpr (by linarith))

theorem flat_right {s r x : ℝ} (h : s < r) (hx : r ≤ x) : flat s r x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem ramp_deriv (s r x : ℝ) : HasDerivAt (ramp s r) (-flat s r x) x := by
  have c := (flat_smooth s r).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable r x)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).neg

theorem ramp_smooth (s r : ℝ) : ContDiff ℝ ∞ (ramp s r) := by
  have e : deriv (ramp s r) = -(flat s r) := funext fun x => (ramp_deriv s r x).deriv
  rw [contDiff_infty_iff_deriv,e]
  exact ⟨fun x => (ramp_deriv s r x).differentiableAt,(flat_smooth s r).neg⟩

theorem ramp_zero {s r x : ℝ} (h : s < r) (hx : r ≤ x) : ramp s r x = 0 := by
  have eq : (∫ z in r..x, flat s r z) = ∫ _z in r..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    exact fun _ hz => flat_right h hz.1
  simp [ramp,eq]

theorem ramp_mass {s r : ℝ} (hs : 0 < s) (h : s < r) : s ≤ ramp s r 0 := by
  rw [ramp,← intervalIntegral.integral_symm]
  have c := (flat_smooth s r).continuous
  have eq : (∫ z in (0:ℝ)..s, flat s r z) = ∫ _z in (0:ℝ)..s, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.le]
    exact fun _ hz => flat_left h hz.2
  apply le_trans _ (intervalIntegral.integral_mono_interval le_rfl hs.le h.le
    (Eventually.of_forall fun z => (flat_range s r z).1) (c.intervalIntegrable _ _))
  simp [eq]

theorem ramp_range {s r x : ℝ} (h : s < r) (hx : 0 ≤ x) :
    0 ≤ ramp s r x ∧ ramp s r x ≤ ramp s r 0 := by
  have c := (flat_smooth s r).continuous
  have b := intervalIntegral.integral_nonneg_of_forall (μ := volume) hx
    (fun z => (flat_range s r z).1)
  constructor
  · rcases le_total r x with hr|hr
    · rw [ramp_zero h hr]
    rw [ramp,← intervalIntegral.integral_symm]
    exact intervalIntegral.integral_nonneg_of_forall hr (fun z => (flat_range s r z).1)
  · have u := intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable (μ := volume) r 0) (c.intervalIntegrable 0 x)
    unfold ramp
    linarith
end
end LargeGaps
