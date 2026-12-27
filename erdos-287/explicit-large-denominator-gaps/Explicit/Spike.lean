import Explicit.GlobalEstimate
namespace Explicit.Design
open LargeGaps Finset MeasureTheory Real
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p M : ℕ} (D : Design k H p) (A : Spectrum ι μ)
def spike (H : ℕ) (x : ι → ℂ) := 1 + ∑ i, ‖x i‖^(128*H)
def envelope (H : ℕ) (z : β) := spike H (A.x z)*spike H (A.y z)*momentWeight A z

theorem spike_ge (H : ℕ) (x : ι → ℂ) : 1 ≤ spike H x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem spike_high {x : ι → ℂ} {L : ℝ} (p : 0 < L) (i : ι)
    (h : 2*L^(1/8:ℝ) < ‖x i‖) : L^(16*H) ≤ spike H x := by
  have a : L^(1/8:ℝ) ≤ ‖x i‖ := by linarith [norm_nonneg (x i)]
  have e : L^(16*H) = (L^(1/8:ℝ))^(128*H) := by
    rw [← rpow_natCast,← rpow_mul_natCast p.le]
    congr 1
    push_cast
    ring
  rw [e]
  exact (pow_le_pow_left₀ (by positivity) a _).trans
    ((single_le_sum (f := fun j => ‖x j‖^(128*H)) (fun _ _ => by positivity)
      (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

theorem envelope_ge (H : ℕ) (z : β) : momentWeight A z ≤ envelope A H z :=
  le_mul_of_one_le_left (zero_le_one.trans (moment_ge A z))
    (one_le_mul_of_one_le_of_one_le (spike_ge _ _) (spike_ge _ _))

theorem envelope_high {L : ℝ} (p : 0 < L) (H : ℕ) (z : β) (h : ¬low A L z) :
    L^(16*H)*momentWeight A z ≤ envelope A H z := by
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (moment_ge A z))
  unfold low at h
  rcases not_and_or.mp h with g|g
  · obtain ⟨i,t⟩ := not_forall.mp g
    exact (spike_high p i (lt_of_not_ge t)).trans (le_mul_of_one_le_right
      (zero_le_one.trans (spike_ge _ _)) (spike_ge _ _))
  · obtain ⟨i,t⟩ := not_forall.mp g
    exact (spike_high p i (lt_of_not_ge t)).trans (le_mul_of_one_le_left
      (zero_le_one.trans (spike_ge _ _)) (spike_ge _ _))
end
end Explicit.Design
