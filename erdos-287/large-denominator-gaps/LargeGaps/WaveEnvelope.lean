import LargeGaps.ThirdMoment
namespace LargeGaps
open Filter Finset MeasureTheory FourierTransform
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def waveMajor (i : ι) (f : ι → SmoothLine) (j : ι) (s : ℝ) :=
  if j = i then 2*‖vertical s‖*‖𝓕⁻ (f j).test s‖ else ‖𝓕⁻ (f j).test s‖

def waveEnvelope (i : ι) (S : Finset κ) (f : κ → ι → SmoothLine) (z : ι → ℝ) :=
  ∑ a ∈ S, ∏ j, waveMajor i (f a) j (z j)

omit [Fintype ι] in
theorem major_nn (i : ι) (f : ι → SmoothLine) (j : ι) (s : ℝ) :
    0 ≤ waveMajor i f j s := by unfold waveMajor; split <;> positivity

theorem envelope_nn (i : ι) (S : Finset κ) (f : κ → ι → SmoothLine) (z : ι → ℝ) :
    0 ≤ waveEnvelope i S f z :=
  sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => major_nn ..))

theorem envelope_meas (i : ι) (S : Finset κ) (f : κ → ι → SmoothLine) :
    Measurable (waveEnvelope i S f) := by
  apply Finset.measurable_sum
  intro a _
  apply Finset.measurable_prod
  intro j _
  by_cases h : j = i <;> simp only [waveMajor,h,ite_true,ite_false,vertical] <;> fun_prop

theorem envelope_int (i : ι) (S : Finset κ) (f : κ → ι → SmoothLine) :
    Integrable (fun z => waveEnvelope i S f z * ∏ j, ‖vertical (z j)‖^2) := by
  simp only [waveEnvelope,sum_mul,← prod_mul_distrib]
  apply integrable_finsetSum
  intro a _
  apply Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
    (f := fun j v => waveMajor i (f a) j v * ‖vertical v‖^2)
  intro j
  by_cases h : j = i
  · simp only [waveMajor,ite_eq_left h]
    exact third_moment _
  · simp only [waveMajor,ite_eq_right h]
    exact vertical_moment _

theorem envelope_bound (i : ι) (S : Finset κ) (f g : κ → ι → SmoothLine)
    {x : ℝ} (hx : 0 < x) (hg : ∀ a j, g a j = if j = i then (f a j).diff x else f a j)
    (z : ι → ℝ) : ‖(combination S g).g z‖ ≤ x * waveEnvelope i S f z := by
  unfold waveEnvelope
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a _
  change ‖∏ j, 𝓕⁻ (g a j).test (z j)‖ ≤ _
  rw [norm_prod,← show (∏ j : ι, if j = i then x else 1) = x by simp,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  rw [hg,waveMajor]
  by_cases h : j = i
  · simp only [ite_eq_left h]
    exact wave_small _ hx _
  · simp only [ite_eq_right h,one_mul,le_refl]
end
end LargeGaps
