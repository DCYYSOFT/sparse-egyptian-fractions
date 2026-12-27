import Explicit.RotateCost
namespace Explicit
open Finset MeasureTheory LargeGaps FourierTransform Design
noncomputable section
variable {ι : Type*} [Fintype ι] (f : TestLine)
def tensorWeight (n : ι → ℕ) (x : ι → ℝ) :=
  ∏ i, (‖f (x i)‖*‖vertical (x i)‖^(n i))

theorem vert_le (v : ℝ) : ‖vertical v‖ ≤ inflation v := by
  simpa [rotation] using rotation_bound v 1 (by simp)

theorem inflation_nn (n : ℕ) : 0 ≤ lineCost f n :=
  integral_nonneg fun v => mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (inflation_ge v)) _)

theorem tensorWeight_int (n : ι → ℕ) : Integrable (tensorWeight f n) := by
  apply Integrable.fintype_prod (μ := fun _ : ι => (MeasureTheory.volume : Measure ℝ))
    (f := fun i v => ‖f v‖*‖vertical v‖^(n i))
  intro i
  apply (inflation_int f (n i)).mono' (by unfold vertical;fun_prop)
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (vert_le v) _) (norm_nonneg _)

theorem tensorWeight_bound (n : ι → ℕ) :
    (∫ x, tensorWeight f n x) ≤ ∏ i, lineCost f (n i) := by
  let g := fun (i : ι) (v : ℝ) => ‖f v‖*inflation v^(n i)
  have u : Integrable (fun x : ι → ℝ => ∏ i, g i (x i)) :=
    Integrable.fintype_prod (μ := fun _ : ι => (MeasureTheory.volume : Measure ℝ)) (f := g)
      (fun i => inflation_int f _)
  have e : ∀ x : ι → ℝ, tensorWeight f n x ≤ ∏ i, g i (x i) := fun x =>
    prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (vert_le _) _) (norm_nonneg _))
  refine (integral_mono (tensorWeight_int f n) u e).trans ?_
  exact (integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ) g).le
end
end Explicit
