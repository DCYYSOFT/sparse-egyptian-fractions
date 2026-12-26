import LargeGaps.RealLine
import LargeGaps.IntegrateLine
namespace LargeGaps
open MeasureTheory Finset Filter
noncomputable section
variable {ι κ : Type*} [Fintype ι]

def lineTensor (f : ι → SmoothLine) := tensor (fun i => (f i).test)

def combination (S : Finset κ) (f : κ → ι → SmoothLine) :
    Transform ι (volume : Measure (ι → ℝ)) where
  x z i := vertical (z i)
  g z := ∑ a ∈ S, (lineTensor (f a)).g z
  xm i := by unfold vertical; fun_prop
  hx z i := vertical_re _
  finite := integrable_finsetSum S (fun a _ => (lineTensor (f a)).finite)
  moment := by
    have h := integrable_finsetSum S (fun a _ => (lineTensor (f a)).moment)
    apply h.mono'
    · have m : Continuous (fun z : ι → ℝ => ∏ i, ‖vertical (z i)‖^2) := by
        unfold vertical
        fun_prop
      exact (integrable_finsetSum S (fun a _ => (lineTensor (f a)).finite)).norm.aestronglyMeasurable.mul
        m.aestronglyMeasurable
    · apply Eventually.of_forall
      intro z
      change ‖‖∑ a ∈ S, (lineTensor (f a)).g z‖ * ∏ i, ‖vertical (z i)‖^2‖ ≤
        ∑ a ∈ S, ‖(lineTensor (f a)).g z‖ * ∏ i, ‖vertical (z i)‖^2
      rw [Real.norm_of_nonneg (by positivity),← sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem combination_value (S : Finset κ) (f : κ → ι → SmoothLine) (r : ι → ℝ) :
    (combination S f).inverse r = ∑ a ∈ S, ∏ i, ((f a i).f (r i):ℂ) := by
  have eq (a : κ) : (lineTensor (f a)).inverse r = ∏ i, ((f a i).f (r i):ℂ) := by
    simp only [lineTensor,tensor_value,SmoothLine.test_value]
  simp_rw [← eq]
  unfold Transform.inverse
  dsimp only [combination]
  simp_rw [sum_mul]
  exact integral_finsetSum S (fun a _ => (lineTensor (f a)).integrable_inverse r)

theorem combination_mixed (S : Finset κ) (f : κ → ι → SmoothLine) (r : ι → ℝ) :
    (combination S f).mixed r = ∑ a ∈ S, ∏ i, (↑(deriv (f a i).f (r i)):ℂ) := by
  have eq (a : κ) : (lineTensor (f a)).mixed r = ∏ i, (↑(deriv (f a i).f (r i)):ℂ) := by
    simp only [lineTensor,tensor_mixed,SmoothLine.test_deriv]
  simp_rw [← eq]
  unfold Transform.mixed
  dsimp only [combination]
  simp_rw [sum_mul]
  exact integral_finsetSum S (fun a _ => (lineTensor (f a)).integrable_mixed r)
end
end LargeGaps
