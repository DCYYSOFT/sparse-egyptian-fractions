import Explicit.TensorSplit
namespace Explicit
open Finset MeasureTheory LargeGaps FourierTransform Design
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℕ}
def tensorCost (f : TestLine) (H : ℕ) :=
  lineCost f 2^H + H*(lineCost f (128*H+2)*lineCost f 2^(H-1))

theorem tensor_cost (f : TestLine) (m : Fintype.card ι = H) :
    (∫ x, loneWeight (tensor (fun _ : ι => f)) H x) ≤ tensorCost (𝓕⁻ f) H := by
  simp_rw [weight_split f H]
  rw [integral_add (tensorWeight_int _ _) (integrable_finsetSum _ (fun _ _ => tensorWeight_int _ _)),
    integral_finsetSum _ (fun _ _ => tensorWeight_int _ _)]
  refine (add_le_add (tensorWeight_bound _ _) (sum_le_sum (fun i _ => raised_cost _ m i))).trans ?_
  rw [prod_const,card_univ,m,sum_const,card_univ,m,nsmul_eq_mul]
  exact le_rfl

def superpose (ι : Type*) [Fintype ι] (f g : TestLine) :=
  rotate (tensor (fun _ : ι => f)) (𝓕⁻ g)

theorem superpose_value (f g : TestLine) (r : ι → ℝ) :
    (superpose ι f g).inverse r = (∏ i, weightedValue f (r i)) * g (∑ i, r i) := by
  rw [superpose,rotate_value,tensor_value,fourier_fourierInv_eq,mul_comm]

theorem superpose_cost (f g : TestLine) (m : Fintype.card ι = H) :
    Integrable (loneWeight (superpose ι f g) H) ((MeasureTheory.volume : Measure ℝ).prod MeasureTheory.volume) ∧
    (∫ z, loneWeight (superpose ι f g) H z ∂(MeasureTheory.volume : Measure ℝ).prod MeasureTheory.volume)
      ≤ lineCost (𝓕⁻ g) (130*H) * tensorCost (𝓕⁻ f) H := by
  obtain ⟨a,b⟩ := rot_cost _ (𝓕⁻ g) m (tensor_weight_int f H)
  exact ⟨a,b.trans (mul_le_mul_of_nonneg_left (tensor_cost f m) (inflation_nn _ _))⟩
end
end Explicit
