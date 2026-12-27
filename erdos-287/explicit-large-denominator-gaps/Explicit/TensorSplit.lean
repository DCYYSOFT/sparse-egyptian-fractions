import Explicit.TensorWeight
namespace Explicit
open Finset MeasureTheory LargeGaps FourierTransform Design
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℕ} (f : TestLine)

def raised (H : ℕ) (i j : ι) := (if j = i then 128*H else 0) + 2

theorem raised_formula (H : ℕ) (i : ι) (x : ι → ℝ) :
    tensorWeight f (raised H i) x =
      (∏ j, ‖f (x j)‖)*‖vertical (x i)‖^(128*H)*(∏ j, ‖vertical (x j)‖^2) := by
  simp only [tensorWeight,raised,prod_mul_distrib,pow_add]
  have e : (∏ j, ‖vertical (x j)‖^(if j = i then 128*H else 0)) =
      ‖vertical (x i)‖^(128*H) := by
    rw [prod_eq_single i] <;> simp_all
  rw [e,mul_assoc]

theorem weight_split (H : ℕ) (x : ι → ℝ) :
    loneWeight (tensor (fun _ => f)) H x =
      tensorWeight (𝓕⁻ f) (fun _ => 2) x +
      ∑ i, tensorWeight (𝓕⁻ f) (raised H i) x := by
  simp_rw [raised_formula]
  simp only [loneWeight,tensor,spike,norm_prod,tensorWeight,prod_mul_distrib,
    mul_add,mul_one,add_mul,mul_sum,sum_mul]

theorem tensor_weight_int (H : ℕ) :
    Integrable (loneWeight (tensor (fun _ : ι => f)) H) MeasureTheory.volume := by
  simp_rw [funext (weight_split (ι := ι) f H)]
  exact (tensorWeight_int _ _).add (integrable_finsetSum _ fun i _ => tensorWeight_int _ _)

theorem raised_cost (m : Fintype.card ι = H) (i : ι) :
    (∫ x, tensorWeight f (raised H i) x) ≤ lineCost f (128*H+2) * lineCost f 2^(H-1) := by
  refine (tensorWeight_bound f _).trans ?_
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have e : ∏ j ∈ univ.erase i, lineCost f (raised H i j) =
      ∏ _j ∈ univ.erase i, lineCost f 2 := by
    exact prod_congr rfl fun j h => by simp [raised,(mem_erase.mp h).1]
  rw [e,prod_const,card_erase_of_mem (mem_univ i),card_univ,m]
  simp [raised]
end
end Explicit
