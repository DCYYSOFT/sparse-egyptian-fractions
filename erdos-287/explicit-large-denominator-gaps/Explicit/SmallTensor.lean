import Explicit.TensorCost
namespace Explicit
open Finset MeasureTheory LargeGaps FourierTransform Design
noncomputable section
variable {ι : Type*} [Fintype ι] {H : ℕ}
def heavyLine (H : ℕ) (f : TestLine) (v : ℝ) :=
  ‖𝓕⁻ f v‖*inflation v^(128*H+2)

theorem small_spike (H : ℕ) (m : Fintype.card ι ≤ 2) (x : ι → ℝ) :
    spike H (fun i => vertical (x i)) ≤ 3*∏ i, inflation (x i)^(128*H) := by
  classical
  let P := ∏ i, inflation (x i)^(128*H)
  have e : 1 ≤ P := one_le_prod₀ fun _ _ => one_le_pow₀ (inflation_ge _)
  have b : (∑ i, ‖vertical (x i)‖^(128*H)) ≤ ∑ _i : ι, P := by
    apply sum_le_sum
    intro i _
    refine (pow_le_pow_left₀ (norm_nonneg _) (vert_le _) _).trans ?_
    unfold P
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (inflation_ge _)) _)
      (one_le_prod₀ fun _ _ => one_le_pow₀ (inflation_ge _))
  rw [sum_const,card_univ,nsmul_eq_mul] at b
  have g : (Fintype.card ι:ℝ) ≤ 2 := by exact_mod_cast m
  unfold spike
  change _ ≤ 3*P
  linarith only [b,e,mul_le_mul_of_nonneg_right g (zero_le_one.trans e)]

theorem small_tensor (H : ℕ) (m : Fintype.card ι ≤ 2) (f : ι → TestLine) (x : ι → ℝ) :
    loneWeight (tensor f) H x ≤ 3*∏ i, heavyLine H (f i) (x i) := by
  simp only [loneWeight,tensor,norm_prod,heavyLine,pow_add,prod_mul_distrib]
  have y := mul_le_mul_of_nonneg_left (small_spike H m x)
    (prod_nonneg (s := univ) (f := fun i => ‖𝓕⁻ (f i) (x i)‖) fun _ _ => norm_nonneg _)
  refine (mul_le_mul y (prod_le_prod₀ (fun _ _ => sq_nonneg _)
    (fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (vert_le _) 2))
    (prod_nonneg fun _ _ => sq_nonneg _) ?_).trans_eq (by ring)
  exact mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _)
    ((zero_le_one.trans (spike_ge _ _)).trans (small_spike H m x))
end
end Explicit
