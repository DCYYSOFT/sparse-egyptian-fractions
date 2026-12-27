import Explicit.MixPoint
namespace Explicit.Mark
open Finset Real
noncomputable section

theorem mix_bound (f g : MixIndex → ℝ) {z : ℝ} (b : ∀ x, |f x-g x| ≤ z) :
    |(∑ x, massMix x * f x) - ∑ x, massMix x * g x| ≤ z := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  trans ∑ x, massMix x * z
  · apply sum_le_sum
    intro x _
    rw [← mul_sub,abs_mul,abs_of_nonneg (mix_nonneg x)]
    exact mul_le_mul_of_nonneg_left (b x) (mix_nonneg x)
  rw [← sum_mul,mix_total,one_mul]

theorem mix_approx {j : ℕ} (p : 0 < j) (f : MixIndex → MixIndex → ℝ)
    (b : ∀ x y, |f x y-singleMix j x * singleMix j y| ≤ 1/10^40) :
    |(∑ x, massMix x * ∑ y, massMix y * f x y)-yMain*yMain| ≤ 9/10^14 := by
  have a := mix_bound _ _ (fun x => mix_bound _ _ (b x))
  have e : (∑ x, massMix x * ∑ y, massMix y * (singleMix j x * singleMix j y)) =
      energyMix j * energyMix j := by
    rw [energyMix,sum_mul_sum]
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e] at a
  have h := mix_close p
  have u : |energyMix j+yMain| ≤ 11 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h,abs_le.mp y_bound.1]
  apply (abs_sub_le _ (energyMix j * energyMix j) _).trans
  rw [show energyMix j*energyMix j-yMain*yMain=(energyMix j+yMain)*(energyMix j-yMain) by ring,abs_mul]
  exact (add_le_add a (mul_le_mul u h (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem mix_swap {α : Type*} (S : Finset α) (V : α → ℝ) (K : ℝ)
    (U : MixIndex → MixIndex → α → ℝ) :
    (∑ n ∈ S, V n * (∑ x, massMix x * ∑ y, massMix y * U x y n))/K =
      ∑ x, massMix x * ∑ y, massMix y * ((∑ n ∈ S, V n * U x y n)/K) := by
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := S) (t := (univ : Finset MixIndex)),sum_div]
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun n _ => by ring
end
end Explicit.Mark
