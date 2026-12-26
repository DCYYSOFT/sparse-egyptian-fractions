import LargeGaps.AllEnergy
import LargeGaps.VaughanWeight
namespace LargeGaps
open Finset ArithmeticFunction
noncomputable section

def BlockControl (I : Finset PrimitiveChar) (X : ℕ) (a : ℕ → ℂ) (K : ℝ) :=
  ∀ Y : ℕ, Y ≤ X → ∀ S ⊆ Ioc 0 Y, ∀ t : ℝ, (∑ x ∈ I, ‖twistBlock S a x t‖^2) ≤ (K*Y)^2

theorem control_of_energy {I : Finset PrimitiveChar} {X : ℕ} {a : ℕ → ℂ} {K : ℝ}
    (h : ∀ Y : ℕ, Y ≤ X → ∀ z : ℕ → ℂ, (∀ n ∈ Ioc 0 Y, ‖z n‖ ≤ ‖a n‖) →
      PrimitiveChar.energy I 0 Y z ≤ (K*Y)^2) : BlockControl I X a K := by
  intro Y hy S sub t
  let f := fun n => if n ∈ S then logWave t n*a n else 0
  have u (n : ℕ) (_ : n ∈ Ioc 0 Y) : ‖f n‖ ≤ ‖a n‖ := by
    unfold f
    split <;> simp [wave_norm]
  have eq : (Ioc 0 Y).filter (fun n => n ∈ S) = S := by ext n; simp only [mem_filter]; exact and_iff_right_of_imp (fun hn => sub hn)
  simpa only [PrimitiveChar.energy,f,ite_mul,zero_mul,← sum_filter,eq,twistBlock] using h Y hy f u

theorem short_control {I : Finset PrimitiveChar} {R X : ℕ} (h : ∀ x ∈ I, x.q ≤ R)
    {a : ℕ → ℂ} {K : ℝ} 
    (l : ∀ Y : ℕ, Y ≤ X → (∑ n ∈ Ioc 0 Y, ‖a n‖) ≤ K*Y) :
    BlockControl I X a (R*K) := by
  apply control_of_energy
  intro Y hy z hz
  have e (x : PrimitiveChar) (_ : x ∈ I) :
      ‖∑ n ∈ Ioc 0 Y, z n*x.val n‖^2 ≤ (K*Y)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    apply le_trans _ (l Y hy)
    apply sum_le_sum
    intro n m
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (x.bound _)).trans (hz n m)
  apply (sum_le_sum e).trans
  rw [sum_const,nsmul_eq_mul,mul_assoc,mul_pow (R:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast PrimitiveChar.count h) (sq_nonneg _)

theorem long_control {I : Finset PrimitiveChar} {R X D : ℕ} (h : ∀ x ∈ I, x.q ≤ R)
    {a : ℕ → ℂ} {K : ℝ} (hr : R^4 ≤ D) (cut : ∀ n ≤ D, a n = 0)
    (l : ∀ Y : ℕ, Y ≤ X → (∑ n ∈ Ioc 0 Y, ‖a n‖^2) ≤ K^2*Y) :
    BlockControl I X a (2*K) := by
  apply control_of_energy
  intro Y hy z hz
  by_cases t : Y ≤ D
  · have e (n : ℕ) (m : n ∈ Ioc 0 Y) : z n = 0 :=
      norm_le_zero_iff.mp (by simpa only [cut n ((mem_Ioc.mp m).2.trans t),norm_zero] using hz n m)
    unfold PrimitiveChar.energy
    rw [sum_eq_zero (fun x _ => by
      rw [sum_eq_zero (fun n m => by rw [e n m,zero_mul]),norm_zero,zero_pow (by decide : 2 ≠ 0)])]
    exact sq_nonneg _
  have r : (R:ℝ)^4 ≤ Y := by exact_mod_cast hr.trans (le_of_not_ge t)
  apply (PrimitiveChar.char_sieve h 0 Y z).trans
  have b := (sum_le_sum (fun n m => pow_le_pow_left₀ (norm_nonneg _) (hz n m) 2)).trans (l Y hy)
  apply (mul_le_mul (show (Y:ℝ)+2*(R:ℝ)^4 ≤ 4*Y by linarith [Nat.cast_nonneg (α := ℝ) Y]) b
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)
end
end LargeGaps
