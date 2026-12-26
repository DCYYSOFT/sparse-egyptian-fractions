import LargeGaps.BilinearWave
namespace LargeGaps
open Finset MeasureTheory FourierTransform
open scoped SchwartzMap
noncomputable section

theorem block_mean (ψ : 𝓢(ℝ,ℂ)) (N : ℕ) (S T : Finset ℕ) (a b : ℕ → ℂ)
    (I : Finset PrimitiveChar) (hs : ∀ m ∈ S, 0 < m) (ht : ∀ n ∈ T, 0 < n)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (sa : ∀ t, ∑ x ∈ I, ‖twistBlock S a x t‖^2 ≤ A^2)
    (sb : ∀ t, ∑ x ∈ I, ‖twistBlock T b x t‖^2 ≤ B^2) :
    (∑ x ∈ I, ‖bilinearBlock ψ N S T a b x‖) ≤ waveL1 ψ * (A*B) := by
  let F := fun x t => logKernel ψ N t * twistBlock S a x t * twistBlock T b x t
  have h (x : PrimitiveChar) : Integrable (F x) := wave_pair_integrable ψ N S T a b x
  have g (t : ℝ) : (∑ x ∈ I, ‖F x t‖) ≤ ‖𝓕⁻ ψ t‖ * (A*B) := by
    simp only [F,norm_mul,logKernel_norm,mul_assoc,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul (sa t) (sb t) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have e (x : PrimitiveChar) (_ : x ∈ I) :
      ‖bilinearBlock ψ N S T a b x‖ ≤ ∫ t, ‖F x t‖ := by
    rw [bilinear_wave ψ N S T a b x hs ht]
    exact norm_integral_le_integral_norm _
  apply (sum_le_sum e).trans
  rw [← integral_finsetSum I (fun x _ => (h x).norm),waveL1,← integral_mul_const]
  exact integral_mono (integrable_finsetSum I (fun x _ => (h x).norm))
    ((𝓕⁻ ψ).integrable.norm.mul_const _) g
end
end LargeGaps
