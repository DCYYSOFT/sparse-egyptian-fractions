import LargeGaps.SpectralError
namespace LargeGaps.Transform
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
    (A : Transform ι μ) {w : ℕ}

theorem square_error (hw : (univ : Finset ι).card+1 ≤ w) (M : β → ℝ)
    (mm : Measurable M) (mp : ∀ z, 0 ≤ M z)
    (mi : Integrable (fun z => M z * ∏ i, ‖A.x z i‖^2) μ)
    {η : ℝ} (he : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ B : Transform ι μ, B.x = A.x →
      ∀ x : ℝ, 0 < x → (∀ z, ‖B.g z‖ ≤ x*M z) →
      ‖B.square.mainTerm w 0 t - (ratio w (univ : Finset ι).card 0:ℂ) *
        B.square.energyTerm‖ ≤ x^2*η := by
  let P := fun z : β × β => M z.1 * M z.2
  have pm : Measurable P := (mm.comp measurable_fst).mul (mm.comp measurable_snd)
  have pp (z) : 0 ≤ P z := mul_nonneg (mp _) (mp _)
  have b : Integrable (fun z => P z * ∏ j, (‖A.square.x z j‖^2*‖A.square.y z j‖^2))
      (μ.prod μ) := by
    apply (mi.mul_prod mi).congr
    apply Eventually.of_forall
    intro z
    simp only [P,square,prod_mul_distrib]
    exact mul_mul_mul_comm .. 
  filter_upwards [A.square.uniform_error hw P pm pp b he] with t ht B eq x hx u
  apply ht B.square (by simp only [square,eq]) (by simp only [square,eq]) _ (sq_nonneg _)
  intro z
  change ‖B.g z.1 * B.g z.2‖ ≤ x^2 * (M z.1 * M z.2)
  rw [norm_mul,sq,mul_mul_mul_comm x]
  exact mul_le_mul (u z.1) (u z.2) (norm_nonneg _) (mul_nonneg hx.le (mp _))
end
end LargeGaps.Transform
