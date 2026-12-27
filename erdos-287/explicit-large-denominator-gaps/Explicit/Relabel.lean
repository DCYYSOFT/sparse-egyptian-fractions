import Explicit.ProductDensity
import Explicit.Preserved
namespace Explicit.Slice
open MeasureTheory Finset Real
noncomputable section
variable {H : ℕ} (s : Slice (unitLength H) (cutoff H))
variable {ι : Type*} [Fintype ι]

theorem retained_zero (C : SoftCut) (m : Fintype.card ι = H) :
    s.retainedPart C 0 = ∫ x, C.f (total x)^2 ∂s.joint ι := by
  let e : ι ≃ Fin (H-0) := Fintype.equivFinOfCardEq m
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin (H-0) => ℝ) e
  have t : MeasurePreserving g (s.joint ι) (s.joint (Fin (H-0))) :=
    measurePreserving_piCongrLeft (fun _ => s.law) e
  rw [retainedPart,← t.integral_comp']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have u : total (g x) = total x := by
    unfold total
    rw [← e.sum_comp (g x)]
    apply sum_congr rfl
    intro i _
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e x i
  have z (y : Fin 0 → ℝ) : total y = 0 := by simp [total]
  simp [SoftCut.marginal,u,z]

theorem retained_integral (C : SoftCut) (m : Fintype.card ι = H) :
    s.D^H * s.retainedPart C 0 =
    ∫ x, ((∏ i, s.g (x i))*C.f (total x))^2
      ∂Measure.pi (fun _ : ι => line (unitLength H) (cutoff H)) := by
  rw [s.retained_zero C m,s.joint_expectation,m,mul_div_cancel₀ _ (pow_ne_zero _ s.d_pos.ne')]
  simp only [mul_pow]
end
end Explicit.Slice
