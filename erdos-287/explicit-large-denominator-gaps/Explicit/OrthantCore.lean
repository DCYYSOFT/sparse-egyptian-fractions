import Explicit.MassTransform
import Explicit.Relabel
namespace Explicit.Design
open Geometry LargeGaps Finset MeasureTheory Real
noncomputable section
variable {k H p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem density_box (x : Label k → ℝ) (i : Label k) (h : unitLength H * cutoff H ≤ x i) :
    D.density l x = 0 := by
  unfold density
  rw [prod_eq_zero (mem_univ i) ?_,zero_mul]
  have a := (D.slice l).lp
  have b : 0 < cutoff H := (D.slice l).rp
  change decay _ (x i) * Smoothing.step (unitLength H * (cutoff H/2)) (unitLength H*cutoff H)
    (1000*H) (x i) = 0
  rw [Smoothing.step_zero (by nlinarith : unitLength H * (cutoff H/2) < unitLength H*cutoff H)
    (Nat.mul_pos (by decide : 0 < 1000) D.dim_pos) h,mul_zero]

theorem orthant_core :
    (∫ x, D.density l x ^ 2 ∂orthant (Label k)) = D.massCore l := by
  let R := unitLength H * cutoff H
  let U := Set.univ.pi (fun _ : Label k => Set.Iic R)
  have g : ∀ x ∉ U, D.density l x ^ 2 = 0 := by
    intro x m
    have t : ¬∀ i, x i ≤ R := fun v => m (fun i _ => v i)
    obtain ⟨i,h⟩ := not_forall.mp t
    rw [D.density_box l x i (le_of_not_ge h),zero_pow (by decide : 2 ≠ 0)]
  have u : (orthant (Label k)).restrict U =
      Measure.pi fun _ : Label k => Slice.line (unitLength H) (cutoff H) := by
    rw [orthant,Measure.restrict_pi_pi]
    congr 1
    funext i
    rw [Measure.restrict_restrict measurableSet_Iic,Set.Iic_inter_Ioi]
    rfl
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero g,u]
  exact ((D.slice l).retained_integral D.cut (by simp [Label,Vertex,D.size] : Fintype.card (Label k) = H)).symm
end
end Explicit.Design
