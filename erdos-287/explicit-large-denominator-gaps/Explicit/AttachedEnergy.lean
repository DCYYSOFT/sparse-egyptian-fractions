import Explicit.Attached
namespace Explicit
open LargeGaps MeasureTheory Finset Filter Mark
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem split_complex (F : (ι → ℝ) → ℂ) (G : (κ → ℝ) → ℂ) :
    (∫ x, F (fun i => x (.inl i)) * G (fun i => x (.inr i)) ∂orthant (ι ⊕ κ)) =
      (∫ x, F x ∂orthant ι) * ∫ y, G y ∂orthant κ := by
  unfold orthant
  have e := measurePreserving_sumPiEquivProdPi (X := fun _ : ι ⊕ κ => ℝ)
    (fun _ => MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))
  rw [← integral_prod_mul,← e.integral_comp']
  rfl

def Mark.pairEnergy (j : ℕ) (r s : RampData) :=
  ∫ x in Set.Ioi (0:ℝ), r.gradient j x * s.gradient j x

namespace Design
open Geometry Real
variable {k H d p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H d)
variable (R S : ι → RampData)
theorem packet_energy :
    (∫ x, (rampPacket R D.large l).mixed x * (rampPacket S D.large l).mixed x ∂orthant ι) =
      ((∏ i, pairEnergy (1000*H) (R i) (S i):ℝ):ℂ) := by
  have v : (∏ i, pairEnergy (1000*H) (R i) (S i)) =
      ∫ x, ∏ i, ((R i).gradient (1000*H) (x i) * (S i).gradient (1000*H) (x i)) ∂orthant ι := by
    unfold orthant pairEnergy
    rw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
      (fun i y => (R i).gradient (1000*H) y * (S i).gradient (1000*H) y)]
  rw [v,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [orthant_nn ι] with x u
  rw [packet_mixed R _ _ x u,packet_mixed S _ _ x u,mul_mul_mul_comm,← mul_pow]
  simp only [neg_mul_neg,one_mul,one_pow,Complex.ofReal_prod,Complex.ofReal_mul,prod_mul_distrib]

theorem attached_energy :
    (∫ x, (D.attached l e R).mixed x * (D.attached l e S).mixed x ∂orthant (Fin (H-d) ⊕ ι)) =
      ((D.sectionCore l d * ∏ i, pairEnergy (1000*H) (R i) (S i):ℝ):ℂ) := by
  have w (x : Fin (H-d) ⊕ ι → ℝ) :
      (D.attached l e R).mixed x * (D.attached l e S).mixed x =
      (D.sliced l e).mixed (fun i => x (.inl i)) ^ 2 *
      ((rampPacket R D.large l).mixed (fun i => x (.inr i)) *
       (rampPacket S D.large l).mixed (fun i => x (.inr i))) := by
    rw [attached,attached,merge_mixed,merge_mixed,sq,mul_mul_mul_comm]
  simp_rw [w]
  rw [split_complex (fun y => (D.sliced l e).mixed y ^ 2)
    (fun z => (rampPacket R D.large l).mixed z * (rampPacket S D.large l).mixed z),
    D.sliced_energy,D.packet_energy,Complex.ofReal_mul]
end Design
end
end Explicit
