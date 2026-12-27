import Explicit.RampPacket
import Explicit.ActualSpectrum
namespace Explicit.Design
open Geometry Finset LargeGaps MeasureTheory Filter Real Mark
noncomputable section
variable {k H d p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H d)
variable {ι : Type*} [Fintype ι] (R : ι → RampData)

def attached := mergeTransform (D.sliced l e) (rampPacket R D.large l)
def sheet (y : Fin (H-d) ⊕ ι → ℝ) :=
  D.sectionAt l e (fun i => y (.inl i)) * ∏ i, (R i).shape (1000*H) (y (.inr i))

theorem attached_inverse (y : Fin (H-d) ⊕ ι → ℝ) (u : ∀ i, 0 ≤ y i) :
    (D.attached l e R).inverse y = (D.sheet l e R y:ℂ) := by
  rw [attached,merge_inverse,D.sliced_inverse l e _ (fun i => u (.inl i)),
    packet_inverse R D.large l _ (fun i => u (.inr i)),sheet,Complex.ofReal_mul,Complex.ofReal_prod]

theorem sliced_sharp :
    (∫ z, loneWeight (D.sliced l e) H z ∂bulkMeasure k) ≤ (H:ℝ)^(8000*H) := by
  have h : Fintype.card (Label k) = H := by simp [Label,Vertex,D.size]
  obtain ⟨i,b⟩ := superpose_cost (embed (D.singleTest l).toSmoothLine)
    (embed D.totalTest.toSmoothLine) h
  obtain ⟨j,c⟩ := divide_cost (D.bulk l) H i
  exact (section_cost _ e j).2.trans (c.trans (b.trans (combined_sharp D.large _ _)))

theorem attached_cost (m : Fintype.card ι ≤ 2) :
    Integrable (loneWeight (D.attached l e R) H) ((bulkMeasure k).prod MeasureTheory.volume) ∧
    (∫ z, loneWeight (D.attached l e R) H z ∂(bulkMeasure k).prod MeasureTheory.volume) ≤ momentCap H := by
  obtain ⟨i,b⟩ := packet_cost R D.large l m
  obtain ⟨j,c⟩ := merge_cost _ _ H (D.sliced_cost l e).1 i
  refine ⟨j,c.trans ((mul_le_mul (D.sliced_sharp l e) b
    (integral_nonneg (weight_pos _ _)) (by positivity)).trans ?_)⟩
  rw [← pow_add]
  have h := D.large
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ H by omega))
    (by omega : 8000*H+7000*H ≤ 2000000*H)
end
end Explicit.Design
