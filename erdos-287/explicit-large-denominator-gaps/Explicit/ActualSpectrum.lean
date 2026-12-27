import Explicit.SliceRoom
namespace Explicit.Design
open Geometry Finset LargeGaps MeasureTheory Filter Real
noncomputable section
variable {k H d p : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H d)

def bulk := superpose (Label k) (embed (D.singleTest l).toSmoothLine) (embed D.totalTest.toSmoothLine)
def sliced := sectionTransform (divided (D.bulk l)) e

theorem bulk_inverse (r : Label k → ℝ) (h : ∀ i, 0 ≤ r i) :
    (D.bulk l).inverse r = (D.density l r:ℂ) := by
  rw [bulk,superpose_value,density,Complex.ofReal_mul,Complex.ofReal_prod]
  exact congrArg₂ (· * ·) (prod_congr rfl fun j _ => D.single_value l (h j))
    (D.total_value (sum_nonneg fun j _ => h j))

theorem sliced_inverse (r : Fin (H-d) → ℝ) (h : ∀ i, 0 ≤ r i) :
    (D.sliced l e).inverse r = (D.sectionAt l e r:ℂ) := by
  rw [sliced,section_inverse,tail_inverse,sectionAt,tailIntegral,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  apply D.bulk_inverse
  intro i
  apply le_trans _ (hx i)
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [h]

theorem sliced_energy :
    (∫ r, (D.sliced l e).mixed r ^ 2 ∂orthant (Fin (H-d))) = (D.sectionCore l d:ℂ) :=
  D.section_mixed_energy l e (D.bulk l) (D.bulk_inverse l)

abbrev bulkMeasure (k : ℕ) :=
  (MeasureTheory.volume : Measure ℝ).prod (MeasureTheory.volume : Measure (Label k → ℝ))

theorem sliced_cost :
    Integrable (loneWeight (D.sliced l e) H) (bulkMeasure k) ∧
    (∫ z, loneWeight (D.sliced l e) H z ∂bulkMeasure k) ≤ momentCap H := by
  have h : Fintype.card (Label k) = H := by simp [Label,Vertex,D.size]
  obtain ⟨i,b⟩ := superpose_cost (embed (D.singleTest l).toSmoothLine)
    (embed D.totalTest.toSmoothLine) h
  obtain ⟨j,c⟩ := divide_cost (D.bulk l) H i
  obtain ⟨u,v⟩ := section_cost _ e j
  exact ⟨u,v.trans (c.trans (b.trans (combined_cost D.large _ _)))⟩
end
end Explicit.Design
