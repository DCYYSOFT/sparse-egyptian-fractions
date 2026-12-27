import Explicit.DivideTransform
namespace Explicit
open LargeGaps MeasureTheory Finset Filter
noncomputable section
variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
variable (T : Transform ι μ) (U : Transform κ ν)
def mergeTransform : Transform (ι ⊕ κ) (μ.prod ν) where
  x z := Sum.elim (T.x z.1) (U.x z.2)
  g z := T.g z.1 * U.g z.2
  xm i := by
    cases i with
    | inl i => exact (T.xm i).comp measurable_fst
    | inr i => exact (U.xm i).comp measurable_snd
  hx z i := by cases i <;> simp [T.hx,U.hx]
  finite := T.finite.mul_prod U.finite
  moment := by
    apply (T.moment.mul_prod U.moment).congr
    apply Eventually.of_forall
    intro z
    simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,norm_mul]
    ring

theorem merge_inverse (y : ι ⊕ κ → ℝ) :
    (mergeTransform T U).inverse y =
      T.inverse (fun i => y (.inl i))*U.inverse (fun i => y (.inr i)) := by
  rw [Transform.inverse,Transform.inverse,Transform.inverse,← integral_prod_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  simp only [mergeTransform,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
  ring

theorem merge_mixed (y : ι ⊕ κ → ℝ) :
    (mergeTransform T U).mixed y =
      T.mixed (fun i => y (.inl i))*U.mixed (fun i => y (.inr i)) := by
  rw [Transform.mixed,Transform.mixed,Transform.mixed,← integral_prod_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  simp only [mergeTransform,laplace,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
  ring
end
end Explicit
