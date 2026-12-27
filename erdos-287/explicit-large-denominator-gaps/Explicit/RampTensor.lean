import Explicit.RampTail
import Explicit.TailFubini
namespace Explicit.Mark
open Real Smoothing LargeGaps MeasureTheory Finset
noncomputable section
variable {H : ℕ} {ι : Type*} [Fintype ι] (R : ι → RampData)
variable (h : 10000 ≤ H) (l : 1940400 ≤ log H)
def rampLines (i : ι) := embed ((R i).controlled h l).toSmoothLine
def rampTensor := divided (tensor (rampLines R h l))

theorem ramp_inverse (y : ι → ℝ) (u : ∀ i, 0 ≤ y i) :
    (rampTensor R h l).inverse y =
      ∏ i, (((R i).shape (1000*H) (y i)/(R i).amplitude:ℝ):ℂ) := by
  rw [rampTensor,tail_inverse]
  simp_rw [tensor_value]
  rw [volume_pi,← Set.pi_univ_Ici,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
      (fun i r => weightedValue (rampLines R h l i) r)]
  exact prod_congr rfl fun i _ => (R i).line_tail h l (u i)

theorem ramp_mixed (y : ι → ℝ) (u : ∀ i, 0 ≤ y i) :
    (rampTensor R h l).mixed y = (-1:ℂ)^Fintype.card ι *
      ∏ i, (((R i).gradient (1000*H) (y i)/(R i).amplitude:ℝ):ℂ) := by
  rw [rampTensor,divided_mixed,tensor_value]
  congr 1
  exact prod_congr rfl fun i _ => ((R i).controlled_value h l (u i)).trans
    (congrArg Complex.ofReal ((R i).amplitude_norm _ _))
end
end Explicit.Mark
