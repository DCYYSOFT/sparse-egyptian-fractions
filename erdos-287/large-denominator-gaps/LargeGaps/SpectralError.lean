import LargeGaps.UniformIntegral
import LargeGaps.CoefficientLimit
namespace LargeGaps.Spectrum
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
    (A : Spectrum ι μ) {w : ℕ}

theorem uniform_error (hw : (univ : Finset ι).card+1 ≤ w)
    (M : β → ℝ) (mm : Measurable M) (mp : ∀ z, 0 ≤ M z)
    (mi : Integrable (fun z => M z * ∏ i, (‖A.x z i‖^2*‖A.y z i‖^2)) μ)
    {η : ℝ} (he : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (B : Spectrum ι μ), B.x = A.x → B.y = A.y →
      ∀ c : ℝ, 0 ≤ c → (∀ z, ‖B.g z‖ ≤ c*M z) →
      ‖B.mainTerm w 0 t - (ratio w (univ : Finset ι).card 0:ℂ) * B.energyTerm‖ ≤ c*η := by
  let f := fun t z => normalized w univ 0 (A.x z) (A.y z) t
  let g := fun z => (ratio w (univ : Finset ι).card 0:ℂ) *
    ∏ i, (A.x z i*A.y z i/(A.x z i+A.y z i))
  have e : |(0:ℝ)| ≤ 1 := by norm_num
  have fm : ∀ᶠ t in 𝓝[>] (0:ℝ), Measurable (f t) :=
    by filter_upwards [self_mem_nhdsWithin] with t ht; exact A.measurable_normalized w e ht
  have gm : Measurable g := by
    apply measurable_const.mul
    apply Finset.measurable_prod
    intro i _
    exact ((A.xm i).mul (A.ym i)).div ((A.xm i).add (A.ym i))
  have lim (z : β) : Tendsto (fun t => f t z) (𝓝[>] (0:ℝ)) (𝓝 (g z)) :=
    normalized_limit w univ e (density_product (Nat.le_of_succ_le hw)).1 _ _
      (fun i _ => zero_lt_one.trans_le (A.hx z i)) (fun i _ => zero_lt_one.trans_le (A.hy z i))
  obtain ⟨C,_,b⟩ := normalized_majorant w (univ : Finset ι)
  let U := fun z => C*∏ i, (‖A.x z i‖^2*‖A.y z i‖^2)
  have bd : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, ‖f t z‖ ≤ U z :=
    b.mono (fun _ h z => h 0 e _ _ (fun i _ => A.hx z i) (fun i _ => A.hy z i))
  have int : Integrable (fun z => M z*U z) μ := by
    simpa only [U,mul_left_comm C] using mi.const_mul C
  filter_upwards [uniform_integral fm gm lim bd mm mp int he] with t ht B hx hy c cp u
  have h := ht B.g c cp B.finite.aestronglyMeasurable u
  rw [mainTerm,energyTerm,← integral_const_mul,hx,hy]
  simpa only [g,f,mul_left_comm (ratio w (univ : Finset ι).card 0:ℂ)] using h
end
end LargeGaps.Spectrum
