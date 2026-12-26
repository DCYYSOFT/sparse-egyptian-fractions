import LargeGaps.WaveEnvelope
import LargeGaps.SquareError
namespace LargeGaps
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

theorem wave_square (hw : (univ : Finset ι).card+1 ≤ w)
    (i : ι) (S : Finset κ) (f : κ → ι → SmoothLine) {η : ℝ} (he : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (x : ℝ), 0 < x → ∀ (g : κ → ι → SmoothLine),
      (∀ a j, g a j = if j = i then (f a j).diff x else f a j) →
      ‖(combination S g).square.mainTerm w 0 t -
        (ratio w (univ : Finset ι).card 0:ℂ) * (combination S g).square.energyTerm‖ ≤ x^2*η := by
  have t := (combination S f).square_error hw (waveEnvelope i S f)
    (envelope_meas i S f) (envelope_nn i S f) (envelope_int i S f) he
  filter_upwards [t] with t ht x hx g hg
  exact ht (combination S g) rfl x hx (envelope_bound i S f g hx hg)
end
end LargeGaps
