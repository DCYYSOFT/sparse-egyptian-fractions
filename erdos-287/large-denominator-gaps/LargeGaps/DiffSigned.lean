import LargeGaps.WaveSquare
import LargeGaps.ExactLog
namespace LargeGaps
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

theorem diff_signed (hw : (univ : Finset ι).card+1 ≤ w)
    (i : ι) (S : Finset κ) (f : κ → ι → SmoothLine) {η : ℝ} (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ (x : ℝ), 0 < x → ∀ (g : κ → ι → SmoothLine),
      (∀ a j, g a j = if j = i then (f a j).diff x else f a j) →
      ∀ s : ℝ, s ≤ 2 → narrow (tensorSum S g) s →
      |signedMean false (cutoff w (N^2)) (tensorSum S g) (Real.log N)⁻¹ * Real.log N ^ Fintype.card ι -
        ratio w (Fintype.card ι) 0 * (∫ r, mixedSum S g r ^ 2 ∂orthant ι)| ≤ x^2*η := by
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have a := (tendsto_inv_atTop_nhdsGT_zero.comp l).eventually (wave_square hw i S f he)
  filter_upwards [a,eventually_gt_atTop 1] with N h hn x hx g hg s hs bound
  have z := h x hx g hg
  simp only [Function.comp_apply,exact_log w hn S g hs bound,Transform.square_energy,
    combo_energy,card_univ,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at z
  exact z
end
end LargeGaps
