import LargeGaps.ForcedLimit
import LargeGaps.ExactLog
namespace LargeGaps
open Finset MeasureTheory Filter Lines
open scoped Classical Topology
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} {s : ℝ}

def signedPiece {S : Finset (Above w)} (H : (ι → ℝ) → ℝ) (t : ℝ) (f : S → Pick ι) :=
  (denom true (jointMod (underlying S) f):ℂ)⁻¹ * (pairedCoeff H t f:ℂ)

theorem forced_log (hw : 12 * Fintype.card ι ≤ w) (S : Finset κ) (f : κ → ι → SmoothLine)
    (hs : s ≤ 2) (h : narrow (tensorSum S f) s) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ P : Finset (Above w), P ⊆ cutoff w (N^2) →
      ∀ g : P → Pick ι, (∀ p, g p ≠ none) →
      ‖∑ a : cutoff w (N^2) → Pick ι, if agrees g a then
        signedPiece (tensorSum S f) (Real.log N)⁻¹ a else 0‖ ≤
          4^P.card/(blanket P:ℝ)*((Real.log N)⁻¹^Fintype.card ι * K) := by
  obtain ⟨K,hK,bK⟩ := (combination S f).square.abs_bounded w
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_gt_atTop 1,(tendsto_inv_atTop_nhdsGT_zero.comp l).eventually bK]
    with N hn u P hp g hg
  have pos : (1:ℝ)<N := by exact_mod_cast hn
  have p := Real.log_pos pos
  have hf : upperSupport (combination S f).inverse 2 := by
    intro r hr nz j
    apply le_trans _ hs
    apply narrow_coord h r hr _ j
    intro e
    apply nz
    rw [combination_value]
    simpa only [tensorSum,Complex.ofReal_sum,Complex.ofReal_prod,Complex.ofReal_zero] using
      congrArg Complex.ofReal e
  have b := (combination S f).bounded_square hf (inv_pos.mpr p)
  rw [div_inv_eq_mul,mul_comm (2:ℝ),← Real.rpow_def_of_pos (by positivity),
    Real.rpow_two,← Nat.cast_pow,Nat.ceil_natCast] at b
  have t := (combination S f).square.forced_limit (cutoff_covers w (N^2)) hp hw g hg
    (inv_pos.mpr p) b
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show (combination S f).square.absEuler w (Real.log N)⁻¹ ≤ K from u)
    (pow_nonneg (inv_pos.mpr p).le (Fintype.card ι))) (by positivity))
  convert t using 2
  unfold forcedMean
  apply sum_congr rfl
  intro a _
  rw [Transform.square_pair,combo_coeff,combo_coeff]
  simp only [signedPiece,pairedCoeff,Complex.ofReal_mul,ite_mul,zero_mul]
end
end LargeGaps
