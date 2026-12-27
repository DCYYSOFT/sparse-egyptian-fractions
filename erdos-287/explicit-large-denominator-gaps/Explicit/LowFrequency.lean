import Explicit.FrequencyScale
import Explicit.Principal
namespace Explicit.Design
open LargeGaps Finset MeasureTheory Real
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p M : ℕ} (D : Design k H p) (A : Spectrum ι μ)

def low (L : ℝ) (z : β) :=
  (∀ i, ‖A.x z i‖ ≤ 2*L^(1/8:ℝ)) ∧ (∀ i, ‖A.y z i‖ ≤ 2*L^(1/8:ℝ))

theorem low_frequency (m : onset H ≤ M) (prime : Bool)
    (d : Fintype.card ι + prime.toNat = H) (z : β) (h : low A (log (scale M)) z) :
    let L := log (scale M)
    ‖D.pruned A (selector prime) L⁻¹ z - D.principal A L⁻¹ z‖ ≤
      ‖D.principal A L⁻¹ z‖ * L^(-(3/8):ℝ) := by
  intro L
  have l : 0 < L := D.log_pos_scale m
  have c := frequency_error (show (10000:ℝ) ≤ H by exact_mod_cast D.large)
    (frequency_room D.large m)
  have r := D.low_ratio (A.x z) (A.y z) prime d (inv_pos.mpr l)
    (by positivity : 0 ≤ L⁻¹*(2*L^(1/8:ℝ))) (A.hx z) (A.hy z)
    (fun i => mul_le_mul_of_nonneg_left (h.1 i) (by positivity))
    (fun i => mul_le_mul_of_nonneg_left (h.2 i) (by positivity)) (c.1.trans c.2)
  rw [D.pruned_split A _ (inv_pos.mpr l).le,← mul_sub_one,norm_mul]
  exact mul_le_mul_of_nonneg_left (r.trans c.1) (norm_nonneg _)
end
end Explicit.Design
