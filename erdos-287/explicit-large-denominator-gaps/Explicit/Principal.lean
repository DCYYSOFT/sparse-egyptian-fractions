import Explicit.LowRatio
namespace Explicit.Design
open LargeGaps Finset MeasureTheory
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p : ℕ} (D : Design k H p) (A : Spectrum ι μ) {t : ℝ}

def multiplierAt (d : ℕ) (t : ℝ) := t^d * Local.constant H D.forbidden * D.boost^d
def principal (t : ℝ) (z : β) :=
  (D.multiplierAt (Fintype.card ι) t:ℂ) *
    ∏ i, A.x z i * A.y z i / (A.x z i + A.y z i)

theorem pruned_split (e : ℝ) (a : 0 ≤ t) (z : β) :
    D.pruned A e t z = D.principal A t z * D.remainder (A.x z) (A.y z) e t := by
  have u : (Local.constant H D.forbidden:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [D.pruned_eq A e a z,principal,remainder,multiplierAt]
  simp_rw [fun i => D.coord_split a (zero_lt_one.trans_le (A.hx z i))
    (zero_lt_one.trans_le (A.hy z i))]
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ]
  push_cast
  field_simp [u]
end
end Explicit.Design
