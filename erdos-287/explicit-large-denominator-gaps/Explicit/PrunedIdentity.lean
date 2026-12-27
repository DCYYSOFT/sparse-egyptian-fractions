import Explicit.BasicAdjust
import Explicit.OutsideBound
namespace Explicit.Design
open LargeGaps Finset MeasureTheory
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p : ℕ} (D : Design k H p) (A : Spectrum ι μ) {t : ℝ}

theorem omitted_eq (e : ℝ) (a : 0 ≤ t) (z : β) :
    A.partialProduct e t D.omitted z =
    (∏ q ∈ D.omitted, factor univ e (phases (A.x z) t) (phases (A.y z) t) q) *
      ∏ i, ∏ q ∈ D.omitted, unitFactor (A.x z i) (A.y z i) t q.val := by
  rw [prod_comm (s := univ),← prod_mul_distrib]
  apply prod_congr rfl
  intro q _
  have nz : (∏ i, unitFactor (A.x z i) (A.y z i) t q.val) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => basic_nonzero a (zero_le_one.trans (A.hx z i))
      (zero_le_one.trans (A.hy z i)) ⟨q.val,q.property.1⟩
  exact (div_mul_cancel₀ (raw univ e (A.x z) (A.y z) t q.val) nz).symm

theorem pruned_eq (e : ℝ) (a : 0 ≤ t) (z : β) :
    D.pruned A e t z = (t:ℂ)^Fintype.card ι * D.outside (A.x z) (A.y z) e t *
      ∏ i, zetaPair (A.x z i) (A.y z i) t / D.basic (A.x z i) (A.y z i) t := by
  rw [pruned,D.omitted_eq A e a z,normalized,outside]
  simp_rw [D.basic_split,dividedPair]
  rw [prod_div_distrib,prod_div_distrib,prod_mul_distrib]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end
end Explicit.Design
