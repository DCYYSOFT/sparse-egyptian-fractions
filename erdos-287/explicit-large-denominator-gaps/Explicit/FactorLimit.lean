import Explicit.PrimeSplit
namespace Explicit.Design
open LargeGaps Finset Filter
open scoped Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {k H p : ℕ} (D : Design k H p) (x y : ι → ℂ)
variable {t e : ℝ}

def outside (e t : ℝ) :=
  (∏' q : Above (H^2), factor univ e (phases x t) (phases y t) q) /
    ∏ q ∈ D.omitted, factor univ e (phases x t) (phases y t) q

theorem factor_nonzero (d : Fintype.card ι ≤ H) (he : |e| ≤ 1) (ht : 0 < t)
    (hx : ∀ i, 1 ≤ (x i).re) (hy : ∀ i, 1 ≤ (y i).re) (q : Above (H^2)) (b : 10000 ≤ H) :
    factor univ e (phases x t) (phases y t) q ≠ 0 := by
  have a : raw univ e x y t q.val ≠ 0 := by
    have c := raw_small d b q he ht x y hx hy
    intro z
    rw [z,zero_sub,norm_neg,norm_one] at c
    norm_num at c
  apply div_ne_zero a
  exact prod_ne_zero_iff.mpr fun i _ => basic_nonzero ht.le (zero_le_one.trans (hx i))
    (zero_le_one.trans (hy i)) ⟨q.val,q.property.1⟩

theorem factor_limit_pool (d : Fintype.card ι ≤ H) (he : |e| ≤ 1) (ht : 0 < t)
    (hx : ∀ i, 1 ≤ (x i).re) (hy : ∀ i, 1 ≤ (y i).re) :
    Tendsto (fun B => ∏ q ∈ D.poolAt B, factor univ e (phases x t) (phases y t) q)
      atTop (𝓝 (D.outside x y e t)) := by
  let f := factor (w := H^2) univ e (phases x t) (phases y t)
  have m : Multipliable f := (factor_bound univ he (phases x t) (phases y t)
    (fun q i _ => pWave_bound q.property.1.pos (zero_le_one.trans (hx i)) ht.le)
    (fun q i _ => pWave_bound q.property.1.pos (zero_le_one.trans (hy i)) ht.le)).1
  have z : ∏ q ∈ D.omitted, f q ≠ 0 := prod_ne_zero_iff.mpr fun q _ =>
    factor_nonzero x y d he ht hx hy q D.large
  apply ((m.hasProd.comp (cutoff_top _)).div_const (∏ q ∈ D.omitted, f q)).congr'
  filter_upwards [eventually_ge_atTop D.forbidden] with B h
  change (∏ q ∈ LargeGaps.cutoff (H^2) B, f q) / _ = _
  rw [D.split_pool h,mul_div_cancel_left₀ _ z]
end
end Explicit.Design
