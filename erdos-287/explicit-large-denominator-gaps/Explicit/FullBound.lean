import Explicit.AbsoluteEuler
import Explicit.LowFrequency
namespace Explicit.Design
open Finset LargeGaps Filter MeasureTheory
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p : ℕ} (D : Design k H p) (A : Spectrum ι μ) {e L : ℝ}

theorem full_bound (m : Fintype.card ι ≤ H) (b : |e| ≤ 1) (a : 3 ≤ L) (z : β) :
    ‖D.pruned A e L⁻¹ z‖ ≤ (2*L)^(6*H) := by
  have ht : 0 < L⁻¹ := inv_pos.mpr (by linarith)
  have j : Function.Injective (asPrime (w := H^2)) :=
    fun _ _ h => Subtype.ext (congrArg (fun q : Nat.Primes => q.val) h)
  apply le_of_tendsto (D.pool_limit A m b ht z).norm
  refine Eventually.of_forall fun B => ?_
  have u := (real_euler_partial ht ((D.poolAt B).image asPrime)).trans (zeta_upper a)
  rw [prod_image j.injOn] at u
  rw [Spectrum.partialProduct,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun q _ =>
    raw_majorant (H := H) univ (A.x z) (A.y z) q (by rwa [card_univ]) ht b
      (fun i _ => A.hx z i) (fun i _ => A.hy z i)).trans ?_
  rw [prod_pow]
  exact pow_le_pow_left₀ (prod_nonneg fun q _ => add_nonneg zero_le_one (euler_pos ht _).1) u _
end
end Explicit.Design
