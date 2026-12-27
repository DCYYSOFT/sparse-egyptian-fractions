import Explicit.LocalRemoval
namespace Explicit.Design
open Geometry LargeGaps Finset Filter MeasureTheory
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p : ℕ} (D : Design k H p) (A : Spectrum ι μ)

variable (q : Above (H^2))
def localFactor (e t : ℝ) (z : β) := raw univ e (A.x z) (A.y z) t q.val

include D in
theorem factor_bounds (d : Fintype.card ι ≤ H) {e t : ℝ} (he : |e| ≤ 1) (ht : 0 < t) (z : β) :
    localFactor A q e t z ≠ 0 ∧ ‖(localFactor A q e t z)⁻¹‖ ≤ 2 ∧
    ‖(localFactor A q e t z)⁻¹-1‖ ≤ 2*(6*H/(q.val:ℝ)) :=
  remove_local (raw_small d D.large q he ht _ _ (A.hx z) (A.hy z))
    (raw_distance d q he ht _ _ (A.hx z) (A.hy z))

variable (hq : ¬ q.val ∣ D.forbidden)
include hq
theorem erased_limit (d : Fintype.card ι ≤ H) {e t : ℝ} (he : |e| ≤ 1) (ht : 0 < t) (z : β) :
    Tendsto (fun B => A.partialProduct e t ((D.poolAt B).erase q) z) atTop
      (𝓝 (D.pruned A e t z / localFactor A q e t z)) := by
  apply ((D.pool_limit A d he ht z).div_const (localFactor A q e t z)).congr'
  filter_upwards [eventually_ge_atTop q.val] with B h
  have a : q ∈ D.poolAt B := mem_filter.mpr ⟨cutoff_covers _ _ q h,hq⟩
  rw [div_eq_iff (D.factor_bounds A q d he ht z).1]
  exact (prod_erase_mul _ _ a).symm

def erasedIntegral (e t : ℝ) := ∫ z, A.g z * (D.pruned A e t z / localFactor A q e t z) ∂μ

theorem integrated_erased [DecidableEq ι] (d : Fintype.card ι ≤ H)
    (prime : Bool) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun B => finiteMean prime ((D.poolAt B).erase q) (A.inversePair t)) atTop
      (𝓝 (D.erasedIntegral A q (selector prime) t)) := by
  simp_rw [← A.finite_integral prime ht]
  obtain ⟨C,_,h⟩ := raw_bound (H^2) (univ : Finset ι) ht
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖A.g z‖ * C)
  · exact Eventually.of_forall fun B =>
      A.finite.aestronglyMeasurable.mul (A.measurable_partial _ _ _).aestronglyMeasurable
  · refine Eventually.of_forall fun B => Eventually.of_forall fun z => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (h _ (selector_le prime) _ _ (fun i _ => A.hx z i) (fun i _ => A.hy z i) _) (norm_nonneg _)
  · exact A.finite.norm.mul_const C
  · exact Eventually.of_forall fun z => (D.erased_limit A q hq d (selector_le prime) ht z).const_mul _

variable [SigmaFinite μ]
theorem erased_mean [DecidableEq ι] (T : Transform ι μ) (d : Fintype.card ι ≤ H)
    {F : (ι → ℝ) → ℝ} (hf : ∀ r, (∀ i, 0 ≤ r i) → T.inverse r = (F r:ℂ))
    (prime : Bool) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun B => signedMean prime ((D.poolAt B).erase q) F t) atTop
      (𝓝 (D.erasedIntegral T.square q (selector prime) t).re) := by
  have e (x : ι → ℕ) : T.coefficient t x = (realCoeff F t x:ℂ) := by
    rw [Transform.coefficient,realCoeff,hf _ (fun i => mul_nonneg ht.le
      (Real.log_natCast_nonneg _))]
    push_cast
    rfl
  have a (B : ℕ) : finiteMean prime ((D.poolAt B).erase q) (T.square.inversePair t) =
      (signedMean prime ((D.poolAt B).erase q) F t:ℂ) := by
    unfold finiteMean signedMean
    simp_rw [T.square_pair,e]
    push_cast
    rfl
  have u := D.integrated_erased T.square q hq d prime ht
  simp_rw [a] at u
  exact Complex.continuous_re.continuousAt.tendsto.comp u

end
end Explicit.Design
