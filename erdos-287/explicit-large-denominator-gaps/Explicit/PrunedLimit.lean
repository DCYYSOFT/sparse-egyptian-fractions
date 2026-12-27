import Explicit.Omission
namespace Explicit.Design
open LargeGaps Finset Filter MeasureTheory
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p : ℕ} (D : Design k H p) (A : Spectrum ι μ)

def pruned (e t : ℝ) (z : β) :=
  ((t:ℂ)^Fintype.card ι * normalized (H^2) univ e (A.x z) (A.y z) t) /
    A.partialProduct e t D.omitted z

theorem pool_limit (d : Fintype.card ι ≤ H) {e t : ℝ} (he : |e| ≤ 1) (ht : 0 < t) (z : β) :
    Tendsto (fun B => A.partialProduct e t (D.poolAt B) z) atTop (𝓝 (D.pruned A e t z)) := by
  have nz : A.partialProduct e t D.omitted z ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro q _
    have b := raw_small d D.large q he ht (A.x z) (A.y z) (A.hx z) (A.hy z)
    intro m
    rw [m,zero_sub,norm_neg,norm_one] at b
    norm_num at b
  unfold pruned
  rw [← card_univ]
  apply (((A.converges (H^2) he ht z).comp (cutoff_top _)).div_const
    (A.partialProduct e t D.omitted z)).congr'
  filter_upwards [eventually_ge_atTop D.forbidden] with B h
  change A.partialProduct e t (LargeGaps.cutoff (H^2) B) z / _ = _
  unfold Spectrum.partialProduct at nz ⊢
  rw [D.split_pool h,mul_div_cancel_left₀ _ nz]

def mainIntegral (e t : ℝ) := ∫ z, A.g z * D.pruned A e t z ∂μ

theorem integrated_pool [DecidableEq ι] (d : Fintype.card ι ≤ H)
    (prime : Bool) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun B => finiteMean prime (D.poolAt B) (A.inversePair t)) atTop
      (𝓝 (D.mainIntegral A (selector prime) t)) := by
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
  · exact Eventually.of_forall fun z => (D.pool_limit A d (selector_le prime) ht z).const_mul _
end
end Explicit.Design
