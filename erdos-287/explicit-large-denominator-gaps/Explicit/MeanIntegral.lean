import Explicit.PrunedLimit
namespace Explicit.Design
open Geometry LargeGaps Finset Filter MeasureTheory
open scoped Topology
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β} [SigmaFinite μ]
variable {k H p M : ℕ} (D : Design k H p)
theorem mean_integral [DecidableEq ι] (T : Transform ι μ) (d : Fintype.card ι ≤ H)
    {F : (ι → ℝ) → ℝ} (hf : ∀ r, (∀ i, 0 ≤ r i) → T.inverse r = (F r:ℂ))
    (prime : Bool) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun B => signedMean prime (D.poolAt B) F t) atTop
      (𝓝 (D.mainIntegral T.square (selector prime) t).re) := by
  have e (x : ι → ℕ) : T.coefficient t x = (realCoeff F t x:ℂ) := by
    rw [Transform.coefficient,realCoeff,hf _ (fun i => mul_nonneg ht.le
      (Real.log_natCast_nonneg _))]
    push_cast
    rfl
  have a (B : ℕ) : finiteMean prime (D.poolAt B) (T.square.inversePair t) =
      (signedMean prime (D.poolAt B) F t:ℂ) := by
    unfold finiteMean signedMean
    simp_rw [T.square_pair,e]
    push_cast
    rfl
  have u := D.integrated_pool T.square d prime ht
  simp_rw [a] at u
  exact Complex.continuous_re.continuousAt.tendsto.comp u

theorem mass_limit (m : onset H ≤ M) (l : 1940400 ≤ Real.log H) (T : Transform (Label k) μ)
    (hf : ∀ r, (∀ i, 0 ≤ r i) → T.inverse r = (D.tailIntegral l r:ℂ)) :
    10^20 * |(D.weights l (scale M)).mass - D.width*scale M/D.modulus *
      (D.mainIntegral T.square 0 (Real.log (scale M))⁻¹).re| ≤ (D.energy m l).I := by
  have d : Fintype.card (Label k) ≤ H := by simp [Label,Vertex,D.size]
  have t := D.mean_integral T d hf false (inv_pos.mpr (D.log_pos_scale m))
  apply le_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul t)).abs)
  filter_upwards [eventually_ge_atTop (D.ceiling (scale M))] with B h
  exact D.mass_rounding m l h
end
end Explicit.Design
