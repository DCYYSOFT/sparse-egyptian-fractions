import Explicit.MarkEstimate
namespace Explicit.Design
open LargeGaps Real Filter Mark Finset
open scoped Topology
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R S : Fin 1 → RampData) (q : Above (H^2))
theorem mark_limit (m : onset H ≤ M) (hq : ¬q.val ∣ D.forbidden) :
    Tendsto (fun B => pairedMean true ((D.poolAt B).erase q) (D.sheet l e R) (D.sheet l e S)
      (log (scale M))⁻¹) atTop (𝓝 (D.markMain l e R S q (scale M))) := by
  have h := D.large
  have t := inv_pos.mpr (D.log_pos_scale m)
  have a (B : ℕ) : finiteMean true ((D.poolAt B).erase q) ((D.pairSpectrum l e R S).inversePair
      (log (scale M))⁻¹) = (pairedMean true ((D.poolAt B).erase q) (D.sheet l e R) (D.sheet l e S)
      (log (scale M))⁻¹:ℂ) := by
    unfold finiteMean pairedMean pairSpectrum
    simp_rw [cross_coeff,D.attached_coeff l e R t,D.attached_coeff l e S t]
    push_cast
    rfl
  have u := D.integrated_erased (D.pairSpectrum l e R S) q hq (by simp;omega) true t
  simp_rw [a] at u
  exact Complex.continuous_re.continuousAt.tendsto.comp u
end
end Explicit.Design
