import Explicit.AttachedEstimate
namespace Explicit
open LargeGaps Real Filter Mark Finset
open scoped Topology
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k H p M : ℕ}
def pairedMean {w : ℕ} (prime : Bool) (S : Finset (Above w))
    (F G : (ι → ℝ) → ℝ) (t : ℝ) :=
  ∑ a : S → Pick ι, (denom prime (jointMod (underlying S) a):ℝ)⁻¹ *
    (realCoeff F t (side (underlying S) a false) * realCoeff G t (side (underlying S) a true))

namespace Design
variable (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
omit [DecidableEq ι] in
theorem attached_coeff (R : ι → RampData) {t : ℝ} (ht : 0 < t) (x : Fin (H-2) ⊕ ι → ℕ) :
    (D.attached l e R).coefficient t x = (realCoeff (D.sheet l e R) t x:ℂ) := by
  rw [Transform.coefficient,realCoeff,D.attached_inverse l e R _ (fun i => mul_nonneg ht.le
    (Real.log_natCast_nonneg _))]
  push_cast
  rfl

theorem attached_limit (m : onset H ≤ M) (R S : ι → RampData) (d : Fintype.card ι ≤ 2)
    (prime : Bool) :
    Tendsto (fun B => pairedMean prime (D.poolAt B) (D.sheet l e R) (D.sheet l e S)
      (log (scale M))⁻¹) atTop (𝓝 (D.pairMain l e R S prime (scale M))) := by
  have h := D.large
  have t := inv_pos.mpr (D.log_pos_scale m)
  have a (B : ℕ) : finiteMean prime (D.poolAt B) ((D.pairSpectrum l e R S).inversePair
      (log (scale M))⁻¹) = (pairedMean prime (D.poolAt B) (D.sheet l e R) (D.sheet l e S)
      (log (scale M))⁻¹:ℂ) := by
    unfold finiteMean pairedMean pairSpectrum
    simp_rw [cross_coeff,D.attached_coeff l e R t,D.attached_coeff l e S t]
    push_cast
    rfl
  have u := D.integrated_pool (D.pairSpectrum l e R S) (by simp;omega) prime t
  simp_rw [a] at u
  exact Complex.continuous_re.continuousAt.tendsto.comp u
end Design
end
end Explicit
