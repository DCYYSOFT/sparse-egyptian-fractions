import LargeGaps.BandError
namespace LargeGaps.Design
open Finset Filter Lines
open scoped Topology SchwartzMap
noncomputable section
variable {h R : ℕ} {L : Lines (Fin h)} {a b δ l r c : ℝ} (D : Design L a b δ)

def compareLog (i : Fin h) (ψ : 𝓢(ℝ,ℂ)) (R : ℕ) (l r v c : ℝ) (N : ℕ) :=
  (D.bandError i ψ R N + D.mainFactor N *
    (bandTheta l r N * Real.log (v*N) / (N*Real.log N))) / (Real.log (c*N) / Real.log N)

theorem compare_limit (i : Fin h) (ψ : 𝓢(ℝ,ℂ)) (p : 0 < R)
    (w : ∀ᶠ N : ℕ in atTop, WindowRange ψ N (R*N))
    (hw : 12*(h-1) ≤ D.w) (hs : δ ≤ 1/1000)
    (lp : 0 < l) (lr : l < r) {v : ℝ} (vp : 0 < v) (cp : 0 < c) :
    Tendsto (D.compareLog i ψ R l r v c) atTop (𝓝 (D.factorLimit * (r-l))) := by
  simpa only [zero_add,div_one] using!
    (((D.band_error i ψ p w hw hs).add (D.factor_limit.mul (band_theta_scaled lp lr vp))).div
      (log_rel cp) one_ne_zero)

theorem scaled_identity (i : Fin h) (ψ : 𝓢(ℝ,ℂ)) (R : ℕ) (c : ℝ) (N : ℕ) :
    D.scaledLog i N * (Real.log (c*N) / Real.log N) - D.bandError i ψ R N =
    (D.primeLog i N * Real.log (c*N) - D.smoothLineSum i ψ N R) *
      (D.lineScale i * Real.log N ^ (h-1) / (N*Real.log N)) +
      D.mainFactor N * ((primeMass ψ N (R*N)).re / (N*Real.log N)) := by
  unfold scaledLog bandError
  ring
end
end LargeGaps.Design
