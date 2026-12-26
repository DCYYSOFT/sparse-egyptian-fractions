import LargeGaps.DiffRatio
import LargeGaps.PrimePassage
import LargeGaps.FromLocal
namespace LargeGaps
open Filter Finset Design
noncomputable section

def JointInput : Prop :=
  ∀ {m g h : ℕ} {r δ a b : ℝ} {L : Lines (Fin h)} (D : Design L a b δ),
    2*h ≤ D.w → 1/4 < r → r < 3/11 →
    (1+11*r)/4+2*δ < 1 → 7*r/2+5*δ/2 < 1 →
    ∀ v : ShortWeight m g r, ∀ e : Order h 2, ∀ η : ℝ, 0 < η →
      ∀ᶠ N in atTop, D.jointMean e v.v N ≤ twoK δ h / fullI δ h * lineEnergy v.v ^ 2 + η

theorem rough_loss {m g : ℕ} {r : ℝ} (hr : 0 < r) (v : ShortWeight m g r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℕ} {L : Lines (Fin h)} {a b δ u : ℝ} (D : Design L a b δ),
      2*h ≤ D.w → 0 < u → 2*δ+2*r+u < 1 → spacing δ h * 2^scaleCount h ≤ u →
      ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop,
        D.upperMean i v.v N - D.rawMean i u v.v N ≤ betaWeight δ h * C * u^2 + η := by
  obtain ⟨K,hk,en⟩ := v.v.diff_energy hr v.cut
  refine ⟨8*(2*(K+2)),by positivity,?_⟩
  intro h L a b δ u D hw hu room cut i
  exact D.loss_passage hw i v hr hu room cut (by positivity)
    (D.diff_ratio i v.v hr v.cut (by linarith) hk en)

theorem two_inputs (dist : WindowDistribution) (joint : JointInput) : LocalInput := by
  intro m g r δ rl ru dp du first second v
  obtain ⟨C,hc,bound⟩ := rough_loss (by linarith : 0 < r) v
  refine ⟨C,hc,?_⟩
  intro u hu hu' room h L a b D hw cut
  exact ⟨fun i => D.prime_passage dist i hu hu' cut,bound D hw hu room cut,
    joint D hw rl ru first second v⟩

theorem count_from_two (dist : WindowDistribution) (joint : JointInput) :
    TheoremOne := count_from_local (two_inputs dist joint)

theorem gaps_from_two (dist : WindowDistribution) (joint : JointInput) :
    Target := reduction (count_from_two dist joint)
end
end LargeGaps
