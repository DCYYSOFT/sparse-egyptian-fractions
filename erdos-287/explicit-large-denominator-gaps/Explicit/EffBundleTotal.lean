import Explicit.OscLevels
import Explicit.WindowModes
import LargeGaps.TotalError
namespace LargeGaps.Effective
open Finset FourierTransform
open scoped SchwartzMap
noncomputable section
open Explicit.Oscillation
theorem bundle_total {α : Type*} {dim J₀ : ℕ} (large : 10000 ≤ dim) (ll : 1940400 ≤ Real.log dim)
    (onsetJ : Explicit.onset dim ≤ J₀) (f : 𝓢(ℝ, ℂ)) {K : ℝ} (win : WindowBound f K)
    (smallK : K ≤ Real.exp ((dim:ℝ)^10)) :
    let N := Explicit.scale J₀
    let r := Explicit.Oscillation.reach
    let δ := Explicit.delta
    let k : ℕ := 4
    let η := tinyPower
    ∀ (I : Finset α) (w : α → ℝ) (v : α → ℕ → ℕ → ℝ),
    let P := (N:ℝ)^r
    (∀ i ∈ I, 0 ≤ w i) → (∑ i ∈ I, w i) ≤ (N:ℝ)^(2*δ+η) →
    (∀ i ∈ I, ∀ g ∈ Icc 1 ⌊P⌋₊, ∀ t ∈ Icc 1 ⌊P⌋₊,
      Dyadic f P (g*t:ℝ) ((N:ℝ)^(2*δ+η)) ((N:ℝ)^(1+η)) (N^k) (v i g t)) →
    (∑ i ∈ I, w i * ∑ g ∈ Icc 1 ⌊P⌋₊, ∑ t ∈ Icc 1 ⌊P⌋₊, v i g t) ≤ (N:ℝ)^(1-η) := by
  classical
  intro N r δ k η
  have hr : 0 < r := Explicit.Oscillation.reach_pos
  have hu : r < 1 := Explicit.Oscillation.reach_lt
  have he := tiny_pos
  have n : 1 ≤ N := by unfold N; have := (Explicit.onset_room large onsetJ).1; omega
  obtain ⟨e₁,e₂⟩ := saving
  obtain ⟨C,eqC,hc,ub⟩ := Effective.bundle large ll onsetJ f win
  have c : 2*C ≤ (N:ℝ)^η := by rw [eqC]; exact osc_constant large onsetJ win.1 smallK
  have l := osc_reach_log large onsetJ
  intro I w v P nn mass data
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have pos : 0 < (N:ℝ) := by linarith
  have pp := Real.one_le_rpow np hr.le
  have q := save_fourth np hc c e₁ e₂
  have bound (i : α) (hi : i ∈ I) :
      (∑ g ∈ Icc 1 ⌊P⌋₊, ∑ t ∈ Icc 1 ⌊P⌋₊, v i g t) ≤
      (N:ℝ)^(1-2*δ-3*η)*(N:ℝ)^η := by
    apply (ub P _ _ (v i) pp (by positivity) (by positivity) (data i hi)).trans
    apply mul_le_mul _ l (sq_nonneg _) (by positivity)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    rw [← pow_mul]
    exact q
  apply le_trans (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (bound i hi) (nn i hi)))
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ (N:ℝ)^(1-2*δ-3*η)*(N:ℝ)^η)).trans
  rw [← Real.rpow_add pos,← Real.rpow_add pos]
  exact le_of_eq (by ring_nf)
end
end LargeGaps.Effective
