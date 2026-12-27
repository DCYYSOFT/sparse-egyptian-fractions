import Explicit.EffRegionTotal
namespace LargeGaps.Effective
open Finset FourierTransform
open scoped SchwartzMap
noncomputable section
open Explicit.Oscillation
theorem lcm_total {α : Type*} {dim J₀ : ℕ} (large : 10000 ≤ dim) (ll : 1940400 ≤ Real.log dim)
    (onsetJ : Explicit.onset dim ≤ J₀) (f : 𝓢(ℝ, ℂ)) {K : ℝ} (win : WindowBound f K)
    (smallK : K ≤ Real.exp ((dim:ℝ)^10)) :
    let N := Explicit.scale J₀
    let r := Explicit.Oscillation.reach
    let δ := Explicit.delta
    let η := tinyPower
    ∀ (I : Finset α) (w : α → ℝ) (z : α → ℂ),
    (∀ i ∈ I, 0 ≤ w i) → (∑ i ∈ I, w i) ≤ (N:ℝ)^(2*δ+η) →
    (∀ i ∈ I, LcmInput f N ((N:ℝ)^r) ((N:ℝ)^(2*δ+η)) ((N:ℝ)^(1+η)) (N^4) (z i)) →
    (∑ i ∈ I, w i * ‖z i‖) ≤ (N:ℝ)^(1-η/2) := by
  classical
  intro N r δ η
  have hr : 0 < r := Explicit.Oscillation.reach_pos
  have hu : r < 1 := Explicit.Oscillation.reach_lt
  have he := tiny_pos
  have n : 1 ≤ N := by unfold N; have := (Explicit.onset_room large onsetJ).1; omega
  have ub := Effective.region_total (α := α) large ll onsetJ f win smallK
  intro I w z nn mass data
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have p : 0 < (N:ℝ) := by linarith
  let P := (N:ℝ)^r
  let S := Icc 1 ⌊P⌋₊
  have bound : ⌊P⌋₊ ≤ N^4 := by
    have u := Real.rpow_le_rpow_of_exponent_le np (show r ≤ (4:ℝ) by linarith)
    norm_num at u
    have pp : 0 < P := by unfold P; positivity
    exact_mod_cast (Nat.floor_le pp.le).trans u
  have ex (i : α) : ∃ v : ℕ → ℕ → ℂ, i ∈ I →
      ‖z i‖ ≤ (∑ g ∈ S, ∑ t ∈ S, ‖v g t‖) ∧
      ∀ g ∈ S, ∀ t ∈ S, Region f P (g*t:ℝ) ((N:ℝ)^(2*δ+η)) ((N:ℝ)^(1+η)) (N^4) (v g t) := by
    by_cases hi : i ∈ I
    · obtain ⟨v,hv⟩ := lcm_region p (by positivity) bound (by positivity) (data i hi)
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun e => (hi e).elim⟩
  choose v hv using ex
  exact (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hv i hi).1 (nn i hi))).trans
    (ub I w v nn mass (fun i hi => (hv i hi).2))
end
end LargeGaps.Effective
