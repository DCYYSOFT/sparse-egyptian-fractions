import Explicit.EffBundleTotal
namespace LargeGaps.Effective
open Finset FourierTransform
open scoped SchwartzMap
noncomputable section
open Explicit.Oscillation
theorem region_total {α : Type*} {dim J₀ : ℕ} (large : 10000 ≤ dim) (ll : 1940400 ≤ Real.log dim)
    (onsetJ : Explicit.onset dim ≤ J₀) (f : 𝓢(ℝ, ℂ)) {K : ℝ} (win : WindowBound f K)
    (smallK : K ≤ Real.exp ((dim:ℝ)^10)) :
    let N := Explicit.scale J₀
    let r := Explicit.Oscillation.reach
    let δ := Explicit.delta
    let k : ℕ := 4
    let η := tinyPower
    ∀ (I : Finset α) (w : α → ℝ) (z : α → ℕ → ℕ → ℂ),
    let P := (N:ℝ)^r
    (∀ i ∈ I, 0 ≤ w i) → (∑ i ∈ I, w i) ≤ (N:ℝ)^(2*δ+η) →
    (∀ i ∈ I, ∀ g ∈ Icc 1 ⌊P⌋₊, ∀ t ∈ Icc 1 ⌊P⌋₊,
      Region f P (g*t:ℝ) ((N:ℝ)^(2*δ+η)) ((N:ℝ)^(1+η)) (N^k) (z i g t)) →
    (∑ i ∈ I, w i * ∑ g ∈ Icc 1 ⌊P⌋₊, ∑ t ∈ Icc 1 ⌊P⌋₊, ‖z i g t‖) ≤ (N:ℝ)^(1-η/2) := by
  classical
  intro N r δ k η
  have hr : 0 < r := Explicit.Oscillation.reach_pos
  have hu : r < 1 := Explicit.Oscillation.reach_lt
  have he := tiny_pos
  have n : 1 ≤ N := by unfold N; have := (Explicit.onset_room large onsetJ).1; omega
  have ub := Effective.bundle_total (α := α) large ll onsetJ f win smallK
  have cl := osc_levels large onsetJ
  intro I w z P nn mass h
  let S := Icc 1 ⌊P⌋₊
  let J := levels (N^k)
  have ex (i : α) (g t : ℕ) : ∃ v : Quad → ℝ, i ∈ I → g ∈ S → t ∈ S →
      (∀ j, Dyadic f P (g*t:ℝ) ((N:ℝ)^(2*δ+η)) ((N:ℝ)^(1+η)) (N^k) (v j)) ∧
      ‖z i g t‖ ≤ ∑ j ∈ J, v j := by
    by_cases ok : i ∈ I ∧ g ∈ S ∧ t ∈ S
    · obtain ⟨v,hv⟩ := region_bound (h i ok.1 g ok.2.1 t ok.2.2)
      exact ⟨v,fun _ _ _ => hv⟩
    · exact ⟨0,fun hi hg ht => (ok ⟨hi,hg,ht⟩).elim⟩
  choose v hv using ex
  have point (i) (hi : i ∈ I) :
      w i * (∑ g ∈ S, ∑ t ∈ S, ‖z i g t‖) ≤ ∑ j ∈ J, w i * ∑ g ∈ S, ∑ t ∈ S, v i g t j := by
    rw [← mul_sum,sum_comm (s := J)]
    apply mul_le_mul_of_nonneg_left _ (nn i hi)
    apply sum_le_sum
    intro g hg
    rw [sum_comm (s := J)]
    exact sum_le_sum (fun t ht => (hv i g t hi hg ht).2)
  apply (sum_le_sum point).trans
  rw [sum_comm]
  apply (sum_le_sum (s := J) (fun j _ => ub I w (fun i g t => v i g t j) nn mass
    (fun i hi g hg t ht => (hv i g t hi hg ht).1 j))).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right cl (by positivity : 0 ≤ (N:ℝ)^(1-η))).trans
  rw [← Real.rpow_add (by positivity : 0 < (N:ℝ))]
  exact le_of_eq (by unfold η; ring_nf)
end
end LargeGaps.Effective
