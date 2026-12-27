import Explicit.EffPairTotal
namespace LargeGaps.Effective
open Finset FourierTransform
open scoped SchwartzMap
noncomputable section
open Explicit.Oscillation
theorem total_error {α : Type*} {dim J₀ : ℕ} (large : 10000 ≤ dim) (ll : 1940400 ≤ Real.log dim)
    (onsetJ : Explicit.onset dim ≤ J₀) (f : 𝓢(ℝ, ℂ)) {K : ℝ} (win : WindowBound f K)
    (smallK : K ≤ Real.exp ((dim:ℝ)^10)) :
    let N := Explicit.scale J₀
    let r := Explicit.Oscillation.reach
    let δ := Explicit.delta
    let η := tinyPower/2
    ∃ C : ℝ, C = (K+K)*(∑' l : ℤ, 1/(l:ℝ)^2) ∧ 0 ≤ C ∧ ∀ (I : Finset α) (w : α → ℝ)
      (D : α → Config N ((N:ℝ)^r) ((N:ℝ)^(2*δ+2*η)) ((N:ℝ)^(1+2*η))),
    (∀ i ∈ I, 0 ≤ w i) → (∑ i ∈ I, w i) ≤ (N:ℝ)^(2*δ+η) →
    (∑ i ∈ I, w i) ≤ (N:ℝ)^2 →
    (∑ i ∈ I, w i * ‖(D i).actual f - (D i).main f‖) ≤ 2*(N:ℝ)^(1-η)+C/(N:ℝ)^23 := by
  classical
  intro N r δ η
  have hr : 0 < r := Explicit.Oscillation.reach_pos
  have hu : r < 1 := Explicit.Oscillation.reach_lt
  have he := tiny_pos
  have n : 1 ≤ N := by unfold N; have := (Explicit.onset_room large onsetJ).1; omega
  have ub := Effective.pair_total (α := α) large ll onsetJ f win smallK
  obtain ⟨C,eqC,hc,e⟩ := Effective.config_error f win
  refine ⟨C,eqC,hc,?_⟩
  have np := n
  intro I w D nn mass rough
  have n : 1 ≤ (N:ℝ) := by exact_mod_cast np
  have p : 0 < (N:ℝ) := by linarith
  have y (σ : ℤ) (hs : σ = 1 ∨ σ = -1) :
      ∑ i ∈ I, w i * ‖(D i).osc f σ‖ ≤ (N:ℝ)^(1-η) :=
    ub I w _ nn mass (fun i _ => (D i).input f hs)
  apply (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (e np (D i)) (nn i hi))).trans
  simp only [mul_add,sum_add_distrib]
  rw [two_mul ((N:ℝ)^(1-η)),← sum_mul]
  apply add_le_add (add_le_add (y 1 (Or.inl rfl)) (y (-1) (Or.inr rfl)))
  have floor : (⌊(N:ℝ)^r⌋₊:ℝ) ≤ N := by
    apply (Nat.floor_le (by positivity)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le n hu.le
  calc
    _ ≤ (N:ℝ)^2*((N:ℝ)^4*(C/(N:ℝ)^29)) := by gcongr
    _ = _ := by field_simp
end
end LargeGaps.Effective
