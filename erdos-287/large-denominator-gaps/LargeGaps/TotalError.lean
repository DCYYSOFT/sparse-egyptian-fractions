import LargeGaps.ConfigError
import LargeGaps.PairTotal
namespace LargeGaps
open Finset Filter
open scoped SchwartzMap

theorem total_error {α : Type*} (f : 𝓢(ℝ, ℂ)) {r δ : ℝ} (hr : 0 < r) (hu : r < 1)
    (a : (1+11*r)/4+2*δ < 1) (b : 7*r/2+5*δ/2 < 1) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (I : Finset α) (w : α → ℝ)
      (D : α → Config N ((N:ℝ)^r) ((N:ℝ)^(2*δ+2*η)) ((N:ℝ)^(1+2*η))),
    (∀ i ∈ I, 0 ≤ w i) → (∑ i ∈ I, w i) ≤ (N:ℝ)^(2*δ+η) →
    (∑ i ∈ I, w i) ≤ (N:ℝ)^2 →
    (∑ i ∈ I, w i * ‖(D i).actual f - (D i).main f‖) ≤ 2*(N:ℝ)^(1-η)+C/(N:ℝ)^23 := by
  obtain ⟨η,he,h⟩ := pair_total (α := α) f hr hu a b
  obtain ⟨C,hc,e⟩ := config_error f
  refine ⟨η,C,he,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N ub np I w D nn mass rough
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
end LargeGaps
