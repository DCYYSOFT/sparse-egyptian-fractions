import LargeGaps.PairInput
import LargeGaps.LcmTotal
namespace LargeGaps
open Finset Filter
open scoped SchwartzMap

theorem pair_total {α : Type*} (f : 𝓢(ℝ, ℂ)) {r δ : ℝ} (hr : 0 < r) (hu : r < 1)
    (a : (1+11*r)/4+2*δ < 1) (b : 7*r/2+5*δ/2 < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∀ (I : Finset α) (w : α → ℝ) (z : α → ℂ),
    (∀ i ∈ I, 0 ≤ w i) → (∑ i ∈ I, w i) ≤ (N:ℝ)^(2*δ+η) →
    (∀ i ∈ I, PairInput f N ((N:ℝ)^r) ((N:ℝ)^(2*δ+2*η)) ((N:ℝ)^(1+2*η)) (N^4) (z i)) →
    (∑ i ∈ I, w i * ‖z i‖) ≤ (N:ℝ)^(1-η) := by
  obtain ⟨e,ep,h⟩ := lcm_total (α := α) f hr hu a b
  refine ⟨e/2,by positivity,?_⟩
  filter_upwards [h,cap (by positivity : 0 < e/4) 4,eventually_ge_atTop 1]
    with N ub tau n I w z nn mass data
  obtain ⟨T,te,bound⟩ := tau
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have pos : 0 < (N:ℝ) := by linarith
  let K := (N:ℝ)^(e/2)
  have kp : 0 < K := by unfold K; positivity
  have dv (m : ℕ) (hm : m ≤ N^4) : (m.divisors.card:ℝ)^2 ≤ K := by
    apply (pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr (bound m hm)).trans te) 2).trans
    unfold K
    rw [sq,← Real.rpow_add pos,show e/4+e/4=e/2 by ring]
  have rangeP : ⌊(N:ℝ)^r⌋₊^2 ≤ N^4 := by
    have u := Real.rpow_le_rpow_of_exponent_le np (show r ≤ (2:ℝ) by linarith)
    norm_num at u
    have v : ⌊(N:ℝ)^r⌋₊ ≤ N^2 := by exact_mod_cast (Nat.floor_le (by positivity)).trans u
    simpa only [← pow_mul] using Nat.pow_le_pow_left v 2
  have small : ∑ i ∈ I, w i*K ≤ (N:ℝ)^(2*δ+e) := by
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right mass kp.le).trans
    unfold K
    rw [← Real.rpow_add pos,show 2*δ+e/2+e/2 = 2*δ+e by ring]
  rw [show 2*(e/2) = e by ring] at data
  apply le_trans _ (ub I (fun i => w i*K) (fun i => z i/K)
    (fun i hi => mul_nonneg (nn i hi) kp.le) small
    (fun i hi => normalize_pair (by positivity) rangeP kp dv (data i hi)))
  apply sum_le_sum
  intro i _
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg kp.le,mul_assoc,mul_div_cancel₀ _ kp.ne']
end LargeGaps
