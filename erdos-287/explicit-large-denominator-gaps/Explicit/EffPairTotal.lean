import Explicit.EffLcmTotal
namespace LargeGaps.Effective
open Finset FourierTransform
open scoped SchwartzMap
noncomputable section
open Explicit.Oscillation
theorem pair_total {α : Type*} {dim J₀ : ℕ} (large : 10000 ≤ dim) (ll : 1940400 ≤ Real.log dim)
    (onsetJ : Explicit.onset dim ≤ J₀) (f : 𝓢(ℝ, ℂ)) {K : ℝ} (win : WindowBound f K)
    (smallK : K ≤ Real.exp ((dim:ℝ)^10)) :
    let N := Explicit.scale J₀
    let r := Explicit.Oscillation.reach
    let δ := Explicit.delta
    let e := tinyPower
    ∀ (I : Finset α) (w : α → ℝ) (z : α → ℂ),
    (∀ i ∈ I, 0 ≤ w i) → (∑ i ∈ I, w i) ≤ (N:ℝ)^(2*δ+(e/2)) →
    (∀ i ∈ I, PairInput f N ((N:ℝ)^r) ((N:ℝ)^(2*δ+2*(e/2))) ((N:ℝ)^(1+2*(e/2))) (N^4) (z i)) →
    (∑ i ∈ I, w i * ‖z i‖) ≤ (N:ℝ)^(1-(e/2)) := by
  classical
  intro N r δ e
  have hr : 0 < r := Explicit.Oscillation.reach_pos
  have hu : r < 1 := Explicit.Oscillation.reach_lt
  have he := tiny_pos
  have n : 1 ≤ N := by unfold N; have := (Explicit.onset_room large onsetJ).1; omega
  have ub := Effective.lcm_total (α := α) large ll onsetJ f win smallK
  intro I w z nn mass data
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have pos : 0 < (N:ℝ) := by linarith
  let K := (N:ℝ)^(e/2)
  have kp : 0 < K := by unfold K; positivity
  have dv (m : ℕ) (hm : m ≤ N^4) : (m.divisors.card:ℝ)^2 ≤ K := by
    apply (pow_le_pow_left₀ (by positivity) ((Explicit.divisor_cap large ll onsetJ
      (hm.trans (Nat.pow_le_pow_right n (by decide : 4 ≤ 20)))).trans
      (Real.rpow_le_rpow_of_exponent_le np (show (1:ℝ)/10^16 ≤ e/4 by norm_num [e,tinyPower]))) 2).trans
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
end
end LargeGaps.Effective
