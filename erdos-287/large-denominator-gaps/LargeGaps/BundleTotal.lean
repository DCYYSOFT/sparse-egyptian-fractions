import LargeGaps.Bundle
import LargeGaps.Saving
namespace LargeGaps
open Finset Filter
open scoped SchwartzMap Topology

theorem absorb_log {r η : ℝ} (hr : 0 < r) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (1+Real.log ((N:ℝ)^r))^2 ≤ (N:ℝ)^η := by
  have lim := ((isLittleO_log_rpow_rpow_atTop 2 he).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have loglim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [lim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(1+r)^2)),
    loglim.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with N h hlog n
  change Real.log N ^ (2:ℝ) / (N:ℝ)^η < 1/(1+r)^2 at h
  change 1 ≤ Real.log N at hlog
  norm_num at h
  rw [← one_div] at h
  rw [Real.log_rpow (by positivity)]
  calc
    _ ≤ ((1+r)*Real.log N)^2 := by
      have lp : 0 < Real.log N := by linarith
      gcongr
      linarith
    _ ≤ _ := by
      rw [mul_pow,mul_comm]
      exact (by simpa using ((div_lt_div_iff₀ (by positivity : 0 < (N:ℝ)^η) (by positivity : 0 < (1+r)^2)).mp h).le)

theorem bundle_total {α : Type*} (f : 𝓢(ℝ, ℂ)) (k : ℕ) {r δ : ℝ} (hr : 0 < r)
    (a : (1+11*r)/4+2*δ < 1) (b : 7*r/2+5*δ/2 < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∀ (I : Finset α) (w : α → ℝ) (v : α → ℕ → ℕ → ℝ),
    let P := (N:ℝ)^r
    (∀ i ∈ I, 0 ≤ w i) → (∑ i ∈ I, w i) ≤ (N:ℝ)^(2*δ+η) →
    (∀ i ∈ I, ∀ g ∈ Icc 1 ⌊P⌋₊, ∀ t ∈ Icc 1 ⌊P⌋₊,
      Dyadic f P (g*t:ℝ) ((N:ℝ)^(2*δ+η)) ((N:ℝ)^(1+η)) (N^k) (v i g t)) →
    (∑ i ∈ I, w i * ∑ g ∈ Icc 1 ⌊P⌋₊, ∑ t ∈ Icc 1 ⌊P⌋₊, v i g t) ≤ (N:ℝ)^(1-η) := by
  obtain ⟨η,he,e₁,e₂⟩ := save_room a b
  obtain ⟨C,hc,h⟩ := bundle f he k
  have lim := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨η,he,?_⟩
  filter_upwards [h,lim.eventually (eventually_ge_atTop (2*C)),absorb_log hr he,
    eventually_ge_atTop 1] with N ub c l n I w v P nn mass data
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
end LargeGaps
