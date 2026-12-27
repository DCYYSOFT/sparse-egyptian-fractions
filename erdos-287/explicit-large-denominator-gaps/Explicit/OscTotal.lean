import Explicit.OscTail
namespace Explicit.Oscillation
open LargeGaps Finset Real
open scoped SchwartzMap
theorem osc_total {α : Type*} {H M : ℕ} (h : 10000 ≤ H) (l : 1940400 ≤ log H)
    (m : onset H ≤ M) (f : 𝓢(ℝ, ℂ)) (win : Effective.WindowBound f (exp ((H:ℝ)^10))) :
    let N := scale M
    let η := tinyPower/2
    ∀ (I : Finset α) (w : α → ℝ)
      (D : α → Config N ((N:ℝ)^reach) ((N:ℝ)^(2*delta+2*η)) ((N:ℝ)^(1+2*η))),
    (∀ i ∈ I, 0 ≤ w i) → (∑ i ∈ I, w i) ≤ (N:ℝ)^(2*delta+η) →
    (∑ i ∈ I, w i * ‖(D i).actual f - (D i).main f‖) ≤ 3*(N:ℝ)^(1-η) := by
  intro N η I w D nn mass
  let K := exp ((H:ℝ)^10)
  have kp : 1 ≤ K := one_le_exp (by positivity)
  have n : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by unfold N; have := (onset_room h m).1; omega)
  obtain ⟨C,eqC,hc,e⟩ := Effective.total_error (α := α) h l m f win le_rfl
  have u : C ≤ (N:ℝ)^23 := by
    rw [eqC]
    apply (mul_le_mul_of_nonneg_left tail_sum (by positivity : 0 ≤ K+K)).trans
    apply le_trans _ ((osc_constant h m win.1 le_rfl).trans _)
    · have v := le_self_pow₀ (by linarith : 1 ≤ 16*((K+K)+(K+K))) (by decide : 4 ≠ 0)
      change (K+K)*4 ≤ 2*(2*(16*((K+K)+(K+K)))^4)
      linarith
    · exact (rpow_le_rpow_of_exponent_le n (by norm_num [tinyPower] : tinyPower ≤ (23:ℝ))).trans_eq (by norm_num)
  have rough : (∑ i ∈ I, w i) ≤ (N:ℝ)^2 := by
    apply mass.trans
    exact (rpow_le_rpow_of_exponent_le n (by norm_num [delta,η,tinyPower] : 2*delta+η ≤ (2:ℝ))).trans_eq (by norm_num)
  apply (e I w D nn mass rough).trans
  have c := (div_le_one (by positivity : 0 < (N:ℝ)^23)).mpr u
  have v := one_le_rpow n (by norm_num [η,tinyPower] : 0 ≤ 1-η)
  change 2*(N:ℝ)^(1-η)+C/(N:ℝ)^23 ≤ _
  linarith only [c,v]
end Explicit.Oscillation
