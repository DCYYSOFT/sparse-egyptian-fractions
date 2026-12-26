import LargeGaps.LogSize
namespace LargeGaps
open scoped SchwartzMap
noncomputable section
set_option exponentiation.threshold 400

def waveCost (ψ : 𝓢(ℝ,ℂ)) := (1+1/Real.log 2)*waveL1 ψ*2

theorem waveCost_nn (ψ : 𝓢(ℝ,ℂ)) : 0 ≤ waveCost ψ := by
  have l := Real.log_pos (by norm_num : (1:ℝ)<2)
  have w := waveL1_nonneg ψ
  unfold waveCost; positivity

theorem block_cost (ψ : 𝓢(ℝ,ℂ)) (X U : ℕ) {A B : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) :
    blockCost ψ X U A B ≤ waveCost ψ * X * (logSize U * A * B) := by
  have w := waveL1_nonneg ψ
  apply (mul_le_mul_of_nonneg_right (log_levels U)
    (by positivity : 0 ≤ waveL1 ψ*(A*B*(2*X)))).trans
  unfold waveCost
  exact le_of_eq (by ring)

theorem switch_save {s X : ℕ} (p : 0 < s) (r : (s:ℝ)^4 ≤ logSize X)
    (t : logSize (switchAt X)^6 ≤ logSize X) :
    (s:ℝ)^16*logSize (switchAt X)^3 ≤ logSize X*s^15 ∧
    (s:ℝ)^16*logSize ((s^16)^18) ≤ logSize X*s^15 := by
  have sp : (1:ℝ) ≤ s := by exact_mod_cast p
  have tp := logSize_one (switchAt X)
  have a := pow_le_pow_right₀ sp (by decide : 2 ≤ 4)
  have l := logSize_one X
  have z : (s:ℝ)*logSize (switchAt X)^3 ≤ logSize X := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [mul_pow,← pow_mul,sq (logSize X)]
    exact mul_le_mul (a.trans r) t (by positivity) (by linarith)
  have st : (s^16)^18 ≤ switchAt X := by
    have b : (s:ℝ)^(4*80) ≤ switchAt X := by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) r _).trans (switch_low X)
    rw [← pow_mul]
    apply (Nat.pow_le_pow_right p (by decide : 16*18 ≤ 4*80)).trans
    exact_mod_cast b
  constructor
  · rw [pow_succ (s:ℝ) 15,mul_assoc,mul_comm (logSize X)]
    exact mul_le_mul_of_nonneg_left z (by positivity)
  apply le_trans _ (show (s:ℝ)^16 * logSize (switchAt X)^3 ≤ logSize X*s^15 by
    rw [pow_succ (s:ℝ) 15,mul_assoc,mul_comm (logSize X)]
    exact mul_le_mul_of_nonneg_left z (by positivity))
  exact mul_le_mul_of_nonneg_left ((logSize_mono (by positivity) st).trans
    (le_self_pow₀ tp (by decide))) (by positivity)
end
end LargeGaps
