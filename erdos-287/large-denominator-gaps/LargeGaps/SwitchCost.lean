import LargeGaps.Switch
import LargeGaps.Cost
namespace LargeGaps
open scoped SchwartzMap
noncomputable section
variable {X s : ℕ}

theorem switch_far (p : 0 < X) (r : (s:ℝ)^4 ≤ logSize X) :
    ((s:ℝ)^16)^3*(X/switchAt X:ℕ)*logSize X*Real.log X^2 ≤ (X:ℝ) := by
  have l := logSize_one X
  have u : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast p)
  have a : ((s:ℝ)^16)^3 * logSize X * Real.log X^2 ≤ switchAt X := by
    calc
      _ ≤ (logSize X)^12 * logSize X * logSize X^2 := by
        have e : ((s:ℝ)^16)^3 ≤ logSize X^12 := by
          simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) r 12
        have v : Real.log X ≤ logSize X := le_add_of_nonneg_left zero_le_one
        gcongr
      _ = logSize X^15 := by ring
      _ ≤ _ := (pow_le_pow_right₀ l (by decide : 15 ≤ 80)).trans (switch_low X)
  have b : ((X/switchAt X:ℕ):ℝ)*switchAt X ≤ X := by exact_mod_cast Nat.div_mul_le_self X (switchAt X)
  apply le_trans _ b
  convert mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ (X/switchAt X:ℕ)) using 1
  ring

theorem short_cost (ψ : 𝓢(ℝ,ℂ)) {D : ℕ} {B : ℝ} (bp : 0 ≤ B)
    (p : 0 < D) (e : (s:ℝ)^16 * logSize D^3 ≤ logSize X*s^15) :
    blockCost ψ X D ((s^16:ℕ)*Real.log D^2) B ≤
      waveCost ψ*B*(X*logSize X*s^15) := by
  have l := Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast p)
  have w := waveCost_nn ψ
  have y := logSize_one D
  have v : Real.log D ≤ logSize D := le_add_of_nonneg_left zero_le_one
  apply (block_cost ψ X D (by positivity) bp).trans
  push_cast
  calc
    _ ≤ waveCost ψ*X*(logSize D*((s:ℝ)^16*logSize D^2)*B) := by gcongr
    _ = waveCost ψ*B*X*((s:ℝ)^16*logSize D^3) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ waveCost ψ*B*X) using 1
      ring
end
end LargeGaps
