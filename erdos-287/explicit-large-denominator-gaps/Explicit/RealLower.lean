import Explicit.PartialLimit
namespace Explicit.Distribution
open Finset Real
noncomputable section
variable {q X R : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem smooth_lower (u : χ ≠ 1) (v : χ^2 = 1) (h : 0 < X) (a : 2*R^2 ≤ X) :
    (R:ℝ)/2 ≤ X/2*(χ.LFunction 1).re + (4+log X)*q := by
  have b := ramp_lower v h a
  simp_rw [add_mul,sum_add_distrib] at b
  have t : (∑ d ∈ Ioc 0 X, X/(2*(d:ℝ))*valueRe χ d) = X/2*partialReal χ X 1 := by
    rw [partialReal,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [rpow_one]
    ring
  rw [t] at b
  have c := mul_le_mul_of_nonneg_left (abs_le.mp (one_tail u h)).1
    (show (0:ℝ) ≤ X/2 by positivity)
  rw [mul_neg,show (X:ℝ)/2*(2*q/X) = q by field_simp] at c
  linarith only [b,c,(abs_le.mp (residual_bound u h)).2]

theorem L_one_lower (u : χ ≠ 1) (v : χ^2 = 1) :
    1/(10^6*(q:ℝ)^2) ≤ (χ.LFunction 1).re := by
  have w := NeZero.pos q
  have z : (1:ℝ) ≤ q := by exact_mod_cast w
  let R := 10^5*q^2
  let X := 2*R^2
  have a : 0 < X := by unfold X R;positivity
  have l : log X ≤ 1000*q := by
    unfold X R
    push_cast
    rw [log_mul (by norm_num) (by positivity),log_pow,log_mul (by positivity) (by positivity),
      log_pow,show (100000:ℝ) = 10^5 by norm_num,log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), log_le_sub_one_of_pos (by positivity : (0:ℝ)<q)]
  have c := smooth_lower u v a (le_refl (2*R^2))
  have g := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg q)
  have d : (R:ℝ)/5 ≤ X/2*(χ.LFunction 1).re := by
    unfold R at c ⊢
    push_cast at c ⊢
    nlinarith
  unfold X R at d
  push_cast at d
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (q:ℝ)^2)
  linarith only [d,sq_nonneg (q:ℝ)]
end
end Explicit.Distribution
