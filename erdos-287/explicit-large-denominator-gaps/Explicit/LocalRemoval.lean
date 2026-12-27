import Explicit.MovedEnergy
namespace Explicit
open LargeGaps Finset Real
noncomputable section
variable {ι : Type*} [Fintype ι] {H : ℕ}

theorem raw_distance (d : Fintype.card ι ≤ H) (q : Above (H^2))
    {e t : ℝ} (he : |e| ≤ 1) (ht : 0 < t) (x y : ι → ℂ)
    (hx : ∀ i, 1 ≤ (x i).re) (hy : ∀ i, 1 ≤ (y i).re) :
    ‖raw univ e x y t q.val - 1‖ ≤ 6*H/(q.val:ℝ) := by
  rw [raw,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    localU_wave q ht he (hx i) (hy i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have a : (1:ℝ) ≤ q.val := by exact_mod_cast q.property.1.pos
  have b := Real.self_le_rpow_of_one_le a (show 1 ≤ 1+t by linarith)
  rw [← mul_assoc,← mul_div_assoc,mul_one,mul_comm _ (6:ℝ)]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d) (show (0:ℝ) ≤ 6 by norm_num))
    (zero_lt_one.trans_le a) b

theorem remove_local {z : ℂ} {a : ℝ} (u : ‖z-1‖ ≤ 1/2) (v : ‖z-1‖ ≤ a) :
    z ≠ 0 ∧ ‖z⁻¹‖ ≤ 2 ∧ ‖z⁻¹-1‖ ≤ 2*a := by
  have t : 1/2 ≤ ‖z‖ := by
    have b := norm_sub_norm_le (1:ℂ) z
    rw [norm_one,norm_sub_rev] at b
    linarith
  have e : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) t)
  have g : ‖z⁻¹‖ ≤ 2 := by
    rw [norm_inv,inv_eq_one_div,div_le_iff₀ (norm_pos_iff.mpr e)]
    linarith
  refine ⟨e,g,?_⟩
  rw [show z⁻¹-1 = z⁻¹*(1-z) by rw [mul_sub,mul_one,inv_mul_cancel₀ e],norm_mul,norm_sub_rev]
  exact mul_le_mul g v (norm_nonneg _) (by norm_num)
end
end Explicit
