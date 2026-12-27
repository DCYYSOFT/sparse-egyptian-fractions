import Explicit.CombinedCost
namespace Explicit.Smoothing
open LargeGaps Real
open scoped ContDiff
noncomputable section
variable {H n j : ℕ}

theorem compact_unit {f : ℝ → ℝ} (h : ∀ x, 1 < |x| → f x = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro x m
  exact abs_le.mp (le_of_not_gt (fun t => m (h x t)))

def totalLine (n : ℕ) (x : ℝ) := step 0 1 n (-x) * step (0.9999*delta) delta n x

theorem total_support (p : 0 < n) (x : ℝ) (t : 1 < |x|) : totalLine n x = 0 := by
  unfold totalLine
  rcases lt_abs.mp t with h|h
  · rw [step_zero (by linarith [delta_pos] : 0.9999*delta < delta) p
      (by unfold delta;linarith : delta ≤ x),mul_zero]
  · rw [step_zero zero_lt_one p (by linarith : 1 ≤ -x),zero_mul]

theorem total_smooth (n : ℕ) : ContDiff ℝ ∞ (totalLine n) :=
  ((step_diff _ _ _).comp contDiff_id.neg).mul (step_diff _ _ _)

theorem total_bound (h : 10000 ≤ H) (t : j ≤ 1000*H) (x : ℝ) :
    |iteratedDeriv j (totalLine (1000*H)) x| ≤ 6*((H:ℝ)^10)^j := by
  have p : 0 < 1000*H := by omega
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have g : ContDiff ℝ ∞ (fun y => step 0 1 (1000*H) (-y)) :=
    (step_diff _ _ _).comp contDiff_id.neg
  have u (i : ℕ) (a : i ≤ j) :
      |iteratedDeriv i (fun y => step 0 1 (1000*H) (-y)) x| ≤ 1*(4*↑(1000*H:ℕ)/(1-0))^i := by
    rw [iteratedDeriv_comp_neg,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow]
    exact mul_le_mul_of_nonneg_left (step_deriv zero_lt_one p (a.trans t) _) zero_le_one
  have v (i : ℕ) (a : i ≤ j) := step_deriv
    (by linarith [delta_pos] : 0.9999*delta < delta) p (a.trans t) x
  have e := product_deriv g.contDiffAt (step_diff _ _ _).contDiffAt u
    (fun i a => (v i a).trans_eq (one_mul _).symm)
  refine e.trans (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by
    have := sub_pos.mpr (by linarith [delta_pos] : 0.9999*delta < delta); positivity) ?_ j)
    (by unfold delta;norm_num;positivity) (by norm_num))
  apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ (H:ℝ)) (by decide : 5 ≤ 10))
  unfold delta
  norm_num
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) r 4) (Nat.cast_nonneg (α := ℝ) H)]
end
end Explicit.Smoothing
