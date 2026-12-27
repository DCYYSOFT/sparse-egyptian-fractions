import Explicit.SectionFloor
namespace Explicit
open Real
noncomputable section
variable {H M : ℕ}
theorem slice_room (h : 10000 ≤ H) (m : onset H ≤ M) :
    (H:ℝ)^(4000004*H+2) ≤ (log (scale M))^(1/4:ℝ) := by
  have a : (10000:ℝ) ≤ H := by exact_mod_cast h
  let d := (4000004*H+2)*4
  have g : (H:ℝ)^(d+1) ≤ height H := by
    apply pow_le_pow_right₀ (by linarith)
    unfold d
    nlinarith
  have e := log_le_log (exp_pos _) (onset_lower m).le
  rw [log_exp] at e
  have b : (H:ℝ)^d ≤ log (scale M) := by
    rw [pow_succ] at g
    have c : 1 ≤ (H:ℝ)^d := one_le_pow₀ (by linarith)
    nlinarith
  have y := rpow_le_rpow (by positivity) b (show (0:ℝ) ≤ 1/4 by norm_num)
  unfold d at y
  rw [pow_mul,← rpow_natCast_mul (by positivity : 0 ≤ (H:ℝ)^(4000004*H+2))] at y
  norm_num at y
  exact y

theorem slice_budget (h : 10000 ≤ H) (m : onset H ≤ M) {B : ℝ} (v : 4*B ≤ (H:ℝ)^H) :
    B*(2*(log (scale M))^(-(3/8):ℝ)*momentCap H^2) ≤ (1/(H:ℝ)^3)^H/2 * (1/H)^2 := by
  have b : (10000:ℝ) ≤ H := by exact_mod_cast h
  have u : (0:ℝ) < H := by linarith
  have a := Design.log_ten h m
  have e := rpow_le_rpow_of_exponent_le (show 1 ≤ log (scale M) by linarith)
    (show (1/4:ℝ) ≤ 3/8 by norm_num)
  rw [rpow_neg (by linarith : 0 ≤ log (scale M)),momentCap,one_div,inv_pow]
  have l : 0 < log (scale M) := by linarith
  field_simp
  have g := mul_le_mul_of_nonneg_right v (show 0 ≤ (H:ℝ)^(4000003*H+2) by positivity)
  rw [← pow_add,show H+(4000003*H+2) = 4000004*H+2 by omega] at g
  have r := g.trans ((slice_room h m).trans e)
  simp only [← pow_mul] at *
  convert r using 1
  ring_nf

theorem slice_loss (h : 10000 ≤ H) (m : onset H ≤ M) :
    10^20*(2*(log (scale M))^(-(3/8):ℝ)*momentCap H^2) ≤ (1/(H:ℝ)^3)^H/2 * (1/H)^2 := by
  have b : (10000:ℝ) ≤ H := by exact_mod_cast h
  have v : (4:ℝ)*10^20 ≤ (H:ℝ)^H := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ H) (by omega : 6 ≤ H))
    linarith [pow_le_pow_left₀ (by norm_num) b 6]
  exact slice_budget h m v

theorem pair_budget (h : 10000 ≤ H) (m : onset H ≤ M) :
    10^200*(2*(log (scale M))^(-(3/8):ℝ)*momentCap H^2) ≤ (1/(H:ℝ)^3)^H/2 * (1/H)^2 := by
  have b : (10000:ℝ) ≤ H := by exact_mod_cast h
  apply slice_budget h m
  apply le_trans _ (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ H) (by omega : 51 ≤ H))
  linarith [pow_le_pow_left₀ (by norm_num) b 51]
end
end Explicit
