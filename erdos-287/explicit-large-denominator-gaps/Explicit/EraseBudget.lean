import Explicit.SliceRoom
namespace Explicit
open Real
noncomputable section
variable {H M : ℕ}
theorem quarter_budget (h : 10000 ≤ H) (m : onset H ≤ M) {B : ℝ} (v : 4*B ≤ (H:ℝ)^H) :
    B*(2*(log (scale M))^(-(1/4):ℝ)*momentCap H^2) ≤ (1/(H:ℝ)^3)^H/2 * (1/H)^2 := by
  have b : (10000:ℝ) ≤ H := by exact_mod_cast h
  have u : (0:ℝ) < H := by linarith
  have a := Design.log_ten h m
  have e := rpow_le_rpow_of_exponent_le (show 1 ≤ log (scale M) by linarith)
    (show (1/4:ℝ) ≤ 1/4 by norm_num)
  rw [rpow_neg (by linarith : 0 ≤ log (scale M)),momentCap,one_div ((H:ℝ)^3),inv_pow]
  have l : 0 < log (scale M) := by linarith
  field_simp
  have g := mul_le_mul_of_nonneg_right v (show 0 ≤ (H:ℝ)^(4000003*H+2) by positivity)
  rw [← pow_add,show H+(4000003*H+2) = 4000004*H+2 by omega] at g
  have r := g.trans ((slice_room h m).trans e)
  simp only [← pow_mul] at *
  convert r using 1
  ring_nf


theorem erase_budget (h : 10000 ≤ H) (m : onset H ≤ M) :
    let L := log (scale M)
    10^100*L^(1/8:ℝ)*((16+48*H)*L^(-(3/8):ℝ)*momentCap H^2) ≤
      (1/(H:ℝ)^3)^H/2 * (1/H)^2 := by
  intro L
  have a : (10000:ℝ) ≤ H := by exact_mod_cast h
  have p : 0 < L := by have := Design.log_ten h m; unfold L; linarith
  have v : 4*(10^100*(8+24*(H:ℝ))) ≤ (H:ℝ)^H := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ H) (by omega : 28 ≤ H))
    rw [pow_succ]
    linarith only [a,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a 27)
      (Nat.cast_nonneg H)]
  refine le_trans (le_of_eq ?_) (quarter_budget h m v)
  have e : L^(-(1/4):ℝ) = L^(1/8:ℝ)*L^(-(3/8):ℝ) := by
    rw [← rpow_add p]; norm_num
  change _ = 10^100*(8+24*(H:ℝ))*(2*L^(-(1/4):ℝ)*momentCap H^2)
  rw [e]
  ring
end
end Explicit
