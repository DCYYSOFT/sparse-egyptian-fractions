import Explicit.ControlCommon
namespace Explicit.Design
open Geometry Finset Real Mark Distribution
noncomputable section
variable {k H p M n : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M)
include D l m in
theorem control_margin : 10^152*(H:ℝ)^6 ≤ log (scale M) := by
  have r : (10:ℝ)^38 ≤ H := by
    have g : (0:ℝ) < H := by exact_mod_cast D.dim_pos
    rw [← log_le_log_iff (by positivity) g,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  calc
    _ = ((10:ℝ)^38)^4*(H:ℝ)^6 := by ring
    _ ≤ (H:ℝ)^4*(H:ℝ)^6 := by gcongr
    _ ≤ _ := by linarith [log_room D.large m,pow_nonneg (Nat.cast_nonneg (α := ℝ) H) 10]

include l m in
theorem theta_close (a : Label k) (t : n ∈ D.grid (scale M)) :
    |indicator D a n - thetaWeight (D.F n a)/log (scale M)| ≤ 1/10^152 := by
  by_cases q : (D.F n a).Prime
  · have u := (mem_filter.mp t).1
    have y := scale_pos D.large m
    have lo := log_lt_log (mul_pos y (exp_pos _)) (D.image_lower u a)
    have hi := log_lt_log (by exact_mod_cast q.pos) (D.image_upper m u a)
    rw [log_mul y.ne' (exp_pos _).ne',log_exp] at lo hi
    have v := D.log_pos_scale m
    simp only [thetaWeight,indicator,ite_eq_left q]
    rw [← div_self v.ne',← sub_div,abs_div,abs_of_pos v,div_le_div_iff₀ v (by norm_num),
      div_self v.ne',one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith :
      -((H:ℝ)^6) ≤ log (scale M)-log (D.F n a) ∧ log (scale M)-log (D.F n a) ≤ (H:ℝ)^6))
       (by positivity)).trans (D.control_margin l m)
  simp [indicator,thetaWeight,q]
end
end Explicit.Design
