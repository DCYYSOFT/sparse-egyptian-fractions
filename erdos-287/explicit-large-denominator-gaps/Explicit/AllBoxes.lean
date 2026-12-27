import Explicit.BoxTransfer
namespace Explicit.Products
open Real Finset Distribution
noncomputable section
variable {H M : ℕ}

theorem mesh_room (h : 10000 ≤ H) (l : 1940400 ≤ log H) (m : onset H ≤ M) :
    exp (10^300)*(exp (10^74)*(3/√(log (scale M)))) ≤ 1/10^50 := by
  have y : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have v : (10:ℝ)^200 ≤ H := by
    rw [← log_le_log_iff (by positivity) y,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have t : (10:ℝ)^200*10^200 ≤ log (log (scale M)) := by
    have j := log_le_log (by positivity) (onset_power h m)
    rw [log_pow,Nat.cast_mul,Nat.cast_pow] at j
    norm_num at j
    linarith only [j,mul_self_le_mul_self (by positivity) v,
      mul_le_mul_of_nonneg_right l (sq_nonneg (H:ℝ)),sq_nonneg (H:ℝ)]
  have u : 0 < log (scale M) := by linarith [Design.log_ten h m]
  have b : exp ((10:ℝ)^300+10^74+10^51) ≤ √(log (scale M)) := by
    rw [← log_le_log_iff (exp_pos _) (sqrt_pos.mpr u),log_exp,log_sqrt u.le,
      show 300 = 150+150 from rfl,pow_add]
    linarith only [t]
  have r : 3*10^50 ≤ exp ((10:ℝ)^51) := by linarith [add_one_le_exp ((10:ℝ)^51)]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (sqrt_pos.mpr u) (by norm_num),one_mul]
  rw [exp_add,exp_add] at b
  refine le_trans ?_ b
  rw [mul_assoc (exp _) (exp _) (exp _)]
  linarith only [mul_le_mul_of_nonneg_left r (by positivity : 0 ≤
    exp ((10:ℝ)^300)*exp (10^74))]

theorem sum_scale_error {ι : Type*} (S : Finset ι) (f g : ι → ℝ) (C : ℝ)
    {B : ι → ℝ} (e : ∀ i ∈ S, |f i-C*g i| ≤ B i) :
    |(∑ i ∈ S, f i) - C*(∑ i ∈ S, g i)| ≤ ∑ i ∈ S, B i := by
  rw [mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum e)
end
end Explicit.Products
