import Explicit.OscRelative
namespace Explicit.Design
open Geometry Real Distribution
open Explicit.Oscillation
noncomputable section
variable {H M k p q : ℕ} (D : Design k H p) (a : Label k)

theorem osc_shift (m : onset H ≤ M) :
    |(-2*π)*((D.S.value D.r a:ℝ)/(D.S.slope a*(scale M:ℝ)))| ≤ 1 := by
  have r : D.S.value D.r a ≤ D.S.slope a := by
    apply Nat.le_of_mul_le_mul_right _ (D.S.local_pos a)
    rw [D.S.slope_spec,mul_comm,D.S.value_spec D.comp]
    exact (Nat.mul_lt_mul_of_pos_left D.range_r (D.S.bounds a).1)
  have s : (0:ℝ) < D.S.slope a := by exact_mod_cast D.S.slope_pos a
  have n := scale_pos D.large m
  have v : (8:ℝ) ≤ scale M := by exact_mod_cast (show 8 ≤ scale M by
    have := (onset_room D.large m).1;omega)
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (by positivity : 0 ≤ (D.S.value D.r a:ℝ)/(D.S.slope a*(scale M:ℝ))),
    ← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_comm (D.S.slope a:ℝ)]
  exact mul_le_mul (by linarith [pi_lt_four]) (Nat.cast_le.mpr r) (by positivity) n.le

theorem osc_caps (m : onset H ≤ M) (b : (q:ℝ) ≤ exp (log (scale M)/10^70))
    {z : ℕ} (c : (z:ℝ) ≤ (scale M:ℝ)^(2*delta)) :
    let N := scale M
    let R := D.modulus*(z*q)
    let A := D.S.slope a
    2*((A*R:ℕ):ℝ) ≤ (N:ℝ)^(2*delta+2*(tinyPower/2)) ∧
    2*((A*R:ℕ):ℝ)*N ≤ (N:ℝ)^(1+2*(tinyPower/2))*R := by
  intro N R A
  have n : 0 < (N:ℝ) := scale_pos D.large m
  let X := exp (log N/10^70)
  have e : 2*X*X ≤ (N:ℝ)^(2*(tinyPower/2)) := by
    unfold X
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_exp,log_rpow n,tinyPower]
    unfold N
    linarith only [log_two_lt_d9,level_room D.large m,Z_lower D.large m]
  have d : (D.baseMod a:ℝ) ≤ X := D.base_small m a
  have g : (A:ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt D.range_c))).trans d
  constructor
  · rw [rpow_add n]
    calc
      _ = (z:ℝ)*(2*D.baseMod a*q) := by unfold A R baseMod; push_cast; ring
      _ ≤ _ := mul_le_mul c ((mul_le_mul (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2))
        b (by positivity) (by unfold X;positivity)).trans e) (by positivity) (by positivity)
  · have o : 1 ≤ X := one_le_exp (div_nonneg (log_natCast_nonneg N) (by norm_num))
    have t := (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)).trans
      ((le_mul_of_one_le_right (by linarith : 0 ≤ 2*X) o).trans e)
    rw [rpow_add n,rpow_one,Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (R:ℝ)*N)]
end
end Explicit.Design
