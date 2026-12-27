import Explicit.Ordered
namespace Explicit.Products
open Real Distribution
noncomputable section
variable {H M d : ℕ}

def valid (N : ℕ) (w : Window) : Prop :=
  0 < w.left ∧ log N / 10^70 ≤ log w.left ∧ log w.right ≤ 2*log N

theorem room (h : 10000 ≤ H) (m : onset H ≤ M) :
    10^150 ≤ Z (scale M)/10000 := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have w := (pow_le_pow_left₀ (by norm_num) r 40).trans
    ((pow_le_pow_right₀ (by linarith) (by decide : 40 ≤ 100)).trans (Z_room h m).1)
  linarith only [w]

theorem factorial_cost (h : 10000 ≤ H) (m : onset H ≤ M) (v : d ≤ 2*10^70) :
    (d.factorial:ℝ) ≤ exp (Z (scale M)/10000) := by
  have g : (d:ℝ) ≤ 2*10^70 := by exact_mod_cast v
  refine (Nat.cast_le.mpr (Nat.factorial_le_pow d)).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (le_add_of_nonneg_right zero_le_one) (add_one_le_exp (d:ℝ))) d).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  exact (mul_self_le_mul_self (Nat.cast_nonneg _) g).trans
    ((by norm_num : (2:ℝ)*10^70*(2*10^70) ≤ 10^150).trans (room h m))

theorem cutoff_floor (h : 10000 ≤ H) (m : onset H ≤ M) :
    10*Z (scale M) ≤ log (scale M)/10^70 := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  have w' := (pow_le_pow_left₀ (by norm_num) r 20).trans
    (pow_le_pow_right₀ (by linarith) (by decide : 20 ≤ 100))
  have z : 0 ≤ Z (scale M) := by linarith [Z_lower h m]
  have l := Design.log_ten h m
  have t : Y (scale M) ≤ log (scale M) := rpow_le_self_of_one_le
    (by linarith) (by norm_num : (1:ℝ)/3 ≤ 1)
  have a := (mul_le_mul_of_nonneg_right w' z).trans ((Z_room h m).2.trans t)
  linarith only [a,z]

theorem valid_floor (h : 10000 ≤ H) (m : onset H ≤ M)
    {w : Window} (v : valid (scale M) w) : 10*Z (scale M) ≤ log w.left := by
  exact (cutoff_floor h m).trans v.2.1
end
end Explicit.Products
