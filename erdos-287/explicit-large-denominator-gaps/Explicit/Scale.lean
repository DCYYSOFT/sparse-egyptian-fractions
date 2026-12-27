import Explicit.Statement
namespace Explicit
open Real
noncomputable section
variable {h k M : ℕ}

theorem dim_large : 26 ≤ dimension := by
  have p : 0 < labels := Nat.pow_pos (by decide : 0 < (2:ℕ))
  exact Nat.le_mul_of_pos_right _ p

theorem multiplier_pos (hh : 26 ≤ h) (k : ℕ) : 0 < multiplier h k := by
  have : 0 < h := by omega
  unfold multiplier
  positivity

theorem multiplier_bound (hh : 26 ≤ h) (hk : h = 26*k) :
    multiplier h k ≤ h ^ (17*h^2) := by
  have hp : 0 < h := by omega
  have a : 2 * h^(54*h) ≤ h^(55*h) := by
    calc
      _ ≤ h * h^(54*h) := Nat.mul_le_mul_right _ (by omega)
      _ = h^(54*h+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right hp (by omega)
  apply le_trans (Nat.pow_le_pow_left a (8*k))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right hp
  rw [hk]
  nlinarith

theorem height_bound (hh : 26 ≤ h) (hk : h = 26*k) :
    12 * (multiplier h k : ℝ)^2 + 6002 ≤ height h := by
  have p : 0 < h := by omega
  have m := multiplier_pos hh k
  have q : 12 * multiplier h k ^ 2 + 6002 ≤ h^(10000*h^2) := by
    calc
      _ ≤ 6014 * multiplier h k ^ 2 := by nlinarith
      _ ≤ h^3 * (h^(17*h^2))^2 := Nat.mul_le_mul
        (le_trans (by decide : 6014 ≤ 26^3) (Nat.pow_le_pow_left hh _))
        (Nat.pow_le_pow_left (multiplier_bound hh hk) _)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right p (by nlinarith)
  unfold height
  exact_mod_cast q

theorem log_scale (hh : 26 ≤ h) (hk : h = 26*k) (m : onset h ≤ M) :
    6000 ≤ M ∧ 12*(multiplier h k:ℝ)^2 < log (scale M) := by
  have a : exp (height h) ≤ M := (Nat.le_ceil _).trans (Nat.cast_le.mpr m)
  have t := height_bound hh hk
  have b : 6000 ≤ (M:ℝ) := by linarith [add_one_le_exp (height h),sq_nonneg (multiplier h k:ℝ)]
  have c : 0.368 * M ≤ (scale M:ℝ) := Nat.le_ceil _
  have d : exp (height h - 2) < (scale M:ℝ) := by
    rw [exp_sub,div_lt_iff₀ (exp_pos _)]
    nlinarith [add_one_le_exp 2]
  exact ⟨by exact_mod_cast b,lt_of_le_of_lt (by linarith : 12*(multiplier h k:ℝ)^2 ≤ height h - 2)
    ((lt_log_iff_exp_lt (by linarith)).mpr d)⟩
end
end Explicit
