import Explicit.SectionError
namespace Explicit.Products
open Real Distribution
noncomputable section
variable {H M n : ℕ}

theorem rect_budget (h : 10000 ≤ H) (m : onset H ≤ M) (e : n ≤ H) :
    ((10:ℝ)^72)^n*10^212*(H:ℝ)^6 ≤ √(log (scale M)) := by
  have y : (10000:ℝ) ≤ H := by exact_mod_cast h
  have z : (10:ℝ) ≤ H := by linarith
  calc
    _ ≤ ((H:ℝ)^72)^n*(H:ℝ)^212*(H:ℝ)^6 := by gcongr
    _ = (H:ℝ)^(72*n+212+6) := by rw [pow_add,pow_add,pow_mul]
    _ ≤ _ := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]
      exact (pow_le_pow_right₀ (by linarith) (show (72*n+212+6)*2 ≤ 9999*H^2 by
        nlinarith)).trans (onset_power h m)

theorem rect_decay (h : 10000 ≤ H) (m : onset H ≤ M) :
    log (scale M)^2 * exp (-Y (scale M)/3) ≤ 1 := by
  have v : 0 < log (scale M) := by linarith [Design.log_ten h m]
  have j : log (scale M) ≤ exp (Z (scale M)/10000) := by linarith [log_small h m]
  rw [sq]
  refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self v.le j) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_one_iff]
  linarith [(shift_box h m).2.1,Z_lower h m]

theorem rect_combine (h : 10000 ≤ H) (m : onset H ≤ M) (e : n ≤ H) {l u : ℝ}
    (a : l < u) (b : u ≤ 10^9*(u-l)) :
    let L := log (scale M)
    L/(u-l)*((10^72)^n*(3*u*exp (-Y (scale M)/3))) +
      (10^72)^n*(10^211*((H:ℝ)^6/L)) ≤ 1/√L := by
  intro L
  have v : 0 < L := by unfold L;linarith [Design.log_ten h m]
  have p : 0 < u-l := sub_pos.mpr a
  have y : (10000:ℝ) ≤ H := by exact_mod_cast h
  have s : (1:ℝ) ≤ (H:ℝ)^6 := one_le_pow₀ (by linarith)
  let A := ((10:ℝ)^72)^n
  let B := exp (-Y (scale M)/3)
  have q : 0 ≤ A := by unfold A; positivity
  have z : 0 ≤ B := (exp_pos _).le
  have j : L^2*B ≤ 1 := rect_decay h m
  calc
    _ ≤ L/(u-l)*(A*(3*(10^9*(u-l))*B)) + A*(10^211*((H:ℝ)^6/L)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num)) z) q) (div_pos v p).le) le_rfl
    _ = A*(3*10^9*(L^2*B) + 10^211*(H:ℝ)^6)/L := by field_simp
    _ ≤ (A*10^212*(H:ℝ)^6)/L := by
      rw [mul_assoc A]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) q) v.le
    _ ≤ √L/L := div_le_div_of_nonneg_right (rect_budget h m e) v.le
    _ = _ := by rw [div_eq_div_iff v.ne' (sqrt_pos.mpr v).ne',mul_self_sqrt v.le,one_mul]
end
end Explicit.Products
