/- DCYYSOFT · 2026 -/
import R61Adapters
import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit false
namespace R61Finite
open scoped BigOperators

-- E. Beyond exponent q every step is at least the mean step up to q.
private theorem powerStep {q : ℕ} {u ξ : ℝ} (hq : 0 < q) (hξ : 1 < ξ)
    (he : ξ ^ q = u) (m n : ℕ) (hm : q ≤ m) (hn : m ≤ n) :
    (u - 1) * ((n : ℝ) / q - (m : ℝ) / q) ≤ ξ ^ n - ξ ^ m := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hξ' : 0 < ξ := lt_trans zero_lt_one hξ
  have h0 : 0 ≤ ξ - 1 := sub_nonneg.mpr hξ.le
  have hu : u ≤ ξ ^ m := he.symm.le.trans (pow_le_pow_right₀ hξ.le hm)
  have slope : (u - 1) / q ≤ ξ ^ m * (ξ - 1) := by
    apply (div_le_iff₀ hq').mpr
    calc
      u - 1 = (∑ i ∈ Finset.range q, ξ ^ i) * (ξ - 1) := by rw [geom_sum_mul, he]
      _ ≤ (∑ _i ∈ Finset.range q, ξ ^ m) * (ξ - 1) := by
        apply mul_le_mul_of_nonneg_right _ h0
        exact Finset.sum_le_sum fun i hi =>
          (pow_le_pow_right₀ hξ.le (Finset.mem_range.mp hi).le).trans (he.le.trans hu)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsum : ((n - m : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range (n - m), ξ ^ i := by
    calc
      _ = ∑ _i ∈ Finset.range (n - m), (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_pow₀ hξ.le
  calc
    _ = (u - 1) / q * ((n - m : ℕ) : ℝ) := by rw [Nat.cast_sub hn]; ring
    _ ≤ (ξ ^ m * (ξ - 1)) * (∑ i ∈ Finset.range (n - m), ξ ^ i) :=
      mul_le_mul slope hsum (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hξ'.le _) h0)
    _ = ξ ^ m * (ξ ^ (n - m) - 1) := by rw [mul_assoc, mul_geom_sum]
    _ = _ := by rw [mul_sub, ← pow_add, Nat.add_sub_of_le hn, mul_one]

theorem pointGap : PointGapGoal := by
  intro q a u ξ hq ha hb hu hξ he
  have hu0 := lt_trans zero_lt_one hu.1
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  let x := ξ ^ a
  let y := (a : ℝ) / q
  have hx : u ≤ x := he.symm.le.trans (pow_le_pow_right₀ hξ.le ha)
  have h2 : ξ ^ (2 * q) = u ^ 2 := by rw [Nat.mul_comm, pow_mul, he]
  have hx' : x ≤ u ^ 2 := (pow_le_pow_right₀ hξ.le hb).trans h2.le
  have hx0 := hu0.trans_le hx
  have hy : 1 ≤ y := (one_le_div₀ hq0).mpr (by exact_mod_cast ha)
  have hy' : y ≤ 2 := (div_le_iff₀ hq0).mpr (by exact_mod_cast hb)
  have low : (u - 1) * (y - 1) ≤ x - u := by
    have t := powerStep hq hξ he q a le_rfl ha
    rw [div_self hq0.ne', he] at t
    exact t
  have high : (u - 1) * (2 - y) ≤ u ^ 2 - x := by
    have t := powerStep hq hξ he a (2 * q) ha hb
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hq0.ne', h2] at t
    exact t
  have mult : x ^ 2 / u ^ 2 ≤ x + 1 / u ^ 3 := by
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply (div_le_iff₀ (pow_pos hu0 2)).mpr
    rw [sq x]
    exact mul_le_mul_of_nonneg_left hx' hx0.le
  have hlo := sub_nonneg.mpr hy
  have hhi := sub_nonneg.mpr hy'
  refine ⟨mul_nonneg hlo hhi, ?_⟩
  have result : penalty u * gap q a ≤ base u - x - 1 / x ^ 2 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hx0 2)).mp
    rw [(endpoint u x hu hx hx').1]
    calc
      _ = ((u - 1) * (y - 1)) * ((u - 1) * (2 - y)) * (x ^ 2 / u ^ 2) := by
        change x ^ 2 * ((1 - 1 / u) ^ 2 * ((y - 1) * (2 - y))) = _
        field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul low high
        (mul_nonneg (sub_nonneg.mpr hu.1.le) hhi) (sub_nonneg.mpr hx))
        mult (by positivity) (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'))
  change x + 1 / x ^ 2 ≤ base u - penalty u * gap q a
  linarith

end R61Finite
