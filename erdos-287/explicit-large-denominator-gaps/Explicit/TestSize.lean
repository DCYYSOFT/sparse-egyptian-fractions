import Explicit.RampSize
namespace Explicit.Mark
open Real Geometry Distribution Products
noncomputable section
set_option maxRecDepth 8192
variable {k H p M F n : ℕ}

theorem test_abs {j N : ℕ} (y : 0 < j) (a : 0 < F) (e : (F.primeFactors.card:ℝ) ≤ 2*10^70)
    (i : Entry) : |U j N F i| ≤ exp (10^72) := by
  have h := supported i
  unfold U
  split
  · rw [abs_mul,abs_mul]
    have c := mul_le_mul (mul_le_mul (mark_abs N F i) (sieve_abs y (h.1.trans_le h.2.1) a N)
      (abs_nonneg _) (by positivity)) (sieve_abs y h.1 a N) (abs_nonneg _) (by positivity)
    refine c.trans ?_
    have b : (2:ℝ)^F.primeFactors.card ≤ exp F.primeFactors.card := by
      rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow]
      exact mul_le_of_le_one_right (by positivity)
        (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    have z : 1+(F.primeFactors.card:ℝ) ≤ exp F.primeFactors.card := by
      linarith [add_one_le_exp (F.primeFactors.card:ℝ)]
    refine (mul_le_mul (mul_le_mul z b (by positivity) (exp_pos _).le) b (by positivity)
      (by positivity)).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  · rw [abs_zero];exact (exp_pos _).le

theorem layer_size {N : ℕ} (a : 0 < F) (b : log F ≤ 2*log N)
    (t : 0 < log N) (r : rough N F) : (F.primeFactors.card:ℝ) ≤ 2*10^70 := by
  have e (q : ℕ) (i : q ∈ F.primeFactors) : 1/10^70*log N ≤ log q :=
    ((lt_div_iff₀ t).mp (r q i)).le
  have j := (Finset.sum_le_sum e).trans ((omega_log a).trans b)
  rw [Finset.sum_const,nsmul_eq_mul] at j
  apply le_of_mul_le_mul_right _ t
  linarith only [j]

theorem actual_size (D : Design k H p) (m : onset H ≤ M) (a : Label k)
    (t : n ∈ D.grid (scale M)) (i : Entry) :
    |values D (scale M) a i n| ≤ exp (10^72) := by
  by_cases r : rough (scale M) (D.F n a)
  · have b := log_le_log (Nat.cast_pos.mpr (D.positive n a))
      (D.image_upper m (Finset.mem_filter.mp t).1 a).le
    rw [log_mul (scale_pos D.large m).ne' (exp_pos _).ne',log_exp] at b
    exact test_abs (N := scale M) (Nat.mul_pos (by decide : 0 < 1000) D.dim_pos) (D.positive n a)
      (layer_size (N := scale M) (D.positive n a) (by linarith [D.window_log m,D.log_pos_scale m]) (D.log_pos_scale m) r) i
  · simp only [values,U,ite_eq_right r,abs_zero]
    exact (exp_pos _).le
end
end Explicit.Mark
