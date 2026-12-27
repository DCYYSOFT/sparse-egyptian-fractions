import Explicit.BandSum
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound
noncomputable section
variable {H M : ℕ} {l u : ℝ} {a b : ArithmeticFunction ℝ} {I : Finset PrimitiveChar}

theorem bands_cost (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u) :
    ((Nat.log 2 ⌊u⌋₊:ℝ)+1)*((Nat.log 2 (scale M):ℝ)+1) ≤ exp (Z (scale M)/10) := by
  have t := log_small h m
  have i : (Nat.log 2 ⌊u⌋₊:ℝ)+1 ≤ 4*exp (Z (scale M)/10000) := by
    linarith [natlog_le ⌊u⌋₊,span_log h m s]
  have j : (Nat.log 2 (scale M):ℝ)+1 ≤ 2*exp (Z (scale M)/10000) := by
    linarith [natlog_le (scale M)]
  refine (mul_le_mul i j (by positivity) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← exp_add]
  refine (mul_le_mul_of_nonneg_right (by linarith [tiny_const h m] :
    (4:ℝ)*2 ≤ exp (Z (scale M)/100)) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [Z_lower h m]

theorem long_total (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (i : Supported (scale M) a) (j : Supported (scale M) b)
    (v : ∀ x ∈ I, exp (Z (scale M)) ≤ x.q ∧ x.q ≤ maxLevel (scale M)) :
    ∑ x ∈ I, ‖probeAt ⌊l⌋₊ ⌊u⌋₊ (a*b) x‖ / x.q ≤ scale M * exp (-3*Z (scale M)/4) := by
  simp only [long_split i j]
  refine (sum_le_sum (fun x (_ : x ∈ I) => div_le_div_of_nonneg_right
    (norm_sum_le _ _) (Nat.cast_nonneg x.q))).trans ?_
  simp only [sum_div]
  rw [sum_comm]
  refine (sum_le_sum (fun k _ => band_sum h m s i j k v)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (bands_cost h m s) (by positivity :
    0 ≤ (scale M:ℝ)*exp (-9*Z (scale M)/10))).trans ?_
  rw [mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [Z_lower h m])) (by positivity)
end
end Explicit.Distribution
