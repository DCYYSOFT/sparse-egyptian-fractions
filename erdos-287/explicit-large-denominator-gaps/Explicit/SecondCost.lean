import Explicit.IntervalBlock
namespace Explicit.Distribution
open LargeGaps Real Finset SieveBound
noncomputable section
variable {H M R : ℕ} {l u : ℝ} {I : Finset PrimitiveChar}

theorem power_saving (h : 10000 ≤ H) (m : onset H ≤ M) :
    (H:ℝ)^6 ≤ Z (scale M)/10000 := by
  have r : (10000:ℝ) ≤ H := by exact_mod_cast h
  rw [le_div_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (H:ℝ)^6)).trans ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ (by linarith) (by decide : 7 ≤ 100)).trans (Z_room h m).1

theorem second_numeric {N W : ℝ} (_n : 0 ≤ N) (w : 10000 ≤ W) :
    24*(N*exp (W/10000))* (N*exp (W/10000) * (2*exp (W/10000))^2) ≤
      N^2 * exp (W/10) := by
  have a : 96 ≤ exp (W/100) := by linarith [add_one_le_exp (W/100)]
  calc
    _ = N^2 * (96 * exp (W/10000)^4) := by ring
    _ ≤ N^2 * (exp (W/100) * exp (W/10000)^4) := by gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [exp_le_exp]
      push_cast
      linarith

theorem second (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (p : 0 < R) (r : R^2 ≤ scale M) (v : ∀ x ∈ I, x.q ≤ R)
    (z : ℕ → ℂ) (a : ∀ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, ‖z n‖ ≤ 2*exp (Z (scale M)/10000)) :
    ∑ x ∈ I, ‖block (Ioc ⌊l⌋₊ ⌊u⌋₊) z x‖^2 ≤
      (scale M:ℝ)^2 * exp (Z (scale M)/10) := by
  have e := Z_lower h m
  have t := (s.scope h m s.ord le_rfl).1
  have b := (Nat.floor_le t.le).trans (s.hi.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (power_saving h m)) (Nat.cast_nonneg _)))
  have c : (R:ℝ)^2 ≤ (scale M:ℝ) * exp (Z (scale M)/10000) :=
    (by exact_mod_cast r : (R:ℝ)^2 ≤ scale M).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp (by linarith)))
  have g := large_sieve p I v (Ioc ⌊l⌋₊ ⌊u⌋₊) (fun _ y => (mem_Ioc.mp y).2) z
  refine g.trans (le_trans ?_ (second_numeric (Nat.cast_nonneg _) e))
  refine mul_le_mul (by linarith only [b,c]) ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine (sum_le_sum (fun i y => pow_le_pow_left₀ (norm_nonneg _) (a i y) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans b) (sq_nonneg _)
end
end Explicit.Distribution
