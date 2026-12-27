import Explicit.PrimeLogSum
import Explicit.Guard
namespace Explicit
open Real Finset Geometry
noncomputable section
set_option maxRecDepth 8192
variable {H k p M N q : ℕ}
def tinyTop (N : ℕ) := ⌊exp (log N/10^70)⌋₊
def tinyPrimes (N : ℕ) := (Ioc 0 (tinyTop N)).filter Nat.Prime

theorem tiny_mem (v : 0 < log N) :
    q ∈ tinyPrimes N ↔ q.Prime ∧ coord N q ≤ 1/10^70 := by
  simp only [tinyPrimes,tinyTop,mem_filter,mem_Ioc,Nat.le_floor_iff (exp_pos _).le]
  by_cases g : q.Prime
  · simp only [g,g.pos,and_true,true_and,coord,div_le_iff₀ v,one_div,inv_mul_eq_div,
      log_le_iff_le_exp (Nat.cast_pos.mpr g.pos)]
  simp [g]

theorem tiny_logs (h : 10000 ≤ H) (m : onset H ≤ M) :
    ∑ q ∈ tinyPrimes (scale M), log q / q ≤ 4*(log (scale M)/10^70) := by
  let L := log (scale M)/10^70
  have g : 1 ≤ L := by unfold L; linarith only [Products.cutoff_floor h m,Products.room h m]
  have e : 1 ≤ tinyTop (scale M) := Nat.le_floor (by
    rw [Nat.cast_one];exact one_le_exp (zero_le_one.trans g))
  have t : log (tinyTop (scale M)) ≤ L :=
    (log_le_log (by exact_mod_cast e : 0 < (tinyTop (scale M):ℝ))
      (Nat.floor_le (exp_pos L).le)).trans_eq (log_exp L)
  exact (Sieve.prime_logs_cap e).trans (by change _ ≤ 4*L; linarith only [g,t])

theorem tiny_squares (h : 10000 ≤ H) (m : onset H ≤ M) :
    ∑ q ∈ tinyPrimes (scale M), (coord (scale M) q)^2 / q ≤ 4/10^140 := by
  have v : 0 < log (scale M) := by linarith [Design.log_ten h m]
  have u := mul_le_mul_of_nonneg_left (tiny_logs h m)
    (show 0 ≤ (1/10^70)/log (scale M) by positivity)
  rw [mul_sum] at u
  refine le_trans (sum_le_sum ?_) (u.trans_eq (by field_simp))
  intro q i
  have t := (tiny_mem v).mp i
  rw [sq]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t.2
    (div_nonneg (log_natCast_nonneg q) v.le)) (Nat.cast_nonneg q)).trans_eq ?_
  ring
end
end Explicit
