import Explicit.MainScale
namespace Explicit.Design
open Finset Real
noncomputable section
variable {k H p : ℕ} (D : Design k H p)
def primeTax (n : ℕ) := log n/(n:ℝ)

theorem tax_sum {n : ℕ} (h : 0 < n) :
    ∑ q ∈ n.primeFactors, primeTax q ≤ log n := by
  have a : ∀ q ∈ n.primeFactors, (1:ℝ) ≤ q :=
    fun q m => by exact_mod_cast (Nat.prime_of_mem_primeFactors m).pos
  have b : 0 < ∏ q ∈ n.primeFactors, q :=
    prod_pos fun q m => (Nat.prime_of_mem_primeFactors m).pos
  have c := Nat.le_of_dvd h (Nat.prod_primeFactors_dvd n)
  refine le_trans (b := ∑ q ∈ n.primeFactors, log q) (sum_le_sum ?_) ?_
  · intro q m
    exact div_le_self (log_natCast_nonneg q) (a q m)
  · have t := log_le_log (Nat.cast_pos.mpr b) (Nat.cast_le.mpr c)
    rw [Nat.cast_prod,log_prod (fun q m => (zero_lt_one.trans_le (a q m)).ne')] at t
    exact t

theorem forbidden_tax :
    ∑ q ∈ D.forbidden.primeFactors, primeTax q ≤ (H:ℝ)^5+1 := by
  have h := D.large
  have u : 0 < D.modulus := Nat.zero_lt_of_lt D.range_c
  have v : 0 < p := Nat.pos_of_mul_pos_right D.forbidden_pos
  have := Sieve.K_ten h
  have c := D.S.modulus_bound D.size (by omega) (by omega)
  have b := (Nat.cast_le.mpr c).trans_lt (Sieve.exp_bound h)
  have j : log D.modulus ≤ (H:ℝ)^5 :=
    (log_le_log (Nat.cast_pos.mpr u) b.le).trans_eq (log_exp _)
  have e : ∑ q ∈ p.primeFactors, primeTax q ≤ 1 := by
    by_cases a : p = 1
    · simp [a]
    rw [(D.excluded a).1.primeFactors,sum_singleton,primeTax,div_le_iff₀ (Nat.cast_pos.mpr v)]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast v)]
  rw [forbidden,Nat.primeFactors_mul v.ne' u.ne',sum_union (D.coprime.disjoint_primeFactors)]
  linarith [tax_sum u]
end
end Explicit.Design
