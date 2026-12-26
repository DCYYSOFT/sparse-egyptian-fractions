import LargeGaps.OmegaMoment
import LargeGaps.Average
namespace LargeGaps
open Finset

theorem log_moment (N J : ℕ) :
    ∑ n ∈ Icc 1 N, ((J:ℝ)+1)^n.primeFactors.card / n ≤
      (1 + Real.log N)^(J+1) := by
  apply (omega_moment N J).trans
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    using harmonic_le_one_add_log N

/-- The exact cost of inserting a divisor-tuple multiplicity into a sum
of nonnegative progression errors. The unweighted sum is retained. -/
theorem insert_weight (Q J : ℕ) (W K : ℝ) (hK : 0 ≤ K) (hj : 2*W^2 ≤ (J:ℝ)+1)
    (E : ℕ → ℝ) (nn : ∀ q ∈ Icc 1 Q, 0 ≤ E q)
    (triv : ∀ q ∈ Icc 1 Q, E q ≤ K * (2:ℝ)^q.primeFactors.card / q) :
    (∑ q ∈ Icc 1 Q, W^q.primeFactors.card * E q)^2 ≤
    (∑ q ∈ Icc 1 Q, E q) * (K * (1+Real.log Q)^(J+1)) := by
  apply (weighted_error _ E (fun q => W^q.primeFactors.card) nn).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg nn)
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_moment Q J) hK)
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  apply (mul_le_mul_of_nonneg_left (triv q hq) (sq_nonneg _)).trans
  calc
    _ = K * ((2 * W^2)^q.primeFactors.card / (q:ℝ)) := by
      rw [mul_pow,← pow_mul, mul_comm q.primeFactors.card 2,pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj _) (by positivity)) hK

theorem bv_transfer (N Q J h : ℕ) (W K V : ℝ)
    (hQ : 0 < Q) (le : Q ≤ N) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hj : 2*W^2 ≤ (J:ℝ)+1)
    (E : ℕ → ℝ) (nn : ∀ q ∈ Icc 1 Q, 0 ≤ E q)
    (triv : ∀ q ∈ Icc 1 Q, E q ≤ K*N*(1+Real.log N) * (2:ℝ)^q.primeFactors.card / q)
    (bv : ∑ q ∈ Icc 1 Q, E q ≤ V*N/(1+Real.log N)^(J+2+2*h)) :
    (∑ q ∈ Icc 1 Q, W^q.primeFactors.card * E q)^2 ≤
      V*K*((N:ℝ)/(1+Real.log N)^h)^2 := by
  have q1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hQ.trans_le le
  have lp : 0 < 1+Real.log N := by linarith [Real.log_nonneg n1]
  have qp : 0 ≤ 1+Real.log Q := by linarith [Real.log_nonneg q1]
  have up := Real.log_le_log (by positivity : (0:ℝ)<Q) (show (Q:ℝ) ≤ N by exact_mod_cast le)
  have k : 0 ≤ K*N*(1+Real.log N) := by positivity
  apply (insert_weight Q J W _ k hj E nn triv).trans
  apply (mul_le_mul bv (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ qp (show 1+Real.log Q ≤ 1+Real.log N by linarith) (J+1)) k)
    (mul_nonneg k (pow_nonneg qp _)) (by positivity)).trans
  apply le_of_eq
  rw [pow_add,mul_comm 2 h,pow_mul,pow_add,pow_add]
  field_simp
end LargeGaps
