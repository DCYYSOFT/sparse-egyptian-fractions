import LargeGaps.SubLines
namespace LargeGaps.Lines
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Lines ι} {w c N : ℕ} {a b : ℝ}
    {S : Finset (Above w)} {H : (ι → ℝ) → ℝ}

def testSquare (L : Lines ι) (w c : ℕ) (a b : ℝ) (H : (ι → ℝ) → ℝ) (N : ℕ) (G : ℕ → ℝ) :=
  ∑ n ∈ sample w c a b N, sieveSum (L.eval n) H (Real.log N)⁻¹ ^ 2 * G n

theorem test_expand (hi : ∀ n ∈ sample w c a b N, isolated (L.eval n) S) (G : ℕ → ℝ) :
    L.testSquare w c a b H N G =
    ∑ f : S → Pick ι, pairedCoeff H (Real.log N)⁻¹ f * ∑ n ∈ L.eventSet f c a b N, G n := by
  unfold testSquare
  apply Eq.trans (sum_congr rfl (fun n hn =>
    congrArg (fun x : ℝ => x * G n) (sieve_square (hi n hn) H (Real.log N)⁻¹)))
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [mul_sum,eventSet,sum_filter]
  rfl

theorem test_error (hi : ∀ n ∈ sample w c a b N, isolated (L.eval n) S)
    (G : ℕ → ℝ) {s K : ℝ} (h : ∀ r, (∀ i, 0 ≤ r i) → |H r| ≤ K)
    (hs : narrow H s) (hn : 1 < N) (prime : Bool) (M : ℝ) (E : ℕ → ℝ)
    (he : ∀ q, 0 ≤ E q)
    (bound : ∀ f : S → Pick ι, |(∑ n ∈ L.eventSet f c a b N, G n) -
        M * (denom prime (jointMod (underlying S) f):ℝ)⁻¹| ≤ E (jointMod (underlying S) f)) :
    |L.testSquare w c a b H N G - M * signedMean prime S H (Real.log N)⁻¹| ≤
      K^2 * ∑ q ∈ Icc 1 ⌊(N:ℝ)^(2*s)⌋₊, ((multBase ι:ℝ)+1)^q.primeFactors.card * E q := by
  apply le_trans _ (collect_moduli S (sq_nonneg K) _ (paired_bound h hn) _ (paired_size hs hn) E he)
  rw [test_expand hi,signedMean,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro f _
  rw [pairedCoeff,← mul_assoc M,mul_comm (M * _),← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (bound f) (abs_nonneg _)
end
end LargeGaps.Lines
