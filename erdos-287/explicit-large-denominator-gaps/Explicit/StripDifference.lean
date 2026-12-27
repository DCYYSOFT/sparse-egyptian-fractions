import Explicit.TinyReciprocal
import LargeGaps.PrimeDifference
namespace Explicit
open LargeGaps Finset Real
theorem strip_difference {n q : ℕ} (h : 0 < n) (p : q.Prime) (d : q ∣ n)
    (N : ℕ) (v : ℝ → ℝ) :
    sieveValue N n v = sieveValue N (strip q n) (difference (coord N q) v) := by
  rw [sieve_difference p d,← square_sieve]
  have e : awayDivisors q n = (strip q n).divisors.filter Squarefree := by
    ext a
    simp only [awayDivisors,mem_filter,Nat.mem_divisors,h.ne',(strip_positive q n).ne',
      ne_eq,not_false_eq_true,and_true]
    by_cases u : Squarefree a
    · simp [u,strip_iff h.ne' u]
      intro _
      rw [Nat.coprime_comm,p.coprime_iff_not_dvd]
    simp [u]
  rw [e]
  rfl
end Explicit
