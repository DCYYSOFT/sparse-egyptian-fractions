import Explicit.GuardSum
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p N : ℕ} (D : Design k H p)
theorem count_sum (t : 0 < log N) (a : Label k) (n : ℕ) (X : ℝ) :
    D.tinyCount N a n * X = ∑ q ∈ tinyPrimes N, if q ∣ D.F n a then X else 0 := by
  have h : (tinyPrimes N).filter (fun q => q ∣ D.F n a) =
      (D.F n a).primeFactors.filter (fun q => coord N q ≤ 1/10^70) := by
    ext q
    simp only [mem_filter,tiny_mem t,Nat.mem_primeFactors,(D.positive n a).ne',ne_eq,
      not_false_eq_true,and_true]
    tauto
  rw [← sum_filter,h,sum_const,nsmul_eq_mul,tinyCount]

variable (l : 1940400 ≤ log H) (e : Order k H 2)
theorem forced_sum_eq (t : 0 < log N) (R : Fin 2 → RampData) (i : Fin 2) :
    ∑ q ∈ tinyPrimes N, D.forcedSum l e R i N q =
      ∑ n ∈ D.grid N, D.tinyCount N (e (.inr i)) n *
        D.pairedAt e (D.sheet l e R) (D.sheet l e R) N n := by
  simp only [forcedSum,D.count_sum t]
  rw [sum_comm]
end
end Explicit.Design
