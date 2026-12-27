import Explicit.QuadError
import Explicit.GroupSum
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*}
def combine (z : Entry → ℝ) (U : Entry → Ω → ℝ) (n : Ω) :=
  ∑ i, z i * U i n
theorem combine_residual (j : Freq) (U : Entry → Ω → ℝ) (n : Ω) :
    combine (residualWeights j) U n =
      combine (lifted baseInt) U n - combine (controlWeights j) U n := by
  simp only [combine,weights_sub,sub_mul,sum_sub_distrib]

namespace Probability
variable (P : Probability Ω)
theorem avg_linear (z : Entry → ℝ) (U : Entry → Ω → ℝ) :
    P.avg (combine z U) = ∑ i, z i * P.avg (U i) := by
  unfold combine
  rw [P.swap]
  simp_rw [P.scale]

theorem cov_linear (z : Entry → ℝ) (U : Entry → Ω → ℝ) (X : Ω → ℝ) :
    P.cov X (combine z U) = ∑ i, z i * P.cov X (U i) := by
  simp only [cov,avg_linear,combine,mul_sum,mul_sub,sum_sub_distrib,P.swap]
  simp_rw [mul_left_comm (X _) (z _),P.scale,mul_left_comm (P.avg X) (z _)]

theorem cov_comm (X Y : Ω → ℝ) : P.cov X Y = P.cov Y X := by
  simp only [cov,mul_comm]

theorem cov_form (z : Entry → ℝ) (U : Entry → Ω → ℝ) :
    P.cov (combine z U) (combine z U) = form (fun i j => P.cov (U i) (U j)) z := by
  rw [P.cov_linear]
  apply sum_congr rfl
  intro i _
  rw [P.cov_comm,P.cov_linear,mul_sum]
  simp only [mul_assoc]
end Probability
end
end Explicit
