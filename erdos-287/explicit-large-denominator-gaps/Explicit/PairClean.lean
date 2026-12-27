import Explicit.PairRepeats
import Explicit.Restore
namespace Explicit.Design
open Real Geometry Products Finset Mark Mark.Observable Distribution
noncomputable section
set_option maxRecDepth 8192
open scoped Classical
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable {a b : Label k}
theorem pair_clean (m : onset H ≤ M) (h : a ≠ b) (w : ShortChoice) (f : ℕ → ℝ)
    (c : ∀ n ∈ D.grid (scale M), |f n| ≤ exp (10^76))
    (z : ∀ n ∈ D.grid (scale M), ¬rough (scale M) (D.F n a) → f n = 0) :
    |D.pairAvg l m h (fun n => f n*w.test D (scale M) b n) -
      D.pairAvg l m h (fun n => clean D a f n*w.test D (scale M) b n)| ≤ 1/10^50 := by
  have t := D.pair_repeats l m h w f c
  rw [repeats,sum_filter] at t
  have v := Design.repeat_relative D.large m (D.relative_all m l (D.energy m l).K (by simp))
  have kp : 0 < (D.energy m l).K := (D.actual l m).S.kp
  rw [pairAvg,pairAvg,← sub_div,abs_div,abs_of_pos kp,div_le_div_iff₀ kp (by norm_num),one_mul,
    mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ t) (by positivity)) v
  unfold Weights.raw
  rw [← sum_sub_distrib]
  refine le_of_eq (congrArg abs (sum_congr rfl ?_))
  intro n i
  by_cases y : rough (scale M) (D.F n a)
  · by_cases q : Squarefree (D.F n a) <;> simp [clean,q,y]
  · simp [clean,y,z n i y]

def majorSquare (N : ℕ) (a b : Label k) (x : ℝ) (n : ℕ) :=
  if rough N (D.F n a) then D.shortAt N b x n ^ 2 else 0
end
end Explicit.Design
