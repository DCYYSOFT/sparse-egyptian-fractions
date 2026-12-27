import Explicit.LargeSieve
namespace Explicit.SieveBound
open LargeGaps Finset Real
noncomputable section
variable {R A B : ℕ} {I : Finset PrimitiveChar}

def size (S : Finset ℕ) (z : ℕ → ℂ) := √(∑ n ∈ S, ‖z n‖^2)
def cost (R A : ℕ) := √(4*(R:ℝ)^2+20*A)
def block (S : Finset ℕ) (z : ℕ → ℂ) (x : PrimitiveChar) := ∑ n ∈ S, z n * x.val n

theorem size_nn (S : Finset ℕ) (z : ℕ → ℂ) : 0 ≤ size S z := sqrt_nonneg _
theorem cost_nn (R A : ℕ) : 0 ≤ cost R A := sqrt_nonneg _
theorem size_sq (S : Finset ℕ) (z : ℕ → ℂ) : size S z ^ 2 = ∑ n ∈ S, ‖z n‖^2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
theorem size_mono {S T : Finset ℕ} (z : ℕ → ℂ) (u : S ⊆ T) : size S z ≤ size T z :=
  sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg u fun _ _ _ => sq_nonneg _)

theorem plain (p : 0 < R) (u : ∀ x ∈ I, x.q ≤ R)
    (S T : Finset ℕ) (z y : ℕ → ℂ) (a : ∀ m ∈ S, m ≤ A) (b : ∀ n ∈ T, n ≤ B) :
    ∑ x ∈ I, ‖block S z x * block T y x‖ ≤
      (cost R A * cost R B) * (size S z * size T y) := by
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (by unfold cost size;positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [mul_pow,size_sq,cost,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 4*(R:ℝ)^2+20*A),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 4*(R:ℝ)^2+20*B)]
  rw [mul_mul_mul_comm]
  exact mul_le_mul (large_sieve p I u S a z) (large_sieve p I u T b y)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem split_size (S T : Finset ℕ) (z y : ℕ → ℂ)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    size (S.filter P) z * size (T.filter Q) y +
      size (S.filter fun m => ¬P m) z * size (T.filter fun n => ¬Q n) y ≤
      size S z * size T y := by
  apply le_of_sq_le_sq _ (mul_nonneg (size_nn _ _) (size_nn _ _))
  have e (U : Finset ℕ) (f : ℕ → ℂ) (p : ℕ → Prop) [DecidablePred p] :
      size U f ^ 2 = size (U.filter p) f ^ 2 + size (U.filter fun i => ¬p i) f ^ 2 := by
    simp only [size_sq,sum_filter_add_sum_filter_not]
  rw [mul_pow,e S z P,e T y Q]
  nlinarith only [sq_nonneg (size (S.filter P) z * size (T.filter fun n => ¬Q n) y -
    size (S.filter fun m => ¬P m) z * size (T.filter Q) y)]
end
end Explicit.SieveBound
