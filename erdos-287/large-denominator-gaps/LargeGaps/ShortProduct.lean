import LargeGaps.ProbeMean
namespace LargeGaps
open Finset ArithmeticFunction
open scoped SchwartzMap
noncomputable section
variable {ψ : 𝓢(ℝ,ℂ)} {N X D E : ℕ} {I : Finset PrimitiveChar}

def lowWindow (ψ : 𝓢(ℝ,ℂ)) (N D : ℕ) := ∀ n ≤ D, 0 < n → kernelAt ψ N n = 0

theorem afCut_value (D : ℕ) (a : ArithmeticFunction ℝ) (n : ℕ) :
    afCut D a n = if n ≤ D then a n else 0 := rfl

theorem cut_product (a b : ArithmeticFunction ℝ) {n : ℕ} (h : D*E < n) :
    (afCut D a * afCut E b) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro i hi
  have e := (Nat.mem_divisorsAntidiagonal.mp hi).1
  rw [afCut_value,afCut_value]
  split
  · rename_i l
    rw [ite_eq_right (show ¬i.2 ≤ E from fun u =>
      (not_le.mpr h) (e ▸ Nat.mul_le_mul l u)),mul_zero]
  rw [zero_mul]

theorem probe_short (a : ArithmeticFunction ℝ) (x : PrimitiveChar)
    (l : lowWindow ψ N D) (zero : ∀ n > D, a n = 0) : probe ψ N X a x = 0 := by
  apply sum_eq_zero
  intro n m
  rcases le_or_gt n D with q|q
  · rw [l n q (mem_Ioc.mp m).1,zero_mul]
  simp [afVal,zero n q]

theorem mean_add (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) (I : Finset PrimitiveChar) (a b : ArithmeticFunction ℝ) :
    meanProbe ψ N X I (a+b) ≤ meanProbe ψ N X I a + meanProbe ψ N X I b := by
  unfold meanProbe
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => by rw [probe_add]; exact norm_add_le _ _

theorem mean_sub (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) (I : Finset PrimitiveChar) (a b : ArithmeticFunction ℝ) :
    meanProbe ψ N X I (a-b) ≤ meanProbe ψ N X I a + meanProbe ψ N X I b := by
  unfold meanProbe
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => by rw [probe_sub]; exact norm_sub_le _ _

theorem drop_short_product (a b : ArithmeticFunction ℝ) (l : lowWindow ψ N (D*E)) :
    meanProbe ψ N X I (afCut D a * b) =
      meanProbe ψ N X I (afCut D a * (b-afCut E b)) := by
  rw [mul_sub]
  apply sum_congr rfl
  intro x _
  rw [probe_sub,probe_short _ _ l (fun _ h => cut_product _ _ h),sub_zero]

theorem cut_zero (a : ArithmeticFunction ℝ) (n : ℕ) (h : n ∈ Ioc D X) : afCut D a n = 0 :=
  ite_eq_right (not_le.mpr (mem_Ioc.mp h).1)
end
end LargeGaps
