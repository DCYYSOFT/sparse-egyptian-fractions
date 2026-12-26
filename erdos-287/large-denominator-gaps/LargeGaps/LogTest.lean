import LargeGaps.LargeCost
import LargeGaps.SmallCost
namespace LargeGaps
open Finset ArithmeticFunction
open scoped SchwartzMap
noncomputable section

def logTest (ψ : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) := SchwartzMap.smulLeftCLM ℂ (id : ℝ → ℝ) ψ

theorem logTest_apply (ψ : 𝓢(ℝ,ℂ)) (x : ℝ) : logTest ψ x = x * ψ x := by
  rw [logTest,SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),Complex.real_smul]
  rfl

theorem log_probe (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) (I : Finset PrimitiveChar) :
    meanProbe ψ N X I (logDerivAF vonMangoldt) ≤ |Real.log N| * meanProbe ψ N X I vonMangoldt +
      meanProbe (logTest ψ) N X I vonMangoldt := by
  unfold meanProbe
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have e : probe ψ N X (logDerivAF vonMangoldt) x = Real.log N * probe ψ N X vonMangoldt x +
      probe (logTest ψ) N X vonMangoldt x := by
    unfold probe
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    rw [show afVal (logDerivAF vonMangoldt) n = afVal vonMangoldt n * Real.log n from
      Complex.ofReal_mul _ _]
    simp only [kernelAt,logTest_apply,Complex.ofReal_sub]
    ring
  rw [e]
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs] using
    norm_add_le ((Real.log N:ℂ)*probe ψ N X vonMangoldt x) (probe (logTest ψ) N X vonMangoldt x)
end
end LargeGaps
