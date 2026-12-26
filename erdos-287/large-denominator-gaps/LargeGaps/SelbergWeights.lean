import LargeGaps.TypeWeights
namespace LargeGaps
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

def logTail (T : ℕ) := logDerivAF log - afCut T (logDerivAF log)

theorem tail_value (T n : ℕ) :
    logTail T n = if n ≤ T then 0 else Real.log n ^ 2 := by
  change Real.log n*Real.log n - (if n ≤ T then Real.log n*Real.log n else 0) = _
  split <;> ring

theorem tail_nn (T n : ℕ) : 0 ≤ logTail T n := by rw [tail_value]; split <;> positivity

theorem tail_mono (T X : ℕ) : MonotoneOn (logTail T) (Set.Icc 1 X) := by
  intro i hi j hj le
  rw [tail_value]
  split
  · exact tail_nn _ _
  rename_i p
  rw [tail_value,ite_eq_right (fun h => p (le.trans h))]
  exact pow_le_pow_left₀ (log_nat_nn (mem_Icc.mpr hi)) (log_nat_mono hi hj le) _

theorem sq_control {I : Finset PrimitiveChar} {R : ℕ} (q : ∀ x ∈ I, x.q ≤ R)
    (T X : ℕ) : BlockControl I X (afVal (afCut T (logDerivAF log))) (R*Real.log T^2) := by
  apply short_control q
  intro Y _
  have a (n : ℕ) (m : n ∈ Ioc 0 Y) :
      ‖afVal (afCut T (logDerivAF log)) n‖ ≤ Real.log T^2 := by
    rw [afVal,Complex.norm_real,Real.norm_eq_abs,afCut_value]
    split
    · rename_i l
      change |Real.log n * Real.log n| ≤ _
      rw [← sq,abs_of_nonneg (sq_nonneg _)]
      have p := (mem_Ioc.mp m).1
      exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast p))
        (Real.log_le_log (by positivity) (Nat.cast_le.mpr l)) _
    rw [abs_zero]; positivity
  apply (sum_le_sum a).trans
  simp [mul_comm]

theorem plain_mu_control {I : Finset PrimitiveChar} {R : ℕ} (q : ∀ x ∈ I, x.q ≤ R)
    (X : ℕ) : BlockControl I X (afVal ((μ : ArithmeticFunction ℝ)-afCut (R^4) μ)) 2 := by
  rw [← mul_one (2:ℝ)]
  apply long_control q (le_refl (R^4))
  · intro n h
    change (↑((μ n:ℝ)-(if n ≤ R^4 then (μ n:ℝ) else 0)):ℂ) = _
    simp [h]
  intro Y _
  have a (n : ℕ) (_ : n ∈ Ioc 0 Y) :
      ‖afVal ((μ : ArithmeticFunction ℝ)-afCut (R^4) μ) n‖^2 ≤ 1 := by
    apply pow_le_one₀ (norm_nonneg _)
    rw [afVal,Complex.norm_real,Real.norm_eq_abs]
    change |(μ n:ℝ)-(if n ≤ R^4 then (μ n:ℝ) else 0)| ≤ _
    split
    · simp
    rw [sub_zero]
    exact_mod_cast (abs_moebius_le_one (n := n))
  apply (sum_le_sum a).trans
  simp
end
end LargeGaps
