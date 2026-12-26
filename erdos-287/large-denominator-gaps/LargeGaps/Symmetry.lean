import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
namespace LargeGaps
open ArithmeticFunction Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

def logDerivAF (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * Real.log n,by simp⟩

theorem logDeriv_product (f g : ArithmeticFunction ℝ) :
    logDerivAF (f*g) = logDerivAF f * g + f * logDerivAF g := by
  ext n
  change (f*g) n * Real.log n = (logDerivAF f*g) n + (f*logDerivAF g) n
  simp only [ArithmeticFunction.mul_apply,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨e,h⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  have ne := mul_ne_zero_iff.mp (show d.1*d.2 ≠ 0 from e ▸ h)
  rw [← e,Nat.cast_mul,Real.log_mul (by exact_mod_cast ne.1) (by exact_mod_cast ne.2)]
  change _ = f d.1 * Real.log d.1 * g d.2 + f d.1 * (g d.2 * Real.log d.2)
  ring

theorem selberg_symmetry :
    logDerivAF vonMangoldt + vonMangoldt*vonMangoldt = logDerivAF log * μ := by
  have t : logDerivAF (ζ : ArithmeticFunction ℝ) = log := by
    ext n
    change (ζ : ArithmeticFunction ℝ) n * Real.log n = Real.log n
    by_cases h : n = 0
    · simp [h]
    simp [h]
  conv_rhs => lhs; arg 1; rw [← vonMangoldt_mul_zeta]
  rw [logDeriv_product,t,add_mul,mul_assoc,mul_assoc,coe_zeta_mul_coe_moebius,
    log_mul_moebius_eq_vonMangoldt,mul_one]

def afCut (D : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ D then f n else 0,by simp⟩

theorem vaughan_split (D : ℕ) :
    let u := afCut D μ
    let l := afCut D vonMangoldt
    vonMangoldt = l + u*log - u*l*ζ + ((μ : ArithmeticFunction ℝ)-u)*ζ*(vonMangoldt-l) := by
  intro u l
  rw [sub_mul,coe_moebius_mul_coe_zeta,← vonMangoldt_mul_zeta]
  ring
end
end LargeGaps
