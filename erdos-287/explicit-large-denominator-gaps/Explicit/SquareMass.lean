import Explicit.TriangleSum
import Mathlib.NumberTheory.LSeries.Nonvanishing
namespace Explicit.Distribution
open Finset ArithmeticFunction DirichletCharacter
open scoped ComplexOrder
noncomputable section
variable {q : ℕ} {χ : DirichletCharacter ℂ q}

set_option backward.isDefEq.respectTransparency.types false in
theorem square_power (v : χ^2 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    1 ≤ χ.zetaMul (p^(2*k)) := by
  simp only [zetaMul, toArithmeticFunction, coe_zeta_mul_apply, coe_mk,
    Nat.sum_divisors_prime_pow hp, pow_eq_zero_iff', hp.ne_zero, ne_eq, false_and, ↓reduceIte,
    Nat.cast_pow, map_pow]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr v p with h | h | h
  · rw [h,sum_range_succ']
    simp
  · rw [h,sum_range_succ',pow_zero]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by simp)
  · rw [h,neg_one_geom_sum]
    simp [show ¬ _root_.Even (2*k+1) by simp]

theorem square_large (v : χ^2 = 1) {n : ℕ} (h : 0 < n) :
    1 ≤ χ.zetaMul (n^2) := by
  rw [χ.isMultiplicative_zetaMul.multiplicative_factorization _ (pow_ne_zero 2 h.ne')]
  apply one_le_prod₀
  intro p m
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact square_power v (Nat.prime_of_mem_primeFactors m) _

theorem divisor_re (χ : DirichletCharacter ℂ q) (b : ℕ) :
    (χ.zetaMul b).re = ∑ d ∈ b.divisors, (χ (d:ZMod q)).re := by
  rw [zetaMul,coe_zeta_mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro d m
  simp [toArithmeticFunction,(Nat.pos_of_mem_divisors m).ne']
end
end Explicit.Distribution
