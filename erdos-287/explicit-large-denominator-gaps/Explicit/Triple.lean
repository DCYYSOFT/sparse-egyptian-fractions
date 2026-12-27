import Explicit.MangoldtSignal
namespace Explicit.Distribution
open Complex
noncomputable section
variable {σ : ℝ} {q : ℕ} [NeZero q]

theorem phase_bound (t : ℝ) {n : ℕ} (h : n ≠ 0) : ‖twist t n‖ = 1 := by
  rw [twist,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

theorem phase_double (t : ℝ) (n : ℕ) : twist (2*t) n = (twist t n)^2 := by
  rw [twist,twist,← cpow_nat_mul]
  push_cast
  congr 1
  ring

theorem triple_nn {z : ℂ} (u : ‖z‖ ≤ 1) :
    0 ≤ 3+4*z.re+(z^2).re := by
  have e := pow_le_pow_left₀ (norm_nonneg z) u 2
  rw [Complex.sq_norm,Complex.normSq_apply] at e
  rw [sq,mul_re]
  nlinarith [sq_nonneg (z.re+1)]

theorem phase_triple (h : 1 < σ) (t : ℝ) :
    0 ≤ 3*poleSignal σ 0 + 4*poleSignal σ t + poleSignal σ (2*t) := by
  apply HasSum.nonneg _ ((((pole_sum h 0).mul_left 3).add
    ((pole_sum h t).mul_left 4)).add (pole_sum h (2*t)))
  intro n
  by_cases v : n = 0
  · simp [v,scaleTerm]
  simp only [phase_double,show twist 0 n = 1 by simp [twist],one_re]
  convert mul_nonneg (scaleTerm_nn σ n) (triple_nn (phase_bound t v).le) using 1
  ring

theorem char_triple (h : 1 < σ) (t : ℝ) (χ : DirichletCharacter ℂ q) :
    0 ≤ 3*poleSignal σ 0 + 4*signal σ t χ + signal σ (2*t) (χ^2) := by
  apply HasSum.nonneg _ ((((pole_sum h 0).mul_left 3).add
    ((signal_sum h t χ).mul_left 4)).add (signal_sum h (2*t) (χ^2)))
  intro n
  by_cases v : n = 0
  · simp [v,scaleTerm]
  simp only [phase_double,show twist 0 n = 1 by simp [twist],one_re,
    MulChar.pow_apply' χ (by decide : 2 ≠ 0),← mul_pow]
  have e : ‖χ (n:ZMod q)*twist t n‖ ≤ 1 := by rw [norm_mul,phase_bound t v,mul_one];exact χ.norm_le_one _
  convert mul_nonneg (scaleTerm_nn σ n) (triple_nn e) using 1
  ring

theorem real_triple (h : 1 < σ) (t : ℝ) {χ : DirichletCharacter ℂ q} (u : χ^2 = 1) :
    0 ≤ 3*poleSignal σ 0 + 4*signal σ t χ + poleSignal σ (2*t) := by
  apply HasSum.nonneg _ ((((pole_sum h 0).mul_left 3).add
    ((signal_sum h t χ).mul_left 4)).add (pole_sum h (2*t)))
  intro n
  by_cases v : n = 0
  · simp [v,scaleTerm]
  simp only [phase_double,show twist 0 n = 1 by simp [twist],one_re]
  have e : 0 ≤ 3+4*(χ (n:ZMod q)*twist t n).re+((twist t n)^2).re := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr u n with a|a|a
    · rw [a,zero_mul,zero_re]
      have b := (abs_le.mp (abs_re_le_norm (twist t n ^ 2))).1
      rw [norm_pow,phase_bound t v] at b
      linarith
    · rw [a,one_mul];exact triple_nn (phase_bound t v).le
    · rw [a,neg_one_mul]
      simpa using triple_nn (z := -twist t n) (by simp [phase_bound t v])
  convert mul_nonneg (scaleTerm_nn σ n) e using 1
  ring
end
end Explicit.Distribution
