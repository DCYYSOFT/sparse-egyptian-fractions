import Explicit.PrimeHead
import Mathlib.Analysis.Fourier.ZMod
namespace Explicit.SieveBound
open Complex
open scoped ComplexConjugate
noncomputable section

def freq (n : ℕ) : ℂ := n * (2 * Real.pi * I)
def wave (n : ℕ) (x : ℝ) := exp (freq n * x)

theorem wave_diff (n : ℕ) (x : ℝ) : HasDerivAt (wave n) (freq n * wave n x) x := by
  unfold wave
  simpa only [ofReal_one,mul_one,one_mul,mul_comm] using ((hasDerivAt_id' x).ofReal_comp.const_mul (freq n)).cexp

theorem wave_conj (n : ℕ) (x : ℝ) : conj (wave n x) = exp (-freq n * x) := by
  rw [wave,← exp_conj]
  simp [freq,map_ofNat]

theorem orth_zero {c : ℂ} (h : c ≠ 0) (e : exp c = 1) :
    (∫ x : ℝ in 0..1, exp (c * x)) = 0 := by
  have g (x : ℝ) : HasDerivAt (fun t : ℝ => exp (c * t)) (c * exp (c * x)) x := by
    simpa only [ofReal_one,mul_one,one_mul,mul_comm] using ((hasDerivAt_id' x).ofReal_comp.const_mul c).cexp
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun x _ => g x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul,ofReal_one,ofReal_zero,mul_one,mul_zero,e,exp_zero,
    sub_self] at a
  exact (mul_eq_zero.mp a).resolve_left h

theorem orth (n m : ℕ) :
    (∫ x : ℝ in 0..1, wave n x * conj (wave m x)) = if n = m then 1 else 0 := by
  simp only [wave_conj]
  simp only [wave,← exp_add,← add_mul,← sub_eq_add_neg]
  split
  · subst m
    simp
  · rename_i h
    apply orth_zero
    · rw [freq,freq,← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h))
        (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    · rw [exp_sub,freq,freq,exp_nat_mul,exp_nat_mul,exp_two_pi_mul_I,one_pow,one_pow,div_one]
end
end Explicit.SieveBound
