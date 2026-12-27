import Explicit.FreeMass
import Mathlib.RingTheory.PowerSeries.Derivative
namespace Explicit.Lattice
open Finset PowerSeries
noncomputable section
def gen (f : ℕ → ℝ) := PowerSeries.mk (series f)
def shift (f : ℕ → ℝ) := PowerSeries.mk (fun n => f (n+1))

theorem coeff_convolution (A B : PowerSeries ℝ) (n : ℕ) :
    coeff n (A*B) = ∑ i ∈ range (n+1), coeff i A * coeff (n-i) B := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i A * coeff j B)]

theorem gen_deriv (f : ℕ → ℝ) : derivative (gen f) = shift f * gen f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative,coeff_convolution,gen,shift,coeff_mk,mul_comm,← Nat.cast_succ,
    series_recur f (Nat.succ_pos n)]
  simp only [coeff_mk]
  symm
  apply sum_bij (fun i _ => i+1)
  · intro i t
    simp only [mem_range] at t
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intros;omega
  · intro i t
    have e := mem_Ioc.mp t
    exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  · intro i _
    rw [show n.succ-(i+1) = n-i by omega]

theorem gen_unique (f : ℕ → ℝ) (A : PowerSeries ℝ)
    (h : constantCoeff A = 1) (e : derivative A = shift f * A) : A = gen f := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff,h,gen,constantCoeff_mk,series_zero]
    | succ n =>
      apply mul_right_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
      rw [← coeff_derivative,← coeff_derivative,e,gen_deriv,coeff_convolution,coeff_convolution]
      refine sum_congr rfl fun i _ => ?_
      rw [ih (n-i) (by omega)]

theorem gen_add (f g : ℕ → ℝ) : gen (fun i => f i+g i) = gen f * gen g := by
  symm
  apply gen_unique
  · simp only [map_mul,gen,constantCoeff_mk,series_zero,one_mul]
  · have e : shift (fun i => f i+g i) = shift f + shift g := by
      ext n
      rw [map_add,shift,shift,shift,coeff_mk,coeff_mk,coeff_mk]
    rw [e,derivative.leibniz,gen_deriv,gen_deriv,smul_eq_mul,smul_eq_mul]
    ring
end
end Explicit.Lattice
