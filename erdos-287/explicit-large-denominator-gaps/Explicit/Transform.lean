import Explicit.Block
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
namespace Explicit
open Finset AddChar ZMod
open scoped ComplexConjugate
noncomputable section
abbrev Freq := ZMod 26
def phase (x : Vertex) (j : Freq) := stdAddChar (finEquiv 26 x * j)
def hat (X : Vertex → ℝ) (j : Freq) := (∑ x, (X x:ℂ) * phase x j) / 26
def dot (X Y : Vertex → ℝ) := (∑ x, X x * Y x) / 26

theorem phase_orth (x y : Vertex) :
    ∑ j, phase x j * conj (phase y j) = if x = y then (26:ℂ) else 0 := by
  simp only [phase,← map_neg_eq_conj,← map_add_eq_mul,← sub_eq_add_neg,← sub_mul]
  by_cases e : x = y
  · simp [e,ZMod.card]
  · rw [ite_eq_right e]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar 26 (sub_ne_zero.mpr
      ((finEquiv 26).injective.ne e)))

theorem parseval_complex (X Y : Vertex → ℝ) :
    ∑ j, hat X j * conj (hat Y j) = (dot X Y:ℂ) := by
  have h (j : Freq) : hat X j * conj (hat Y j) =
      ∑ x, ∑ y, (X x:ℂ)*Y y/676*(phase x j*conj (phase y j)) := by
    simp only [hat,map_div₀,map_sum,map_mul,Complex.conj_ofReal,map_ofNat,div_mul_div_comm,
      sum_mul,mul_sum,sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [h]
  rw [sum_comm,dot,Complex.ofReal_div,Complex.ofReal_sum,sum_div]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [← mul_sum,phase_orth]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

def corr (z w : ℂ) := (z * conj w).re

theorem parseval (X Y : Vertex → ℝ) :
    ∑ j, corr (hat X j) (hat Y j) = dot X Y := by
  simpa only [Complex.re_sum,Complex.ofReal_re,corr] using congrArg Complex.re (parseval_complex X Y)

theorem corr_self (z : ℂ) : corr z z = ‖z‖^2 := by
  rw [corr,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem hat_energy (X : Vertex → ℝ) : ∑ j, ‖hat X j‖^2 = dot X X := by
  simp_rw [← corr_self]
  exact parseval X X
end
end Explicit
