import LargeGaps.BandMass
import LargeGaps.PrimeTest
namespace LargeGaps.Design
open Finset Filter Lines
open scoped SchwartzMap Classical
noncomputable section
variable {h N R : ℕ} {L : Lines (Fin h)} {a b δ : ℝ} (D : Design L a b δ)

def lineWeight (i : Fin h) (N n : ℕ) :=
  (L.restrictTo (remain i)).selected D.w D.c (D.part 1) N n * Real.log (L.eval n i)

theorem weight_nn (i : Fin h) (N n : ℕ) (pr : (L.eval n i).Prime) : 0 ≤ D.lineWeight i N n := by
  unfold lineWeight selected
  apply mul_nonneg _ (Real.log_nonneg (by exact_mod_cast pr.pos))
  split <;> positivity

theorem prime_sharp (i : Fin h) (N : ℕ) :
    D.primeLog i N = ∑ n ∈ window a b N with (L.eval n i).Prime, D.lineWeight i N n := by
  rw [primeLog,points,sample,filter_filter,sum_filter,sum_filter]
  apply sum_congr rfl
  intro n _
  unfold lineWeight selected
  by_cases e : n ≡ D.c [MOD modulus D.w] <;> by_cases p : (L.eval n i).Prime <;> simp only [e,p,and_true,true_and,false_and,and_false,ite_true,ite_false,zero_mul] <;> rfl

def smoothLineSum (i : Fin h) (ψ : 𝓢(ℝ,ℂ)) (N R : ℕ) :=
  ((L.restrictTo (remain i)).probeSquare D.w D.c (L.A i) (L.B i) (D.part 1) ψ N (R*N)).re

theorem smooth_sum (i : Fin h) (ψ : 𝓢(ℝ,ℂ)) (N R : ℕ) :
    D.smoothLineSum i ψ N R =
    ∑ n ∈ Ioc 0 (R*N) with (L.eval n i).Prime, D.lineWeight i N n *
      ((kernelAt ψ N (L.eval n i)).re * Real.log (L.eval n i)) := by
  rw [smoothLineSum,probeSquare,Complex.re_sum]
  apply sum_congr rfl
  intro n _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,primeKernel_re]
  unfold lineWeight eval
  ring

theorem offset_small (i : Fin h) {l r : ℝ} (m : l < r) :
    ∀ᶠ N : ℕ in atTop, l*N + L.B i ≤ r*N := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (L.B i/(r-l)))] with N u
  have t := (div_le_iff₀ (sub_pos.mpr m)).mp u
  linarith
end
end LargeGaps.Design
