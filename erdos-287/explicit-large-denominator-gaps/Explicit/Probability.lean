import Explicit.Statement
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*}

structure Probability (Ω : Type*) where
  space : Finset Ω
  w : Ω → ℝ
  nn : ∀ i ∈ space, 0 ≤ w i
  one : ∑ i ∈ space, w i = 1

namespace Probability
variable (P : Probability Ω)

def avg (f : Ω → ℝ) : ℝ := ∑ i ∈ P.space, P.w i * f i

theorem mono {f g : Ω → ℝ} (h : ∀ i ∈ P.space, f i ≤ g i) : P.avg f ≤ P.avg g :=
  sum_le_sum (fun i m => mul_le_mul_of_nonneg_left (h i m) (P.nn i m))

theorem const (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,P.one,one_mul]

theorem add (f g : Ω → ℝ) : P.avg (fun i => f i + g i) = P.avg f + P.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem sub (f g : Ω → ℝ) : P.avg (fun i => f i - g i) = P.avg f - P.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem scale (u : ℝ) (f : Ω → ℝ) : P.avg (fun i => u*f i) = u*P.avg f := by
  simp only [avg,mul_sum,mul_left_comm u]

theorem swap {ι : Type*} (T : Finset ι) (f : Ω → ι → ℝ) :
    P.avg (fun i => ∑ j ∈ T, f i j) = ∑ j ∈ T, P.avg (fun i => f i j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
end Probability
end
end Explicit
