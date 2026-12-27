import Explicit.Statistics
namespace Explicit
noncomputable section
variable {Ω : Type*}

structure Weights (Ω : Type*) where
  space : Finset Ω
  w : Ω → ℝ
  nn : ∀ n ∈ space, 0 ≤ w n
namespace Weights
open Finset
variable (W : Weights Ω)

def mass := ∑ n ∈ W.space, W.w n
def raw (X : Ω → ℝ) := ∑ n ∈ W.space, W.w n * X n
def prob (h : 0 < W.mass) : Probability Ω where
  space := W.space
  w n := W.w n / W.mass
  nn n m := div_nonneg (W.nn n m) h.le
  one := by rw [← sum_div]; exact div_self h.ne'

theorem expectation (h : 0 < W.mass) (X : Ω → ℝ) :
    (W.prob h).avg X = W.raw X / W.mass := by
  simp only [Probability.avg,prob,raw,div_mul_eq_mul_div,sum_div]

theorem scaled (h : 0 < W.mass) (X : Ω → ℝ) (B : ℝ) :
    (W.prob h).avg (fun n => X n/B) = W.raw X / W.mass / B := by
  rw [W.expectation]
  simp only [raw,← mul_div_assoc,← sum_div]
  ring

theorem scaled_pair (h : 0 < W.mass) (X Y : Ω → ℝ) (B : ℝ) :
    (W.prob h).avg (fun n => X n/B * (Y n/B)) = W.raw (fun n => X n * Y n) / W.mass / B^2 := by
  simp only [div_mul_div_comm,← sq]
  exact W.scaled h _ _

theorem scaled_linear (z : Entry → ℝ) (U : Entry → Ω → ℝ) (B : ℝ) :
    combine z (fun i n => U i n / B) = fun n => combine z U n / B := by
  funext n
  simp only [combine,← mul_div_assoc,sum_div]
end Weights

theorem ratio_error {x m r d e : ℝ} (h : |x-m| ≤ e)
    (a : |r-1| ≤ 0.000000000000000001) (b : |m| ≤ 25)
    (f : e + 0.000000000000000025 ≤ d * 0.999999999999999999) :
    |x/r-m| ≤ d := by
  have p : 0.999999999999999999 ≤ r := by linarith [(abs_le.mp a).1]
  have q : 0 < r := by linarith
  have g : 0 ≤ d := by linarith [abs_nonneg (x-m)]
  have t := mul_le_mul b a (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at t
  rw [abs_le] at h
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ q,div_le_iff₀ q]
  constructor <;> linarith [mul_le_mul_of_nonneg_left p g]
end
end Explicit
