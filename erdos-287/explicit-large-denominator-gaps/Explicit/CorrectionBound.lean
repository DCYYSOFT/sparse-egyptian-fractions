import Explicit.CorrectionSplit
namespace Explicit.Local
open Finset LargeGaps
noncomputable section
variable {ι : Type*} (s : Finset ι) {t H : ℝ} (x y : ι → ℂ)
def ratioAt (H t : ℝ) :=
    (1+∑ i ∈ s, rawShift H t (x i) (y i))/(∏ i ∈ s, (1+shift t (x i) (y i)))

theorem shift_sum {d : ℝ} (m : (s.card:ℝ) ≤ H) (a : 0 ≤ t) (b : t ≤ 1/2)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (hy : ∀ i ∈ s, ‖y i‖ ≤ 1) (p : 0 ≤ d)
    (z : ∀ i ∈ s, ‖1-x i‖ ≤ d) :
    ∑ i ∈ s, ‖shift t (x i) (y i)‖ ≤ 8*H*t*d := by
  have g (i) (h : i ∈ s) : ‖shift t (x i) (y i)‖ ≤ 4*t*d*2 := by
    have u : ‖1-y i‖ ≤ 2 := by linarith [norm_sub_le (1:ℂ) (y i),norm_one (α := ℂ),hy i h]
    exact (shift_bound a b (hx i h) (hy i h)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (z i h) (by positivity)) u (norm_nonneg _) (by positivity))
  refine (sum_le_sum g).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right m (show 0 ≤ 4*t*d*2 by positivity)]

theorem ratio_bound {d : ℝ} (m : (s.card:ℝ) ≤ H) (a : 0 ≤ t) (b : t ≤ 1/2)
    (h : 2 ≤ H) (c : H*t ≤ 1/100)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (hy : ∀ i ∈ s, ‖y i‖ ≤ 1) (p : 0 ≤ d)
    (z : ∀ i ∈ s, ‖1-x i‖ ≤ d) :
    ‖ratioAt s x y H t - 1‖ ≤ 320*H^2*t^2*d := by
  have u := shift_sum s x y m a b hx hy (by norm_num : (0:ℝ) ≤ 2)
    (fun i hi => by linarith [norm_sub_le (1:ℂ) (x i),norm_one (α := ℂ),hx i hi])
  have v := shift_sum s x y m a b hx hy p z
  have hp : 0 ≤ H := by linarith
  have r := linear_ratio s (fun i => shift t (x i) (y i))
    (fun i => rawShift H t (x i) (y i)) (by positivity : 0 ≤ 4*H*t)
    (by linarith) (fun i hi => shift_distance a b h (by linarith) (hx i hi) (hy i hi))
  refine r.trans ?_
  have g := mul_le_mul (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2))
    (add_le_add (le_refl (4*H*t)) u) (add_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)) (by positivity)
  linarith
end
end Explicit.Local
