import Explicit.SmallProducts
namespace Explicit.Local
open LargeGaps
noncomputable section
def shift (t : ℝ) (x y : ℂ) := (t:ℂ)*(1-x)*(1-y)/((1-t)*(1-t*(x*y)))
def rawShift (H t : ℝ) (x y : ℂ) := (t:ℂ)*(1-x)*(1-y)/(1-(H:ℂ)*t)
variable {x y : ℂ} {H t : ℝ}
theorem shift_eq (a : 0 ≤ t) (b : t ≤ 1/2) (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    localZ t x y = (1-(t:ℂ))*(1+shift t x y) := by
  have z : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) u).trans v
  have m := (local_den a b z).2.2
  have n : 1-(t:ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1-t ≠ 0)
  unfold localZ shift
  rw [← mul_assoc] at m
  field_simp [m,n]
  ring

theorem shift_bound (a : 0 ≤ t) (b : t ≤ 1/2) (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    ‖shift t x y‖ ≤ 4*t*‖1-x‖*‖1-y‖ := by
  have z : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) u).trans v
  have m := (local_den a b z).1
  have n : 1/2 ≤ ‖1-(t:ℂ)‖ := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg (by linarith)]
    linarith
  have r := mul_le_mul n m (by norm_num) (norm_nonneg _)
  rw [shift,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg a,
    div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left r
    (show 0 ≤ 4*t*‖1-x‖*‖1-y‖ by positivity)]

theorem shift_distance (a : 0 ≤ t) (b : t ≤ 1/2) (h : 2 ≤ H) (c : H*t ≤ 1/2)
    (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    ‖rawShift H t x y - shift t x y‖ ≤ ‖shift t x y‖ * (4*H*t) := by
  have z : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) u).trans v
  have m := (local_den a b z).2.2
  have n : 1-(t:ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1-t ≠ 0)
  have l : 1/2 ≤ ‖1-(H:ℂ)*t‖ := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_of_nonneg (by linarith)]
    linarith
  have r : 1-(H:ℂ)*t ≠ 0 := norm_pos_iff.mp (by linarith)
  have w : shift t x y * ((1-t)*(1-t*(x*y))) = (t:ℂ)*(1-x)*(1-y) :=
    div_mul_cancel₀ _ (mul_ne_zero n m)
  have e : rawShift H t x y - shift t x y =
      shift t x y * ((t:ℂ)*((H-1)-(1-t)*(x*y))/(1-(H:ℂ)*t)) := by
    rw [rawShift,← w,← mul_div_assoc,div_sub' r]
    congr 1
    ring
  have g : ‖((H:ℂ)-1)-(1-t)*(x*y)‖ ≤ H := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sub,
      Complex.norm_of_nonneg (by linarith),Complex.norm_of_nonneg (by linarith)]
    nlinarith
  rw [e,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_div,norm_mul,Complex.norm_of_nonneg a,div_le_iff₀ (by linarith)]
  have hp : 0 ≤ H*t := mul_nonneg (by linarith) a
  nlinarith [mul_le_mul_of_nonneg_left g a,mul_le_mul_of_nonneg_left l hp]
end
end Explicit.Local
