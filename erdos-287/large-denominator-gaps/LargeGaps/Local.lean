import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace LargeGaps
noncomputable section

def linear (x y : ℂ) : ℂ := -(x+y)+x*y
def localZ (t : ℝ) (x y : ℂ) : ℂ := (1-t*x)*(1-t*y)/(1-t*(x*y))
def localU (e t : ℝ) (x y : ℂ) : ℂ := t*linear x y/(1-(e:ℂ)*t)

theorem lin_norm {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖linear x y‖ ≤ 3 := by
  have h : ‖x*y‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  linarith [norm_add_le x y]

theorem local_den {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    1/2 ≤ ‖1-t*x‖ ∧ ‖1-t*x‖ ≤ 3/2 ∧ 1-t*x ≠ (0:ℂ) := by
  have p : ‖(t:ℂ)*x‖ ≤ 1/2 := by
    rw [norm_mul,Complex.norm_of_nonneg a]
    exact (mul_le_of_le_one_right a hx).trans b
  have low : 1/2 ≤ ‖1-t*x‖ := by
    linarith [norm_sub_norm_le (1:ℂ) (t*x),norm_one (α := ℂ)]
  exact ⟨low,by linarith [norm_sub_le (1:ℂ) (t*x),norm_one (α := ℂ)],
    norm_pos_iff.mp (by linarith)⟩

theorem local_z_bounds {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    1/6 ≤ ‖localZ t x y‖ ∧ ‖localZ t x y-1‖ ≤ 8*t ∧
    ‖localZ t x y-1-t*linear x y‖ ≤ 8*t^2 := by
  have h : ‖x*y‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  obtain ⟨lo,hi,nz⟩ := local_den a b h
  have pos : 0 < ‖1-t*(x*y)‖ := norm_pos_iff.mpr nz
  have eq : localZ t x y-1 = (t:ℂ)*(linear x y+t*(x*y))/(1-t*(x*y)) := by
    unfold localZ linear
    rw [eq_div_iff nz,sub_mul,div_mul_cancel₀ _ nz]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [localZ,norm_div,norm_mul,le_div_iff₀ pos]
    have u := mul_le_mul (local_den a b hx).1 (local_den a b hy).1 (by norm_num) (norm_nonneg _)
    linarith
  · rw [eq,norm_div,norm_mul,Complex.norm_of_nonneg a,div_le_iff₀ pos]
    have u : ‖(t:ℂ)*(x*y)‖ ≤ t := by
      rw [norm_mul,Complex.norm_of_nonneg a]; exact mul_le_of_le_one_right a h
    have v : ‖linear x y+t*(x*y)‖ ≤ 4 := by
      linarith [norm_add_le (linear x y) (t*(x*y)),lin_norm hx hy]
    nlinarith
  · have e : localZ t x y-1-t*linear x y =
        (t:ℂ)^2*(x*y)*(1+linear x y)/(1-t*(x*y)) := by rw [eq]; rw [eq_div_iff nz,sub_mul,div_mul_cancel₀ _ nz]; ring
    rw [e,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg a,div_le_iff₀ pos]
    have v : ‖1+linear x y‖ ≤ 4 := by
      linarith [norm_add_le (1:ℂ) (linear x y),lin_norm hx hy,norm_one (α := ℂ)]
    apply le_trans (mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) h) v
      (norm_nonneg _) (sq_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left lo (sq_nonneg t)]
end
end LargeGaps
