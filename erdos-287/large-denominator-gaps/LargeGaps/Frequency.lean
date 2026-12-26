import LargeGaps.Decay
import Mathlib.Analysis.PSeries
namespace LargeGaps
open scoped SchwartzMap

theorem tail_factor {x w N : ℝ} (np : 0 < N) (lo : 1 ≤ N*w) (hx : N^4 ≤ |x|) :
    w*N^29*x^2 ≤ (1+|x*w|)^12 := by
  have wp : 0 < w := pos_of_mul_pos_right (zero_lt_one.trans_le lo) np.le
  have big : N^3 ≤ |x*w| := by
    rw [abs_mul,abs_of_pos wp]
    calc
      _ ≤ N^3*(N*w) := le_mul_of_one_le_right (by positivity) lo
      _ = N^4*w := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ w*N^29*x^2*(N*w) := le_mul_of_one_le_right (by positivity) lo
    _ = |x*w|^2 * (N^3)^10 := by rw [sq_abs]; ring
    _ ≤ |x*w|^2 * |x*w|^10 := by gcongr
    _ = |x*w|^12 := by ring
    _ ≤ _ := by gcongr; linarith

theorem frequency (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N b w : ℝ}, 0 < N → 1 ≤ N*w → |(-2*Real.pi)*b| ≤ 1 →
      ∀ x : ℝ, N^4 ≤ |x| →
      ‖(w:ℂ)*kernel f b (x*w)‖ ≤ (C/N^29)*(1/x^2) := by
  obtain ⟨C,hc,h⟩ := kernel_decay f 12
  refine ⟨C,hc,?_⟩
  intro N b w np lo hb x hx
  have xp := lt_of_lt_of_le (by positivity : 0 < N^4) hx
  have nz := abs_pos.mp xp
  have wp : 0 < w := pos_of_mul_pos_right (zero_lt_one.trans_le lo) np.le
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg wp.le,div_mul_div_comm,mul_one,
    le_div_iff₀ (by positivity)]
  apply le_trans _ (h b hb (x*w)).2.1
  rw [mul_right_comm,← mul_assoc w]
  gcongr
  exact tail_factor np lo hx
end LargeGaps
