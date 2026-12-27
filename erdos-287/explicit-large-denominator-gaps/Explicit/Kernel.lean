import Explicit.Control
namespace Explicit
open Finset
open scoped ComplexConjugate
noncomputable section
def wave (j : Freq) (x y : Vertex) := corr (phase x j) (phase y j)
theorem wave_diag (j : Freq) (x : Vertex) : wave j x x = 1 := by
  rw [wave,corr_self,phase_unit,one_pow]

theorem wave_bound (j : Freq) (x y : Vertex) : |wave j x y| ≤ 1 := by
  simpa only [wave,corr,norm_mul,RCLike.norm_conj,phase_unit,one_mul] using
    Complex.abs_re_le_norm (phase x j * conj (phase y j))

theorem wave_expansion (X Y : Vertex → ℝ) (j : Freq) :
    corr (hat X j) (hat Y j) = (∑ x, ∑ y, wave j x y * (X x * Y y))/676 := by
  have a (x y : Vertex) :
      (((X x:ℂ)*phase x j)*(Y y*conj (phase y j))).re = wave j x y * (X x * Y y) := by
    rw [show ((X x:ℂ)*phase x j)*(Y y*conj (phase y j)) =
        ((X x * Y y:ℝ):ℂ) * (phase x j*conj (phase y j)) by push_cast;ring,
        Complex.re_ofReal_mul,mul_comm]
    rfl
  rw [corr,hat,hat,map_div₀,map_ofNat,div_mul_div_comm]
  rw [show (26:ℂ)*26 = ((676:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
  simp only [map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum,Complex.re_sum,a]
  rw [sum_comm]
end
end Explicit
