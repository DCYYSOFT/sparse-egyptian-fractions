import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
namespace LargeGaps
open MeasureTheory FourierTransform
open scoped SchwartzMap
noncomputable section

def dilate {a : ℝ} (ha : 0 < a) : ℝ ≃L[ℝ] ℝ where
  toFun x := a*x
  invFun x := a⁻¹*x
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_left_comm _ _ _
  left_inv _ := inv_mul_cancel_left₀ ha.ne' _
  right_inv _ := mul_inv_cancel_left₀ ha.ne' _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def scaled (f : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : 0 < a) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilate ha) f

theorem scale_transform (f : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    𝓕 (scaled f ha) y = (a⁻¹ : ℝ) * 𝓕 f (y/a) := by
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_real_eq,Real.fourier_real_eq]
  rw [← Complex.real_smul,← abs_of_pos (inv_pos.mpr ha),← Measure.integral_comp_mul_left]
  apply integral_congr_ae
  filter_upwards with x
  rw [show a*x*(y/a) = x*y by field_simp]
  rfl

theorem phase {q : ℕ} [NeZero q] (j : ZMod q) (β : ℝ) (l : ℤ) :
    fourier l (((j.val:ℝ)/q - β : ℝ) : UnitAddCircle) =
    Complex.exp (-2*Real.pi*Complex.I*l*β) * ZMod.stdAddChar ((l:ZMod q)*j) := by
  have cast : (l:ZMod q)*j = ((l*(j.val:ℤ):ℤ) : ZMod q) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [fourier_coe_apply,cast,ZMod.stdAddChar_coe,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem poisson {q : ℕ} [NeZero q] (f : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : 0 < a)
    (j : ZMod q) (β : ℝ) :
    (∑' n : ℤ, f (a*((j.val:ℝ)/q-β+n))) =
    ∑' l : ℤ, (a⁻¹:ℝ) * 𝓕 f (l/a) * Complex.exp (-2*Real.pi*Complex.I*l*β) *
      ZMod.stdAddChar ((l:ZMod q)*j) := by
  change (∑' n : ℤ, scaled f ha ((j.val:ℝ)/q-β+n)) = _
  rw [SchwartzMap.tsum_eq_tsum_fourier]
  apply tsum_congr
  intro l
  rw [scale_transform,phase,mul_assoc _ (Complex.exp _)]

end
end LargeGaps
