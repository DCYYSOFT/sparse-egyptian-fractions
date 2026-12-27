import Explicit.PsiCharacter
namespace Explicit.Perron
open Real Distribution
noncomputable section

def centered (n : ℕ) : ℂ := if n = 0 then 0 else (ArithmeticFunction.vonMangoldt n:ℂ)-1
def centeredF (z : ℂ) := -logDeriv regularZeta z - 1 + z*transform fraction z

theorem centered_small : Small centered where
  zero := by simp [centered]
  bound n := by
    by_cases t : n = 0
    · simp [centered,t]
    rw [centered,ite_eq_right t]
    exact (norm_sub_le _ _).trans (by rw [Complex.norm_of_nonneg
      ArithmeticFunction.vonMangoldt_nonneg,norm_one])

theorem centered_series (z : ℂ) (h : 1 < z.re) :
    LSeries centered z = centeredF z := by
  have v : z ≠ 1 := by rintro rfl;simp at h
  have a : Summable (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) z) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt h
  have b : Summable (LSeries.term 1 z) := LSeriesSummable_one_iff.mpr h
  have w : LSeries centered z = LSeries (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) z -
      LSeries 1 z := by
    unfold LSeries
    rw [← a.tsum_sub b]
    apply tsum_congr
    intro n
    by_cases t : n = 0
    · simp [t]
    rw [LSeries.term_of_ne_zero t,LSeries.term_of_ne_zero t,LSeries.term_of_ne_zero t,
      centered,ite_eq_right t,Pi.one_apply,sub_div]
  rw [w,ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h,
    LSeries_one_eq_riemannZeta h,centeredF,regular_log v (riemannZeta_ne_zero_of_one_le_re h.le),
    logDeriv_apply,neg_div]
  have d : riemannZeta z = z*((z-1)⁻¹-transform fraction z) := zeta_split h
  have e : z*((z-1)⁻¹-transform fraction z) = 1/(z-1) + 1 - z*transform fraction z := by
    have := sub_ne_zero.mpr v
    field_simp
    ring
  linear_combination -d - e
end
end Explicit.Perron
