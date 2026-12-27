import Explicit.ZetaDisc
namespace Explicit.Distribution
open Complex ArithmeticFunction DirichletCharacter
noncomputable section
variable {q : ℕ} [NeZero q] {σ : ℝ}

def signal (σ t : ℝ) (χ : DirichletCharacter ℂ q) := -(logDeriv χ.LFunction (atHeight σ t)).re
def poleSignal (σ t : ℝ) := -(logDeriv riemannZeta (atHeight σ t)).re
def twist (t : ℝ) (n : ℕ) := (n:ℂ)^(-((t:ℂ)*I))
def scaleTerm (σ : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else vonMangoldt n / (n:ℝ)^σ
theorem scaleTerm_nn (σ : ℝ) (n : ℕ) : 0 ≤ scaleTerm σ n := by
  unfold scaleTerm
  split
  · exact le_rfl
  exact div_nonneg vonMangoldt_nonneg (by positivity)

theorem term_re (σ t : ℝ) (g : ℕ → ℂ) (n : ℕ) :
    (LSeries.term (g * fun i => (vonMangoldt i:ℂ)) (atHeight σ t) n).re =
    scaleTerm σ n * (g n * twist t n).re := by
  by_cases h : n = 0
  · simp [h,scaleTerm]
  have e : (n:ℂ) ≠ 0 := by exact_mod_cast h
  rw [scaleTerm,ite_eq_right h,← re_ofReal_mul,ofReal_div,ofReal_cpow (by positivity),
    LSeries.term_of_ne_zero h,Pi.mul_apply,atHeight,cpow_add _ _ e,twist,cpow_neg,
    ofReal_natCast]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem signal_sum (h : 1 < σ) (t : ℝ) (χ : DirichletCharacter ℂ q) :
    HasSum (fun n : ℕ => scaleTerm σ n * (χ (n:ZMod q)*twist t n).re) (signal σ t χ) := by
  have a : 1 < (atHeight σ t).re := by simpa using h
  have e := χ.LSeriesSummable_twist_vonMangoldt a
  unfold LSeriesSummable at e
  have w := Complex.hasSum_re e.hasSum
  change HasSum _ (LSeries _ _).re at w
  simp_rw [term_re,χ.LSeries_twist_vonMangoldt_eq a,← χ.deriv_LFunction_eq_deriv_LSeries a,
    ← χ.LFunction_eq_LSeries a,neg_div,neg_re] at w
  exact w

theorem pole_sum (h : 1 < σ) (t : ℝ) :
    HasSum (fun n : ℕ => scaleTerm σ n * (twist t n).re) (poleSignal σ t) := by
  have w := signal_sum h t (1 : DirichletCharacter ℂ 1)
  simpa only [poleSignal,signal,LFunction_modOne_eq,MulChar.one_apply (isUnit_of_subsingleton _),one_mul]
    using w
end
end Explicit.Distribution
