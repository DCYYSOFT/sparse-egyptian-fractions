import Explicit.ApplyPerron
namespace Explicit.Perron
open Real Distribution
noncomputable section
variable {q N : ℕ} {X : ℝ}
def twisted (χ : DirichletCharacter ℂ q) (n : ℕ) :=
  χ (n:ZMod q) * (ArithmeticFunction.vonMangoldt n:ℂ)

theorem twist_small (χ : DirichletCharacter ℂ q) : Small (twisted χ) where
  zero := by simp [twisted]
  bound n := by
    rw [twisted,norm_mul,Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
      (le_add_of_nonneg_right zero_le_one)

variable [NeZero q]
theorem twist_series (χ : DirichletCharacter ℂ q) (z : ℂ) (h : 1 < z.re) :
    LSeries (twisted χ) z = -logDeriv χ.LFunction z := by
  rw [logDeriv_apply,χ.deriv_LFunction_eq_deriv_LSeries h,χ.LFunction_eq_LSeries h,← neg_div]
  exact χ.LSeries_twist_vonMangoldt_eq h

theorem psi_char {χ : DirichletCharacter ℂ q} (s : Scope (Y N) X)
    (d : Corridor (Y N) (shift N) χ.LFunction) :
    ‖segment (twisted χ) X‖ + 1 ≤ exp (X-Y N/2) := by
  apply s.apply_series (F := fun z => -logDeriv χ.LFunction z) (twist_small χ) (twist_series χ)
  intro z b c t
  obtain ⟨_,u,v⟩ := d.rect b (c.trans s.R2) t
  rw [norm_neg]
  exact ⟨u.neg,v.trans (s.sizes.2.trans (exp_le_exp.mpr (by linarith [s.pos])))⟩
end
end Explicit.Perron
