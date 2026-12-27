import Explicit.PsiZeta
namespace Explicit.Perron
open Real Distribution LargeGaps Finset
noncomputable section
variable {N : ℕ} {X : ℝ}

theorem psi_principal (s : Scope (Y N) X) (d : Corridor (Y N) (shift N) regularZeta) :
    ‖segment (twisted (1 : DirichletCharacter ℂ 1)) X - (exp X:ℂ)‖ ≤ exp (X-Y N/2) := by
  have e : segment centered X =
      segment (twisted (1 : DirichletCharacter ℂ 1)) X - (⌊exp X⌋₊:ℂ) := by
    unfold segment
    calc
      _ = ∑ n ∈ Ioc 0 ⌊exp X⌋₊, (twisted (1 : DirichletCharacter ℂ 1) n - 1) := by
        refine sum_congr rfl fun n t => ?_
        rw [centered,ite_eq_right (mem_Ioc.mp t).1.ne',twisted,
          MulChar.one_apply (isUnit_of_subsingleton _),one_mul]
      _ = _ := by rw [sum_sub_distrib];simp
  have f : ‖(⌊exp X⌋₊:ℂ) - (exp X:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le (exp_pos X).le))]
    linarith [Nat.lt_floor_add_one (exp X)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (⌊exp X⌋₊:ℂ) _).trans ?_
  rw [← e]
  exact (add_le_add le_rfl f).trans (psi_zeta s d)
end
end Explicit.Perron
