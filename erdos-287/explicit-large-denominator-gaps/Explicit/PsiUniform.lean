import Explicit.PsiPrincipal
namespace Explicit.Perron
open Real Distribution LargeGaps Finset
noncomputable section
variable {H M p : ℕ} {T : ℝ}

theorem scope_of_range (h : 10000 ≤ H) (m : onset H ≤ M)
    (a : log (scale M)/(2*10^70) ≤ log T) (b : log T ≤ 2*log (scale M)) :
    Scope (Y (scale M)) (log T) := by
  rw [← Y_cube] at a b
  exact ⟨Y_large h m,a,b⟩

theorem psi_uniform (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (x : PrimitiveChar) [NeZero x.q] (c : p.Coprime x.q)
    (v : (x.q:ℝ) ≤ exp (4*Z (scale M))) (t : 0 < T)
    (s : Scope (Y (scale M)) (log T)) :
    ‖(∑ n ∈ Ioc 0 ⌊T⌋₊, twisted x.χ n) - (if x.q = 1 then (T:ℂ) else 0)‖ ≤
      T * exp (-(Y (scale M))/2) := by
  have e : x.χ = 1 ↔ x.q = 1 := by
    rw [DirichletCharacter.eq_one_iff_conductor_eq_one,show x.χ.conductor = x.q from x.prim]
  by_cases u : x.χ = 1
  · rw [u,ite_eq_left (e.mp u)]
    have w := e.mp u
    clear e u c v
    generalize x.q = q at w ⊢
    subst q
    simpa only [segment,sub_eq_add_neg,exp_add,exp_log t,neg_div] using
      psi_principal s (zeta_corridor h m)
  · rw [ite_eq_right (mt e.mpr u),sub_zero]
    have g := psi_char s (char_corridor h m d x c u v)
    unfold segment at g
    rw [exp_log t,exp_sub,exp_log t] at g
    rw [neg_div,exp_neg,← div_eq_mul_inv]
    linarith
end
end Explicit.Perron
