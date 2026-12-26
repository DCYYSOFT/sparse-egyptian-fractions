import LargeGaps.Period
namespace LargeGaps
noncomputable section

def mult (G : ℝ → ℂ) (p l y : ℝ) : ℂ := ((p/y:ℝ):ℂ) * G (l/y)

theorem mult_deriv (G : ℝ → ℂ) (p l y : ℝ) (yp : 0 < y)
    (dg : DifferentiableAt ℝ G (l/y)) :
    DifferentiableAt ℝ (mult G p l) y ∧
    y*‖deriv (mult G p l) y‖ ≤
      |p/y| * (‖G (l/y)‖ + |l/y| * ‖deriv G (l/y)‖) := by
  have invd (r : ℝ) : HasDerivAt (fun z : ℝ => r/z) (-(r/y)/y) y := by
    convert (hasDerivAt_const y r).fun_div (hasDerivAt_id' y) yp.ne' using 1
    field_simp
    ring
  have d := (invd p).ofReal_comp.fun_mul (dg.hasDerivAt.scomp y (invd l))
  refine ⟨d.differentiableAt,?_⟩
  unfold mult
  change y*‖deriv (fun t : ℝ => ((p/t:ℝ):ℂ) * (G ∘ (fun z => l/z)) t) y‖ ≤ _
  rw [d.deriv]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) yp.le).trans
  simp only [norm_mul,Complex.norm_real,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,
    Function.comp_apply,abs_of_pos yp]
  exact le_of_eq (by field_simp)
end
end LargeGaps
