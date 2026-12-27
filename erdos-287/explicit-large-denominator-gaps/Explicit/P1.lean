import Explicit.CharacterDisc
namespace Explicit.Distribution
open Real Metric
noncomputable section
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem l_deriv (u : χ ≠ 1) (s : ℂ) (a : s ∈ closedBall (1:ℂ) (1/4)) :
    ‖deriv χ.LFunction s‖ ≤ 128*q := by
  have d : Differentiable ℂ χ.LFunction := fun z => χ.differentiableAt_LFunction z (.inr u)
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := 32*q)
    (by norm_num : (0:ℝ)<1/4) d.diffContOnCl ?_).trans (le_of_eq (by ring))
  intro z h
  have t : ‖z-1‖ ≤ 1/2 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle z s 1,mem_closedBall.mp a,mem_sphere.mp h]
  have b := (abs_le.mp ((Complex.abs_re_le_norm _).trans t)).1
  rw [Complex.sub_re,Complex.one_re] at b
  have v : ‖z‖ ≤ 2 := by
    have e := norm_add_le (z-1) 1
    rw [sub_add_cancel,norm_one] at e
    linarith
  exact (l_disc u (by linarith : 1/8 < z.re)).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) q])

theorem p1_zero (u : χ ≠ 1) (v : χ^2 = 1) {z : ℂ} (t : χ.LFunction z = 0) :
    p1 q ≤ ‖1-z‖ := by
  have w := NeZero.pos q
  have a : (1:ℝ) ≤ q := by exact_mod_cast w
  by_cases h : ‖1-z‖ ≤ 1/4
  · have m : z ∈ closedBall (1:ℂ) (1/4) := by
      rwa [mem_closedBall,dist_comm,dist_eq_norm]
    have b := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => χ.differentiableAt_LFunction s (.inr u)) (l_deriv u)
      (convex_closedBall _ _) m (mem_closedBall_self (by norm_num))
    rw [t,sub_zero] at b
    have c := (L_one_lower u v).trans ((Complex.re_le_norm _).trans b)
    rw [div_le_iff₀ (by positivity)] at c
    rw [p1,div_le_iff₀ (by positivity)]
    linarith only [c]
  · apply le_trans _ (le_of_not_ge h)
    rw [p1,div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ a (n := 3)]
theorem p1_real (u : χ ≠ 1) (v : χ^2 = 1) {β : ℝ} (h : β ≤ 1) (t : χ.LFunction β = 0) :
    p1 q ≤ 1-β := by
  have b := p1_zero u v t
  rwa [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr h)] at b
end
end Explicit.Distribution
