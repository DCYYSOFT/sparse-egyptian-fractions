import Explicit.LogBranch
namespace Explicit.Distribution
open Complex Metric
noncomputable section
variable {f : ℂ → ℂ} {c w : ℂ} {R r b M : ℝ}

theorem log_estimate (m : 0 < M) (h : b < r) (t : r < R) (u : dist w c ≤ b)
    (d : DifferentiableOn ℂ f (ball c R)) (v : ∀ z ∈ ball c R, f z ≠ 0)
    (a : ∀ z ∈ ball c R, ‖f z‖ ≤ Real.exp M * ‖f c‖) :
    ‖logDeriv f w‖ ≤ 2*M*r/(R-r)/(r-b) := by
  have p := (dist_nonneg.trans u).trans_lt (h.trans t)
  obtain ⟨g,j,k,e⟩ := log_branch p d v
  let G := fun z => g (z+c)
  have add (z) (s : z ∈ ball (0:ℂ) R) : z+c ∈ ball c R := by
    simpa [mem_ball,dist_eq_norm] using s
  have D : DifferentiableOn ℂ G (ball 0 R) := by
    intro z s
    exact ((k _ (add z s)).differentiableAt.comp z
      (differentiableAt_id.add_const c)).differentiableWithinAt
  have A : Set.MapsTo G (ball 0 R) {z | z.re ≤ M} := by
    intro z s
    have y := a _ (add z s)
    rw [e _ (add z s),mul_le_mul_iff_left₀ (norm_pos_iff.mpr (v c (mem_ball_self p))),
      Real.exp_le_exp] at y
    exact y
  have l (z) (s : dist z c ≤ r) : ‖g z‖ ≤ 2*M*r/(R-r) := by
    have y := borelCaratheodory_zero m D A p
      (mem_ball_zero_iff.mpr (show ‖z-c‖ < R by rw [← dist_eq_norm];exact s.trans_lt t))
      (show G 0 = 0 by simpa [G] using j)
    simp only [G,sub_add_cancel,← dist_eq_norm] at y
    refine y.trans ?_
    have := dist_nonneg.trans s
    gcongr
  have c1 : closedBall w (r-b) ⊆ ball c R := fun z hz =>
    mem_ball.mpr (by linarith [mem_closedBall.mp hz,dist_triangle z w c])
  have Dg : DifferentiableOn ℂ g (ball c R) :=
    fun z s => (k z s).differentiableAt.differentiableWithinAt
  rw [← (k w (mem_ball.mpr (u.trans_lt (h.trans t)))).deriv]
  exact norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr h)
    (Dg.diffContOnCl_ball c1) (fun z hz => l z (by linarith [mem_sphere.mp hz,dist_triangle z w c]))
end
end Explicit.Distribution
