import Explicit.RectTail
namespace Explicit.Perron
open MeasureTheory Set Real Distribution
noncomputable section
variable {b c T A B : ℝ} {f : ℂ → ℂ}

theorem rectangle (p : 0 < T) (s : b ≤ c)
    (d : ∀ z : ℂ, b ≤ z.re → z.re ≤ c → |z.im| ≤ T → DifferentiableAt ℂ f z)
    (l : ∀ t : ℝ, |t| ≤ T → ‖f (atHeight b t)‖ ≤ A)
    (j : ∀ x : ℝ, b ≤ x → x ≤ c → ∀ t : ℝ, |t| = T → ‖f (atHeight x t)‖ ≤ B) :
    ‖∫ t in -T..T, f (atHeight c t)‖ ≤ A*(2*T) + 2*(B*(c-b)) := by
  have v : -T ≤ T := by linarith
  have e := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (atHeight b (-T)) (atHeight c T) (by
      intro z m
      rw [Complex.mem_reProdIm,axis_height,axis_height,im_height,im_height,
        uIcc_of_le s,uIcc_of_le v] at m
      exact (d z m.1.1 m.1.2 (abs_le.mpr m.2)).differentiableWithinAt)
  simp only [axis_height,im_height] at e
  let H := fun t : ℝ => ∫ x in b..c, f (atHeight x t)
  let V := fun x : ℝ => ∫ t in -T..T, f (atHeight x t)
  change H (-T) - H T + Complex.I • V c - Complex.I • V b = 0 at e
  have w : Complex.I • V c = Complex.I • V b - (H (-T)-H T) := by
    exact eq_sub_of_add_eq (by rw [add_comm];exact sub_eq_zero.mp e)
  have y (t) (m : |t| = T) : ‖H t‖ ≤ B*(c-b) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr s)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x r
    rw [uIoc_of_le s] at r
    exact j x r.1.le r.2 t m
  have a : ‖V b‖ ≤ A*(2*T) := by
    rw [show 2*T = |T - -T| by rw [abs_of_nonneg (by linarith)];ring]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t m
    rw [uIoc_of_le v] at m
    exact l t (abs_le.mpr ⟨m.1.le,m.2⟩)
  have i := norm_sub_le (Complex.I • V b) (H (-T)-H T)
  rw [← w,norm_smul,norm_smul,Complex.norm_I,one_mul,one_mul] at i
  change ‖V c‖ ≤ _
  linarith only [i,a,norm_sub_le (H (-T)) (H T),y (-T) (by simp [p.le]),y T (abs_of_pos p)]
end
end Explicit.Perron
