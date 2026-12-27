import Explicit.Corridor
namespace Explicit.Distribution
open Real LargeGaps
noncomputable section
variable {H M p : ℕ}

theorem zeta_corridor (h : 10000 ≤ H) (m : onset H ≤ M) :
    Corridor (Y (scale M)) (shift (scale M)) regularZeta := by
  have g := (shift_box h m).2.2
  exact ⟨g,fun _ t => zeta_disc (height_center g.large t),fun _ _ t => g.zeta_free t⟩

theorem char_corridor (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (x : PrimitiveChar) [NeZero x.q] (c : p.Coprime x.q) (u : x.χ ≠ 1)
    (v : (x.q:ℝ) ≤ exp (4*Z (scale M))) :
    Corridor (Y (scale M)) (shift (scale M)) x.χ.LFunction := by
  obtain ⟨a,b,g⟩ := shift_box h m
  have e : (x.q:ℝ) ≤ exp (8*Y (scale M)) := v.trans (exp_le_exp.mpr (by linarith))
  refine ⟨g,fun _ t => char_disc (height_center a t) e u,?_⟩
  exact fun β t j w => d.2.1 x c ⟨u,v,β,t,j,w⟩

theorem Corridor.rect {N : ℕ} {f : ℂ → ℂ} (D : Corridor (Y N) (shift N) f)
    {z : ℂ} (b : 1-boxWidth N/2 ≤ z.re) (s : z.re ≤ 2) (t : |z.im| ≤ exp (3*Y N)) :
    f z ≠ 0 ∧ DifferentiableAt ℂ (logDeriv f) z ∧ ‖logDeriv f z‖ ≤ 3*10^14*(Y N)^2 := by
  have e : boxWidth N/2 = shift N/200 := by unfold shift boxWidth;ring
  rw [e] at b
  have a := D.scale.pos
  have r := D.scale.tiny
  have w := D.scale.large
  have y := t.trans (exp_le_exp.mpr (by linarith : 3*Y N ≤ 4*Y N))
  have v := D.zero_free (by linarith : 1-shift N/100 ≤ z.re) s (by linarith [exp_pos (4*Y N)])
  refine ⟨v,?_,(D.log_bound b s t).trans (le_of_eq ?_)⟩
  · have l := D.local_bound z.im (by linarith [exp_pos (4*Y N)])
    have m : z ∈ Metric.ball (atHeight 2 z.im) (3/2) := by
      rw [Metric.mem_ball,← represent z]
      simp only [im_height,height_distance,abs_lt]
      constructor <;> linarith
    have d := l.diff.mono Metric.ball_subset_closedBall
    exact ((d.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds m)).div
      (d.differentiableAt (Metric.isOpen_ball.mem_nhds m)) v
  · unfold shift
    rw [one_div,div_inv_eq_mul]
    ring
end
end Explicit.Distribution
