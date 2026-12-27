import Explicit.LocalNorm
namespace Explicit.Distribution
open Real Metric LargeGaps
noncomputable section
variable {B α : ℝ} {f : ℂ → ℂ} {z : ℂ}

structure Corridor (B α : ℝ) (f : ℂ → ℂ) : Prop where
  scale : Box B α
  local_bound : ∀ t : ℝ, |t| ≤ 4*exp (4*B) → LocalDisc f (atHeight 2 t) (30*B)
  free : ∀ β t, Candidate B α β t → f (atHeight β t) ≠ 0

theorem represent (z : ℂ) : atHeight z.re z.im = z := by apply Complex.ext <;> simp

namespace Corridor
variable (D : Corridor B α f)
include D

theorem zero_free (b : 1-α/100 ≤ z.re) (s : z.re ≤ 2) (t : |z.im| ≤ 2*exp (4*B)) : f z ≠ 0 := by
  rcases le_or_gt z.re 1 with h|h
  · simpa only [represent] using D.free _ _ ⟨b,h,t⟩
  · have g := D.local_bound z.im (by linarith [exp_pos (4*B)])
    apply g.right z _ h
    rw [mem_closedBall,← represent z]
    simp only [im_height,height_distance,abs_le]
    constructor <;> linarith

theorem log_bound (b : 1-α/200 ≤ z.re) (s : z.re ≤ 2) (t : |z.im| ≤ exp (3*B)) :
    ‖logDeriv f z‖ ≤ 3000000*B/α := by
  have p := D.scale.pos
  have y := D.scale.large
  have j := D.scale.tiny
  have m := exp_le_exp.mpr (by linarith : 3*B ≤ 4*B)
  have e := D.local_bound z.im (by linarith [exp_pos (4*B)])
  have r : dist z (atHeight 2 z.im) ≤ 11/10 := by
    rw [← represent z]
    simp only [im_height,height_distance,abs_le]
    constructor <;> linarith
  rw [show 3000000*B/α = 500*(30*B)/(α/200) by ring]
  apply e.norm_log r (by positivity) (by linarith)
  intro x l v
  by_contra! g
  rw [dist_eq_norm] at g
  have a := abs_le.mp ((Complex.abs_re_le_norm _).trans g.le)
  have c := abs_le.mp ((Complex.abs_im_le_norm _).trans g.le)
  rw [Complex.sub_re] at a
  rw [Complex.sub_im] at c
  have h : x.re ≤ 1 := le_of_not_gt fun w =>
    e.right x (mem_closedBall.mpr (by linarith [mem_ball.mp l])) w v
  exact D.zero_free (by linarith : 1-α/100 ≤ x.re) (by linarith)
    (abs_le.mpr (by constructor <;> linarith [abs_le.mp t,add_one_le_exp (4*B)])) v
end Corridor
end
end Explicit.Distribution
