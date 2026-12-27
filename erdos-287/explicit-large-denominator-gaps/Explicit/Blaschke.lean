import Explicit.LogEstimate
import Mathlib.Analysis.Complex.RemovableSingularity
namespace Explicit.Distribution
open Complex Metric
open scoped ComplexConjugate
noncomputable section
variable {c a z : ℂ} {f : ℂ → ℂ}
def mirror (c a z : ℂ) := (3/2:ℂ)^2 - conj (a-c)*(z-c)
def peel (f : ℂ → ℂ) (c a z : ℂ) := mirror c a z * dslope f a z / (3/2)

theorem mirror_rim (h : dist z c = 3/2) : ‖mirror c a z‖ = 3/2 * ‖z-a‖ := by
  rw [dist_eq_norm] at h
  have e : conj (z-c)*(z-c) = (3/2:ℂ)^2 := by
    rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,h]
    push_cast
    rfl
  rw [mirror,← e,← sub_mul,← map_sub,sub_sub_sub_cancel_right,norm_mul,
    Complex.norm_conj,h,mul_comm]

theorem mirror_lower (u : dist a c < 5/4) (h : dist z c ≤ 3/2) :
    3/8 ≤ ‖mirror c a z‖ := by
  rw [dist_eq_norm] at u h
  refine le_trans ?_ (norm_sub_norm_le ((3/2:ℂ)^2) (conj (a-c)*(z-c)))
  rw [norm_pow,norm_div,norm_mul,Complex.norm_conj]
  norm_num
  nlinarith [norm_nonneg (z-c)]

theorem peel_formula (v : f a = 0) (t : z ≠ a) :
    peel f c a z = mirror c a z * (f z/(z-a)) / (3/2) := by
  rw [peel,dslope_of_ne _ t,slope_def_field,v,sub_zero]

theorem peel_diff (u : dist a c < 5/4) (d : DifferentiableOn ℂ f (closedBall c (3/2))) :
    DifferentiableOn ℂ (peel f c a) (closedBall c (3/2)) := by
  have t := (Complex.differentiableOn_dslope
    (closedBall_mem_nhds_of_mem (mem_ball.mpr (by linarith : dist a c < 3/2)))).mpr d
  exact ((show DifferentiableOn ℂ (mirror c a) _ by unfold mirror; fun_prop).mul t).div_const _

theorem peel_le {K : ℝ} (u : dist a c < 5/4) (v : f a = 0)
    (d : DifferentiableOn ℂ f (closedBall c (3/2)))
    (b : ∀ z ∈ closedBall c (3/2), ‖f z‖ ≤ K) (t : z ∈ closedBall c (3/2)) :
    ‖peel f c a z‖ ≤ K := by
  have e : closure (ball c (3/2)) = closedBall c (3/2) := closure_ball _ (by norm_num)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((peel_diff u d).diffContOnCl_ball (Set.Subset.refl _)) _ (e.symm ▸ t)
  intro w m
  rw [frontier_ball _ (by norm_num),mem_sphere] at m
  have ne : w ≠ a := by rintro rfl;linarith
  rw [peel_formula v ne,norm_div,norm_mul,mirror_rim m,norm_div,norm_div]
  norm_num
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  convert b w (mem_closedBall.mpr m.le) using 1
  field_simp
end
end Explicit.Distribution
